-- Prove2me | Definitions.hex_08.hex_e2.Def_ProperEqExtensive_PLSAlg
-- name    : ProperEqExtensive_PLSAlg
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T06:26:53.054895+00:00
-- url     : https://prove2.me/theorems/08e2eb36-63af-5112-82bb-f8bb30f7d936
-- title:
--   Plan-mixture local search for exact proper equilibria of potential EFGs (LocalOpt instance)
-- statement:
--   The explicit LocalOpt instance behind the $\mathsf{PLS}$ membership in Theorem 5.7(3): exact normal-form proper equilibria of potential extensive-form games are found by a local search over *plan mixtures*.
--
--   **Instance data.** The game code $c$ (a prefix $\Gamma.\mathrm{enc}$) is parsed into the decision problems and the leaf terms of $\Gamma$. Payoffs are scaled by the common denominator $Q$ to integers whose absolute values sum to $P$. With $L$ leaf terms and $m_i$ sequences for player $i$, set
--
--   $$
--   B=L\cdot P\cdot\prod_i m_i+2,\qquad \eta^*=1/B,\qquad E_i=\sum_{k<m_i}B^k .
--   $$
--
--   **Vertices.** A vertex is a bit string. For every player $i$ it stores an $m_i\times m_i$ one-hot ranking matrix, whose row $\sigma$ marks the rank $\pi_i(\sigma)$, followed by $m_i$ rows of $m_i$ bits, the pure sequence-form plans $b_{i,\sigma}$ through the sequences $\sigma$. Padding follows. A vertex is *valid* when every $\pi_i$ is a permutation and every row $b_{i,\sigma}$ is a pure plan through $\sigma$. A valid vertex represents the integer plan mixture
--
--   $$
--   \tilde x_i=\sum_{\sigma}B^{\,m_i-1-\pi_i(\sigma)}\,b_{i,\sigma}.
--   $$
--
--   Up to the positive factor $B^{m_i-1}/E_i$, this is the $\eta^*$-mixture $\sum_\sigma (\eta^*)^{\pi_i(\sigma)}b_{i,\sigma}\big/\sum_\sigma(\eta^*)^{\pi_i(\sigma)}$.
--
--   **Successor $S$.** For each player $i$ the *good vertex* is computed against the integer utility vector $Q\,u_i(\tilde x_{-i})$ by the Lemma 4.1 routines. It ranks the sequences by the value $u^*$ of the best plan through them, breaking ties by depth and then by index, and it takes the optimal pure plan through each sequence. $S$ replaces the block of the first player whose integer-scaled utility strictly increases under this switch. If no player improves, $S$ is the identity. An invalid vertex is sent to the canonical base vertex.
--
--   **Value $V$.** $V$ is the $N$-bit binary code of $C-\tilde\Phi(\tilde x)$, where $C=2nP\prod_iE_i+1$ and
--
--   $$
--   \tilde\Phi(\tilde x)=\sum_{k<n}\Big(\tilde U_k\big(h^{k+1}\big)-\tilde U_k\big(h^{k}\big)\Big)
--   $$
--
--   is the integer hybrid potential. Here $\tilde U_k=Q\prod_jE_j\cdot u_k$ evaluated at integer profiles, and $h^r$ takes players $<r$ from $\tilde x$ and the others from the base vertex. Invalid vertices get the all-ones value.
--
--   **Answer decoder.** It reads the vertex from the LocalOpt answer and outputs the profile of top-ranked plans $b_{i,\pi_i^{-1}(0)}$.
--
--   All maps are explicit computable functions on lists of bits, naturals and rationals; `SF`, `VF`, `NF` and `ansF` are their bit-string versions.
--
--   **Formalization Note** The Lemma 4.1 routines (`Sf`, `Wv`, `bestF`, `Af`, `anc`, `Ust`, `kk`) are verbatim copies of the one-player algorithm `ProperEqExtensive.ALG` of definition `ProperEqExtensive_P54A`. `planBit` and `goodCode` add the optimal plans and the vertex block. Parsing reuses the self-delimiting codecs of `CoupledMinMaxHardness_RedCodec` and `LinearChoresCLS_LinearNashCodec`, and inputs `⟨c,v⟩` are read with `AMRangeAvoid.Characterization.readFrames`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3), PDF pp. 17-18; Lemma 4.1 (p. 11) routines; LocalOpt as in Section 2.2.1

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Definitions.hex_ff.hex_41.Def_CoupledMinMaxHardness_RedCodec
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_7b.hex_15.Def_AMRangeAvoid_Characterization_Encoding

/-! # The plan-mixture local search of Theorem 5.7(3) as explicit bit-string algorithms

arXiv:2602.10096v1, Theorem 5.7(3) (PDF pp. 17-18): computing an exact normal-form proper
equilibrium of a potential extensive-form game is in PLS. This file fixes the concrete
LocalOpt instance: the vertex code, the successor `S`, the value `V`, the length `N` and the
answer decoder. Everything is computable on lists of naturals/rationals/bits.

* A vertex stores, for every player `i` with `m` sequences, an `m × m` one-hot ranking matrix
  (row `σ` marks the rank `π_i(σ)`) and `m` rows of `m` bits (the pure plan `b_{i,σ}` through
  `σ`), followed by padding.
* `η* = 1/B` with `B = L·P·∏ m_i + 2` (`L` leaf terms, payoffs scaled by `Q` to integers of total
  size `P`); a plan mixture is represented by the integer vector `Σ_σ B^{m-1-π(σ)} b_σ`.
* `S` moves the first player whose integer-scaled utility strictly improves by switching to the
  canonical optimal-consistent vertex (ranking by `u*`, optimal plans), computed by the
  Lemma 4.1 routines below; `V` is a constant minus the integer-scaled hybrid potential.
-/

namespace ProperEqExtensive.PLSA

/-! ### Parsing (prefix of `Γ.enc`) -/

section
variable {β : Type}

def tv (val : List Bool → β) (w : List Bool) : Bool × β := (w.headD false, val w.tail)
def tr (rest : List Bool → List Bool) (w : List Bool) : List Bool :=
  if w.headD false then rest w.tail else w
def tl (val : List Bool → β) (rest : List Bool → List Bool) (w : List Bool) : List β × List Bool :=
  (((LinearChoresCLS.Codec.parseN (tv val) (tr rest) w.length w).1.filter (fun p => p.1)).map
    (fun p => p.2), (LinearChoresCLS.Codec.parseN (tv val) (tr rest) w.length w).2.tail)
end

open CoupledMinMaxHardness.Codec

def optV (w : List Bool) : ℕ := if w.headD false then natV w.tail + 1 else 0
def optR (w : List Bool) : List Bool := if w.headD false then natR w.tail else w.tail

def skipT (w : List Bool) : List Bool :=
  (tl optV optR (tl natV natR (natR (natR (natR w)))).2).2

/-- tree data: root, parents of decision points, `decN` of sequences (`0` = root, `j+1`). -/
abbrev PD := ℕ × List ℕ × List ℕ
/-- a leaf term: payoffs and the sequence of every player. -/
abbrev TMr := List ℚ × List ℕ

def vA (w : List Bool) : List Bool := natR (natR w)
def vP (w : List Bool) : List ℕ × List Bool := tl natV natR (natR (vA w))
def vD (w : List Bool) : List ℕ × List Bool := tl optV optR (vP w).2
def valT (w : List Bool) : PD := (natV (vA w), (vP w).1, (vD w).1)

def vQ (w : List Bool) : List ℚ × List Bool := tl ratV ratR w
def vS (w : List Bool) : List ℕ × List Bool := tl natV natR (vQ w).2
def valTm (w : List Bool) : TMr := ((vQ w).1, (vS w).1)
def skipTm (w : List Bool) : List Bool := (vS w).2

def pPl (w : List Bool) : List PD × List Bool := tl valT skipT (natR w)
def pTm (w : List Bool) : List TMr := (tl valTm skipTm (pPl w).2).1

def clipP (q : PD) : PD :=
  (min q.2.2.length q.1, q.2.1.map (fun p => min q.2.2.length p),
    q.2.2.map (fun o => min (q.2.1.length + 1) o))
def clipT (L : ℕ) (t : TMr) : TMr := (t.1, t.2.map (fun s => min L s))

/-- parsed game: decision problems and leaf terms. -/
abbrev GD := List PD × List TMr

def parseG (c : List Bool) : GD := ((pPl c).1.map clipP, (pTm c).map (clipT c.length))

/-! ### Lemma 4.1 routines on a decision problem with a utility vector (copied from the
one-player algorithm) -/

abbrev Data := ℕ × List ℕ × List ℕ × List ℚ

def valS (us : List ℚ) (s : List Bool) : ℚ :=
  (((List.range us.length).filter (fun i => s.getD i false)).map (fun i => us.getD i 0)).sum

def bestOf (us : List ℚ) (S : List (List Bool)) (as : List ℕ) : ℕ :=
  (as.find? (fun a => as.all (fun b => decide (valS us (S.getD b []) ≤ valS us (S.getD a []))))).getD 0

def Sstep (p : List ℚ × List (List ℕ) × List (List ℕ)) (S : List (List Bool)) :
    List (List Bool) :=
  (List.range p.1.length).map (fun τ => (List.range p.1.length).map (fun i =>
    i == τ || (p.2.2.getD τ []).any (fun j =>
      (S.getD (bestOf p.1 S (p.2.1.getD j [])) []).getD i false)))

def Astep (p : ℕ × List ℕ) (A : List (List Bool)) : List (List Bool) :=
  (List.range p.2.length).map (fun σ => (List.range p.2.length).map (fun i =>
    i == σ || (σ != p.1 && (A.getD (p.2.getD σ 0) []).getD i false)))

section
variable (d : Data)

def M : ℕ := d.2.2.2.length
def K : ℕ := d.2.1.length
def decOf (σ : ℕ) : ℕ := d.2.2.1.getD σ 0
def parOf (j : ℕ) : ℕ := d.2.1.getD j 0
def actsL : List (List ℕ) :=
  (List.range (K d)).map (fun j => (List.range (M d)).filter (fun a => decOf d a == j + 1))
def kidsJ : List (List ℕ) :=
  (List.range (M d)).map (fun τ => (List.range (K d)).filter (fun j => parOf d j == τ))
def pseqL : List ℕ :=
  (List.range (M d)).map (fun σ => if decOf d σ = 0 then σ else parOf d (decOf d σ - 1))

def Sf : List (List Bool) := (Sstep (d.2.2.2, actsL d, kidsJ d))^[M d] []
def Wv (τ : ℕ) : ℚ := valS d.2.2.2 ((Sf d).getD τ [])
def bestF (j : ℕ) : ℕ := bestOf d.2.2.2 (Sf d) ((actsL d).getD j [])
def Af : List (List Bool) := (Astep (d.1, pseqL d))^[M d] []
def anc (σ i : ℕ) : Bool := ((Af d).getD σ []).getD i false
def dv (i : ℕ) : ℚ := if decOf d i = 0 then 0 else Wv d (bestF d (decOf d i - 1)) - Wv d i
def Ust (σ : ℕ) : ℚ := Wv d d.1 - (((List.range (M d)).filter (anc d σ)).map (dv d)).sum
def hh (σ : ℕ) : ℕ := ((List.range (M d)).filter (fun i => anc d σ i && i != σ)).length
def ltK (τ σ : ℕ) : Bool :=
  decide (Ust d σ < Ust d τ) || (!decide (Ust d τ < Ust d σ) &&
    (decide (hh d τ < hh d σ) || (decide (hh d τ = hh d σ) && decide (τ < σ))))
/-- the `u*`-consistent ranking (ties: depth, then index). -/
def kk (σ : ℕ) : ℕ := ((List.range (M d)).filter (fun τ => ltK d τ σ)).length

/-- the decision point `j` lies on the path to `σ` (one of its actions is an ancestor of `σ`). -/
def onPath (σ j : ℕ) : Bool := ((actsL d).getD j []).any (fun a => anc d σ a)

/-- the optimal pure plan through `σ`: follow the path to `σ`, best actions elsewhere. -/
def planBit (σ τ : ℕ) : Bool :=
  (List.range (M d)).all (fun i => !(anc d τ i) || decOf d i == 0 || anc d σ i ||
    (!(onPath d σ (decOf d i - 1)) && bestF d (decOf d i - 1) == i))

/-- canonical good vertex of one player: one-hot ranking rows, then plan rows. -/
def goodCode : List Bool :=
  ((List.range (M d)).flatMap fun σ => (List.range (M d)).map fun k => k == kk d σ) ++
  ((List.range (M d)).flatMap fun σ => (List.range (M d)).map fun τ => planBit d σ τ)

end

/-! ### Game parameters -/

section
variable (G : GD)

def nP : ℕ := G.1.length
def mOf (i : ℕ) : ℕ := (G.1.getD i (0, [], [])).2.2.length
def LT : ℕ := G.2.length
/-- common denominator of all payoffs. -/
def Qd : ℕ := (G.2.map (fun t => (t.1.map (fun q => q.den)).prod)).prod
/-- integer payoff of player `k` in term `t`. -/
def zq (t : TMr) (k : ℕ) : ℤ := ((Qd G : ℚ) * t.1.getD k 0).num
/-- total size of the integer payoffs. -/
def Pt : ℕ := (G.2.map (fun t => (t.1.map (fun q => ((Qd G : ℚ) * q).num.natAbs)).sum)).sum
def prodM : ℕ := ((List.range (nP G)).map (mOf G)).prod
/-- `1/η*`. -/
def Bs : ℕ := LT G * Pt G * prodM G + 2
/-- `E_i = Σ_{k<m_i} B^k`. -/
def Ei (i : ℕ) : ℕ := ((List.range (mOf G i)).map (fun k => Bs G ^ k)).sum
def prodE : ℕ := ((List.range (nP G)).map (Ei G)).prod
/-- potential bound. -/
def Cst : ℕ := 2 * nP G * Pt G * prodE G + 1
/-- block offset of player `i`. -/
def offB (i : ℕ) : ℕ := ((List.range i).map (fun j => 2 * mOf G j * mOf G j)).sum
/-- number of bits of a vertex. -/
def Nb : ℕ := offB G (nP G) + Nat.size (2 * Cst G + 2)

/-- Lemma 4.1 data of player `i` for the utility vector `u`. -/
def dataI (i : ℕ) (u : List ℚ) : Data :=
  let q := G.1.getD i (0, [], [])
  (q.1, q.2.1, q.2.2, u)

end

/-! ### Decoding a vertex -/

section
variable (G : GD) (v : List Bool)

def bitAt (k : ℕ) : Bool := v.getD k false
/-- rank row `σ` of player `i`. -/
def rkRow (i σ : ℕ) : List Bool :=
  (List.range (mOf G i)).map fun k => bitAt v (offB G i + σ * mOf G i + k)
/-- plan row `σ` of player `i`. -/
def plRow (i σ : ℕ) : List Bool :=
  (List.range (mOf G i)).map fun τ =>
    bitAt v (offB G i + mOf G i * mOf G i + σ * mOf G i + τ)
def rk (i σ : ℕ) : ℕ := (rkRow G v i σ).idxOf true

def validRank (i : ℕ) : Bool :=
  (List.range (mOf G i)).all (fun σ => (rkRow G v i σ).count true == 1) &&
  (List.range (mOf G i)).all (fun k =>
    ((List.range (mOf G i)).filter (fun σ => (rkRow G v i σ).getD k false)).length == 1)

/-- the plan row `σ` is a pure plan through `σ`. -/
def validPlan (i σ : ℕ) : Bool :=
  let d := dataI G i []
  let b := plRow G v i σ
  b.getD σ false && b.getD d.1 false &&
  (List.range d.2.1.length).all (fun j =>
    (((List.range (mOf G i)).filter (fun a => decOf d a == j + 1)).filter
      (fun a => b.getD a false)).length == (if b.getD (parOf d j) false then 1 else 0))

def validV : Bool :=
  (List.range (nP G)).all (fun i => validRank G v i &&
    (List.range (mOf G i)).all (fun σ => validPlan G v i σ))

/-- integer-scaled plan mixture `x̃_i[τ] = Σ_σ B^{m-1-π(σ)} b_σ[τ]`. -/
def xt (i : ℕ) : List ℕ :=
  (List.range (mOf G i)).map fun τ =>
    ((List.range (mOf G i)).map fun σ =>
      if (plRow G v i σ).getD τ false then Bs G ^ (mOf G i - 1 - rk G v i σ) else 0).sum

def xProf : List (List ℕ) := (List.range (nP G)).map (xt G v)

end

/-! ### Integer-scaled utilities and potential -/

section
variable (G : GD)

/-- `Q ∏_j E_j · u_k` at the integer profile `X`. -/
def Ut (X : List (List ℕ)) (k : ℕ) : ℤ :=
  (G.2.map fun t => zq G t k *
    ((List.range (nP G)).map fun j => (((X.getD j []).getD (t.2.getD j 0) 0 : ℕ) : ℤ)).prod).sum

/-- integer-scaled utility vector of player `i` (as rationals for the Lemma 4.1 routines). -/
def uvt (X : List (List ℕ)) (i : ℕ) : List ℚ :=
  (List.range (mOf G i)).map fun σ =>
    (((G.2.filter (fun t => t.2.getD i 0 == σ)).map fun t => zq G t i *
      (((List.range (nP G)).filter (· != i)).map fun j =>
        (((X.getD j []).getD (t.2.getD j 0) 0 : ℕ) : ℤ)).prod).sum : ℤ)

/-- hybrid profile: players `< r` from `X`, the others from `X0`. -/
def hyb (X X0 : List (List ℕ)) (r : ℕ) : List (List ℕ) :=
  (List.range (nP G)).map fun j => if j < r then X.getD j [] else X0.getD j []

/-- the base vertex code (good vertices for the zero utility). -/
def baseCode : List Bool :=
  (List.range (nP G)).flatMap fun i =>
    goodCode (dataI G i ((List.range (mOf G i)).map fun _ => 0))

def Phit (X : List (List ℕ)) : ℤ :=
  let X0 := xProf G (baseCode G)
  ((List.range (nP G)).map fun k => Ut G (hyb G X X0 (k + 1)) k - Ut G (hyb G X X0 k) k).sum

/-- `N`-bit big-endian code of a natural number. -/
def bitsN (N x : ℕ) : List Bool := (List.range N).map fun k => x.testBit (N - 1 - k)

end

/-! ### Successor, value, decoder -/

section
variable (G : GD) (v : List Bool)

/-- the good vertex of player `i` against the current profile. -/
def goodI (i : ℕ) : List Bool := goodCode (dataI G i (uvt G (xProf G v) i))

/-- replace player `i`'s block of `v`. -/
def replB (i : ℕ) (blk : List Bool) : List Bool :=
  v.take (offB G i) ++ blk ++ v.drop (offB G (i + 1))

/-- player `i` strictly improves by switching to its good vertex. -/
def improves (i : ℕ) : Bool :=
  decide (Ut G (xProf G v) i < Ut G (xProf G (replB G v i (goodI G v i))) i)

def Sv : List Bool :=
  if validV G v then
    match (List.range (nP G)).find? (improves G v) with
    | some i => replB G v i (goodI G v i)
    | none => v
  else baseCode G ++ List.replicate (Nb G - offB G (nP G)) false

def Vv : List Bool :=
  if validV G v then bitsN (Nb G) ((Cst G : ℤ) - Phit G (xProf G v)).toNat
  else List.replicate (Nb G) true

/-- top-ranked plan of player `i` as a rational vector. -/
def topPlan (i : ℕ) : List ℚ :=
  let σ0 := ((List.range (mOf G i)).find? (fun σ => rk G v i σ == 0)).getD 0
  (plRow G v i σ0).map fun b => if b then 1 else 0

def decodeAns : List Bool :=
  ProperEqExtensive.encList id ((List.range (nP G)).map fun i =>
    ProperEqExtensive.encList ProperEqExtensive.encRat (topPlan G v i))

end

/-! ### The functions on bit strings -/

open AMRangeAvoid.Characterization

/-- `S` on `⟨c, v⟩`. -/
def SF (w : List Bool) : List Bool :=
  match readFrames 2 w with
  | some ([c, v], _) => Sv (parseG c) v
  | _ => []

/-- `V` on `⟨c, v⟩`. -/
def VF (w : List Bool) : List Bool :=
  match readFrames 2 w with
  | some ([c, v], _) => Vv (parseG c) v
  | _ => []

/-- the number of vertex bits of the instance `c`. -/
def NF (c : List Bool) : ℕ := Nb (parseG c)

/-- the answer decoder: game prefix `c` and the LocalOpt answer `y = encBits v`. -/
def ansF (c y : List Bool) : List Bool :=
  decodeAns (parseG c) ((List.range (y.length / 2)).map fun k => y.getD (2 * k + 1) false)

/-! ### Images of a game -/

def decN {k : ℕ} : Option (Fin k) → ℕ
  | none => 0
  | some j => j.val + 1

/-- the parsed form of a decision problem. -/
def pdImg (T : TFDP) : PD :=
  ((T.root : ℕ), List.ofFn (fun j => (T.parent j : ℕ)), List.ofFn (fun σ => decN (T.dec σ)))

/-- the parsed form of a leaf term. -/
def tImg (Γ : EFG) (t : EFGTerm Γ.n Γ.T) : TMr := (List.ofFn t.pay, List.ofFn (fun l => (t.seq l : ℕ)))

/-- the parsed form of a game. -/
def gImg (Γ : EFG) : GD := (List.ofFn (fun i => pdImg (Γ.T i)), Γ.terms.map (tImg Γ))

end ProperEqExtensive.PLSA


