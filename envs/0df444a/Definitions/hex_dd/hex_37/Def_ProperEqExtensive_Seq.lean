-- Prove2me | Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
-- name    : ProperEqExtensive_Seq
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:11.091187+00:00
-- url     : https://prove2.me/theorems/dd376c3b-50e8-52fd-8f99-bc293238b6c8
-- title:
--   Tree-form decision problems, sequence form, u*(σ), sequentially proper responses, extensive-form games and their equilibrium search problems
-- statement:
--   A tree-form decision problem (§2.1) has sequences (observation points) $\Sigma$, decision points $J$, a parent sequence $p_j$ for each $j$, and for each non-root sequence $\sigma=ja$ its decision point; the root is $\varnothing$, every decision point has an action, and a depth function makes it a tree. Its sequence-form polytope is $x[\varnothing]=1$, $x[p_j]=\sum_{a\in A_j}x[ja]$, $x\ge0$, and its pure strategies $S$ are the 0/1 points; $S_\sigma=\{s\in S:s[\sigma]=1\}$. LP (3): $u^*(\sigma)=\max\{\langle x,u\rangle:x\in X,x[\sigma]=1\}$. $x$ is an $\varepsilon$-sequentially proper best response if $x\in X$, $x[\sigma]>0$ for all $\sigma$, and $x[\sigma]\le\varepsilon x[\sigma']$ whenever $u^*(\sigma)<u^*(\sigma')$; the LP (4) version replaces positivity by $x[\sigma]\ge(\varepsilon/2)^d$, $d=|\Sigma|$. A symbolic response is a vector of polynomials in $\varepsilon$ whose value is an $\varepsilon$-sequentially proper best response for all sufficiently small $\varepsilon>0$. An extensive-form game has players with decision problems and leaf terms (rational chance-weighted payoffs and one sequence per player); $u_i(x)=\sum_{z}\mathrm{pay}_i(z)\prod_jx_j[\sigma_j(z)]$, and $u_i(\cdot,x_{-i})$ is a vector on $\Sigma_i$. Its polytope game has pure strategies the pure sequence-form strategies. $\varepsilon$-sequentially proper equilibria (both versions), sequentially proper equilibria (limits as $\varepsilon\to0^+$), polymatrix games ($u_i=\sum_{j\ne i}x_i^\top A_{ij}x_j$ on the strategy polytopes) and exact potential games (on pure profiles) are defined as on pp. 10, 14. The near and exact search problems: input the game (and rational $\delta>0$); output a rational profile within Euclidean distance $\delta$ of (resp. equal to) a normal-form proper equilibrium; inputs outside the class are unconstrained.
--
--   **Formalization Note** The paper does not fix an encoding of extensive-form games; the leaf-term (sequence-form) encoding is the standard one, of size linear in the game tree.
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, §2.1, pp. 5-6 (PDF 7-8); §4, pp. 9-10 (PDF 11-12); p. 14 (PDF 16); §2.2.2, p. 7 (PDF 9)

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

open Filter Topology

noncomputable section

namespace ProperEqExtensive

open Classical

/-! ### Tree-form decision problems and sequence form (§2.1, pp. 5-6, PDF 7-8) -/

/-- arXiv:2602.10096v1, §2.1, p. 5 (PDF 7): a tree-form decision problem. The observation points
(sequences) are `Fin m`, the decision points are `Fin k`. Every decision point `j` has a parent
sequence `p_j = parent j`; every non-root sequence `σ = ja` hangs below exactly one decision point
`dec σ = some j` (the action `a` is the edge `j → σ`); the root `∅` hangs below none. Every
decision point has at least one action, and a depth function makes the graph a rooted tree (so
observation and decision points alternate and every leaf is a sequence). -/
structure TFDP where
  m : ℕ
  k : ℕ
  root : Fin m
  parent : Fin k → Fin m
  dec : Fin m → Option (Fin k)
  dec_eq_none_iff : ∀ σ, dec σ = none ↔ σ = root
  actions_nonempty : ∀ j, ∃ σ, dec σ = some j
  depth : Fin m → ℕ
  depth_lt : ∀ σ j, dec σ = some j → depth (parent j) < depth σ

namespace TFDP

variable (T : TFDP)

/-- The actions (child sequences `ja`) of decision point `j`. -/
def acts (j : Fin T.k) : Finset (Fin T.m) := Finset.univ.filter (fun σ => T.dec σ = some j)

/-- The parent sequence `p_j` of a non-root sequence `σ = ja` (the root is its own parent). -/
def pseq (σ : Fin T.m) : Fin T.m :=
  match T.dec σ with
  | some j => T.parent j
  | none => σ

/-- `Anc τ σ`: the sequence `τ` lies on the root-to-`σ` path (`τ ⪰ σ`). -/
def Anc (τ σ : Fin T.m) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ j, T.dec b = some j ∧ T.parent j = a) τ σ

/-- `InSub j σ`: the sequence `σ` lies in the subtree of decision point `j` (`j ⪰ σ`). -/
def InSub (j : Fin T.k) (σ : Fin T.m) : Prop := ∃ τ, T.dec τ = some j ∧ T.Anc τ σ

/-- The sequence-form polytope `X`: `x[∅] = 1`, `x[p_j] = ∑_{a ∈ A_j} x[ja]`, `x ≥ 0`. -/
def seqPoly : Set (Fin T.m → ℝ) :=
  {x | x T.root = 1 ∧ (∀ j, x (T.parent j) = ∑ σ ∈ T.acts j, x σ) ∧ ∀ σ, 0 ≤ x σ}

/-- The 0/1 vector of a Boolean vector. -/
def toReal (b : Fin T.m → Bool) : Fin T.m → ℝ := fun σ => if b σ then 1 else 0

/-- The pure sequence-form strategies `S ⊂ {0,1}^Σ`: the 0/1 points of the sequence-form polytope
(its vertices). -/
def pure : Finset (Fin T.m → ℝ) :=
  (Finset.univ.filter (fun b : Fin T.m → Bool => T.toReal b ∈ T.seqPoly)).image T.toReal

/-- `S_σ`: the pure strategies that play to the sequence `σ`. -/
def pureThrough (σ : Fin T.m) : Finset (Fin T.m → ℝ) := T.pure.filter (fun s => s σ = 1)

/-- LP (3), p. 9 (PDF 11): `u*(σ) = max {⟨x,u⟩ : x ∈ X, x[σ] = 1}` (the feasible set is a
nonempty compact face of `X`). -/
def ustar (u : Fin T.m → ℝ) (σ : Fin T.m) : ℝ :=
  sSup ((fun x => ip u x) '' {x | x ∈ T.seqPoly ∧ x σ = 1})

/-- p. 10 (PDF 12): `x` is an `ε`-sequentially proper best response to `u`: `x ∈ X` is fully mixed
and `x[σ] ≤ ε · x[σ']` whenever `u*(σ) < u*(σ')`, for all pairs `σ, σ'`. -/
def IsSeqProperBR (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ) : Prop :=
  x ∈ T.seqPoly ∧ (∀ σ, 0 < x σ) ∧ ∀ σ σ', T.ustar u σ < T.ustar u σ' → x σ ≤ ε * x σ'

/-- LP (4), p. 10 (PDF 12): the paper's convention after Lemma 4.1: `x ∈ X`,
`x[σ] ≥ (ε/2)^d` for all `σ` (`d = |Σ|`), and `x[σ] ≤ ε · x[σ']` whenever `u*(σ) < u*(σ')`. -/
def IsSeqProperBRFloor (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ) : Prop :=
  x ∈ T.seqPoly ∧ (∀ σ, (ε / 2) ^ T.m ≤ x σ) ∧ ∀ σ σ', T.ustar u σ < T.ustar u σ' → x σ ≤ ε * x σ'

/-- A symbolic `ε`-sequentially proper best response: a vector of polynomials in `ε` whose value
is an `ε`-sequentially proper best response for every sufficiently small `ε > 0`. -/
def IsSymbolicSeqProperBR (u : Fin T.m → ℝ) (P : Fin T.m → Polynomial ℚ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    T.IsSeqProperBR u ε (fun σ => Polynomial.eval₂ (algebraMap ℚ ℝ) ε (P σ))

/-- Code of a tree-form decision problem. -/
def enc : List Bool :=
  encNat T.m ++ encNat T.k ++ encNat T.root ++
    encList encNat (List.ofFn fun j => (T.parent j : ℕ)) ++
    encList encOptNat (List.ofFn fun σ => (T.dec σ).map (fun j : Fin T.k => (j : ℕ)))

end TFDP

/-- Polynomial `∑ q_e ε^e` given by a list of terms `(q_e, e)`. -/
def polyOfTerms (l : List (ℚ × ℕ)) : Polynomial ℚ :=
  (l.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2)).sum

/-- Code of a polynomial given by its list of terms (coefficient, exponent in binary). -/
def encPolyTerms (l : List (ℚ × ℕ)) : List Bool := encList (fun t => encRat t.1 ++ encNat t.2) l

/-! ### Extensive-form games in sequence form -/

/-- One leaf term of an extensive-form game: the (chance-weighted) payoffs of the players and the
last sequence of each player on the path to the leaf. -/
structure EFGTerm (n : ℕ) (T : Fin n → TFDP) where
  pay : Fin n → ℚ
  seq : ∀ i, Fin (T i).m

/-- An extensive-form game in sequence form (§2.1): `n` players, player `i` with tree-form decision
problem `T i`, and utilities `u_i(x) = ∑_{leaves z} pay_i(z) ∏_j x_j[σ_j(z)]` (multilinear in the
sequence-form strategies). -/
structure EFG where
  n : ℕ
  T : Fin n → TFDP
  terms : List (EFGTerm n T)

namespace EFG

variable (Γ : EFG)

/-- A profile of sequence-form vectors. -/
abbrev Profile : Type := ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℝ

/-- Utility of player `i` at a profile. -/
def U (i : Fin Γ.n) (x : Γ.Profile) : ℝ :=
  (Γ.terms.map (fun t => (t.pay i : ℝ) * ∏ j, x j (t.seq j))).sum

/-- Player `i`'s utility vector `u_i(·, x_{-i}) ∈ ℝ^{Σ_i}` (the utility is linear in `x_i`). -/
def uvec (i : Fin Γ.n) (x : Γ.Profile) : Fin (Γ.T i).m → ℝ := fun σ =>
  ((Γ.terms.filter (fun t => t.seq i = σ)).map
    (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum

/-- The extensive-form game as a polytope game: player `i`'s vertices are its pure sequence-form
strategies. -/
def toVGame : VGame (Fin Γ.n) (fun i => Fin (Γ.T i).m) := ⟨fun i => (Γ.T i).pure, Γ.U⟩

/-- `x` is a normal-form proper equilibrium (as a point of `∏ X_i`). -/
def IsNFProperEqPoint (x : Γ.Profile) : Prop := Γ.toVGame.IsProperEqPoint x

/-- `ε`-sequentially proper equilibrium (p. 10): every player plays an `ε`-sequentially proper
best response to its utility vector. -/
def IsEpsSeqProperEq (ε : ℝ) (x : Γ.Profile) : Prop :=
  ∀ i, (Γ.T i).IsSeqProperBR (Γ.uvec i x) ε (x i)

/-- The same with the LP (4) convention (coordinate floor `(ε/2)^{d_i}`). -/
def IsEpsSeqProperEqFloor (ε : ℝ) (x : Γ.Profile) : Prop :=
  ∀ i, (Γ.T i).IsSeqProperBRFloor (Γ.uvec i x) ε (x i)

/-- Sequentially proper equilibrium (p. 10): a limit of `ε(t)`-sequentially proper equilibria
with `ε(t) > 0`, `ε(t) → 0`. -/
def IsSeqProperEq (x : Γ.Profile) : Prop :=
  ∃ (xt : ℕ → Γ.Profile) (εt : ℕ → ℝ), (∀ t, 0 < εt t) ∧ Tendsto εt atTop (𝓝 0) ∧
    Tendsto xt atTop (𝓝 x) ∧ ∀ t, Γ.IsEpsSeqProperEq (εt t) (xt t)

/-- p. 14 (PDF 16): a polymatrix extensive-form game: on the product of the sequence-form
polytopes, each `u_i(x_i, x_{-i}) = ∑_{j ≠ i} x_iᵀ A_{ij} x_j` is linear in `x_i` and in `x_{-i}`. -/
def IsPolymatrix : Prop :=
  ∀ i, ∃ A : ∀ j, Fin (Γ.T i).m → Fin (Γ.T j).m → ℝ, ∀ x : Γ.Profile, (∀ j, x j ∈ (Γ.T j).seqPoly) →
    Γ.U i x = ∑ j ∈ Finset.univ.erase i, ∑ σ, ∑ τ, A j σ τ * x i σ * x j τ

/-- An (exact) potential game: some `Φ` on pure profiles with
`u_i(a, s_{-i}) − u_i(s) = Φ(a, s_{-i}) − Φ(s)` for every player, pure profile and deviation. -/
def IsPotential : Prop :=
  ∃ Φ : (∀ i, ↥((Γ.T i).pure)) → ℝ, ∀ (i : Fin Γ.n) (s : ∀ i, ↥((Γ.T i).pure)) (a : ↥((Γ.T i).pure)),
    Γ.toVGame.toNF.u i (Function.update s i a) - Γ.toVGame.toNF.u i s =
      Φ (Function.update s i a) - Φ s

/-- Euclidean distance between profiles (all coordinates of all players). -/
def profDist (x y : Γ.Profile) : ℝ := Real.sqrt (∑ i, ∑ σ, (x i σ - y i σ) ^ 2)

/-- The real profile of a rational profile. -/
def ofRat (x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ) : Γ.Profile := fun i σ => (x i σ : ℝ)

/-- Code of a rational profile. -/
def encProfile (x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ) : List Bool :=
  encList id (List.ofFn fun i => encRatVec (x i))

/-- Code of the game: players' decision problems, then the leaf terms. -/
def enc : List Bool :=
  encNat Γ.n ++ encList id (List.ofFn fun i => (Γ.T i).enc) ++
    encList (fun t : EFGTerm Γ.n Γ.T =>
      encRatVec t.pay ++ encList encNat (List.ofFn fun i => (t.seq i : ℕ))) Γ.terms

/-- Total dimension `d = ∑_i d_i`. -/
def dim : ℕ := ∑ i, (Γ.T i).m

/-- Offset of player `i`'s block in the flattened profile vector. -/
def off (i : Fin Γ.n) : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin Γ.n => j < i), (Γ.T j).m

/-- The profile stored in coordinates `1, …, d` of a circuit input/output assignment `v`
(coordinate `0` is `ε`). -/
def unflat (v : ℕ → ℝ) : Γ.Profile := fun i σ => v (1 + Γ.off i + σ)

end EFG

/-- §2.2.2: the problem of computing a `δ`-near normal-form proper equilibrium of an
extensive-form game in the class `C`. Input: the game and a rational `δ > 0`. Solutions: rational
profiles within Euclidean distance `δ` of an exact normal-form proper equilibrium. Inputs outside
the class are unconstrained. -/
def nearPEProblem (C : EFG → Prop) : SearchProblem := fun c =>
  {y | (¬ ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ) ∨
    ∃ (Γ : EFG) (δ : ℚ), C Γ ∧ 0 < δ ∧ c = Γ.enc ++ encRat δ ∧
      ∃ x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, y = Γ.encProfile x ∧
        ∃ xs : Γ.Profile, Γ.IsNFProperEqPoint xs ∧ Γ.profDist (Γ.ofRat x) xs ≤ δ}

/-- The problem of computing an exact (rational) normal-form proper equilibrium of an
extensive-form game in the class `C`. -/
def exactPEProblem (C : EFG → Prop) : SearchProblem := fun c =>
  {y | (¬ ∃ Γ : EFG, C Γ ∧ c = Γ.enc) ∨
    ∃ Γ : EFG, C Γ ∧ c = Γ.enc ∧
      ∃ x : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, y = Γ.encProfile x ∧ Γ.IsNFProperEqPoint (Γ.ofRat x)}

end ProperEqExtensive


