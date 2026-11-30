-- Prove2me | Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL
-- name    : CorrelatedAuctionComplexity_Main_MemL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:23:15.366931+00:00
-- url     : https://prove2.me/theorems/25a8569f-a20d-50f4-bbba-0b75ff781075
-- title:
--   List-level DFPA utilities, Nash map and cube normalisation (membership machinery)
-- statement:
--   List-level machinery for the PPAD membership of approximate mixed Bayes–Nash equilibria of a discrete first-price auction with correlated prior (DFPA).
--
--   **Reading an instance.** From the packed natural-number list $ns$ of an encoded DFPA $A=(N,B,\mathcal V,\mathcal D)$ one reads the number of bidders $n$, the number of bids $K=|B|$, the number of prior atoms $m$, the bids $b_0<b_1<\dots<b_{K-1}$, the value $v^d_i$ of bidder $i$ in atom $d$ and the mass $\mathcal D(v^d)$. The types of bidder $i$ are the sorted distinct values $v^d_i$, and the *clones* $(i,v)$ are listed bidder by bidder, types ascending. A profile is a vector $\sigma\in\mathbb Q^{dK}$ indexed by (clone, bid).
--
--   **Exact utilities (Lemma 15).** For bidder $i$ with type $v$ deviating to bid $b$, in atom $d$ the other bidders $j$ play $\sigma_{(j,v^d_j)}$; with $\ell_j=\Pr[\text{bid}<b]$ and $t_j=\Pr[\text{bid}=b]$ the recurrence
--   $$D_{r,k}=\ell_r D_{r-1,k}+t_r D_{r-1,k-1},\qquad D_{0,0}=1,$$
--   gives the probability that exactly $k$ others tie at $b$ and none bids higher, and the expected payoff is $(v-b)\sum_k D_{k}/(k+1)$. The conditional utility $u_{i,v}(b)$ averages these over the atoms with $v^d_i=v$, weighted by $\mathcal D(v^d)$. Each entry of the recurrence is capped at a size bound that is never reached on genuine probability data (it only serves the polynomial running-time proof).
--
--   **Nash map and normalisation.** For a profile $\sigma$ and clone $c=(i,v)$ with legal bids $L_c=\{b\le v\}$, $U_c=\sum_b\sigma_{c,b}u_c(b)$, $\varphi_{c,b}=\max(0,u_c(b)-U_c)$ and
--   $$f(\sigma)_{c,b}=\frac{\sigma_{c,b}+\varphi_{c,b}}{1+\sum_{a\in L_c}\varphi_{c,a}}\quad(b\in L_c),\qquad f(\sigma)_{c,b}=0\ (b\notin L_c).$$
--   A cube point $z\in[0,1]^{dK}$ is normalised to the legal profile $\rho(z)_{c,b}=(z_{c,b}+h)/(\sum_{a\in L_c}z_{c,a}+h|L_c|)$ for $b\in L_c$ (and $0$ otherwise). The cube map is $T=f\circ\rho$, the answer for a cube point $z$ is the encoding of $\rho(z)$.
--
--   **Constants.** For accuracy $\varepsilon$: $\delta=\min(\varepsilon,1)^2/(16K^3)$, $h=\delta/(8(K+1))$, Lipschitz bound $L=8(n+2)(K+1)^3/h$, and grid size $M=\lceil (D+1)D(2(D+1)(1+L)+2)/h\rceil+1$ with $D$ the dimension.
--
--   **Formalization Note** All objects are computable functions on lists (`nsOf`, `clonesL`, `uQ`, `UL`, `nashL`, `rhoL`, `cubeMap`, `ansOf`, `MOf`, `LOf`, `dimOf`); `clonesA` and `pOfL` connect them with a decoded `DFPA (Fin n)`.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, arXiv:2610.07858v1, Section 4.7 (Lemma 15, proof of Lemma 16: Nash's map and Etessami–Yannakakis weak fixed points) and Section 5.2 (Definition 18, hypergraph decomposition into clones)

import Definitions.hex_ea.hex_86.Def_CorrelatedAuctionComplexity_Main_SearchProblems

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL

/-! List-level reading of a DFPA instance from the packed list `ns = unpack s` of `encodeD`. -/

/-- number of bidders, bids and prior atoms (capped by the list length) -/
def nOf (ns : List ℕ) : ℕ := min (ns.getD 0 0) ns.length
def kOf (ns : List ℕ) : ℕ := min (ns.getD 1 0) ns.length
def mOf (ns : List ℕ) : ℕ := min (ns.getD 2 0) ns.length

/-- the `a`-th bid (ascending order), the value of bidder `i` in atom `d`, the mass of atom `d` -/
def bidAt (ns : List ℕ) (a : ℕ) : ℚ := ratAt ns (3 + 2 * a)
def valAt (ns : List ℕ) (d i : ℕ) : ℚ := ratAt ns (3 + 2 * kOf ns + d * (2 * nOf ns + 2) + 2 * i)
def massAt (ns : List ℕ) (d : ℕ) : ℚ := ratAt ns (3 + 2 * kOf ns + d * (2 * nOf ns + 2) + 2 * nOf ns)

/-- the sorted list of types (support values) of bidder `i` -/
def typesL (ns : List ℕ) (i : ℕ) : List ℚ :=
  (((List.range (mOf ns)).map fun d => valAt ns d i).dedup).mergeSort (fun a b => decide (a ≤ b))

/-- clones `(i,v)` in lexicographic order (bidder, then ascending type) -/
def clonesL (ns : List ℕ) : List (ℕ × ℚ) :=
  (List.range (nOf ns)).flatMap fun i => (typesL ns i).map fun v => (i, v)

/-- dimension of the profile vector: one coordinate per (clone, bid) -/
def dimL (ns : List ℕ) : ℕ := (clonesL ns).length * kOf ns

/-! Exact expected payoffs (Lemma 15) with a size cap that never triggers on genuine data. -/

def capQ (S : ℕ) (x : ℚ) : ℚ := if x.num.natAbs.size ≤ S ∧ x.den.size ≤ S then x else 0

/-- one step `D_{r,k} = ℓ_r D_{r-1,k} + t_r D_{r-1,k-1}` of the tie recurrence, rows of fixed length `m+1` -/
def tieStepC (S m : ℕ) (row : List ℚ) (q : ℚ × ℚ) : List ℚ :=
  (List.range (m + 1)).map fun k =>
    capQ S (q.1 * row.getD k 0 + q.2 * (if k = 0 then 0 else row.getD (k - 1) 0))

def tieRowC (S m : ℕ) (lts : List (ℚ × ℚ)) : List ℚ :=
  lts.foldl (tieStepC S m) ((List.range (m + 1)).map fun k => if k = 0 then 1 else 0)

/-- `∑_k D_k / (k+1)`, the probability-weighted share of the item when tying -/
def winC (S m : ℕ) (lts : List (ℚ × ℚ)) : ℚ :=
  ((List.range (m + 1)).map fun k => (tieRowC S m lts).getD k 0 / ((k + 1 : ℕ) : ℚ)).sum

/-- size cap used for the profile vector `σ` -/
def capS (ns : List ℕ) (σ : List ℚ) : ℕ := 2 * (nOf ns + 1) * ((σ.map fun q => q.den.size).sum + 1)

/-- `(Pr[bid < b], Pr[bid = b])` of the clone `(j,w)` under the profile vector `σ` -/
def ltPair (ns : List ℕ) (cl : List (ℕ × ℚ)) (σ : List ℚ) (j : ℕ) (w b : ℚ) : ℚ × ℚ :=
  ((((List.range (kOf ns)).filter fun a => decide (bidAt ns a < b)).map fun a =>
      σ.getD (cl.idxOf (j, w) * kOf ns + a) 0).sum,
   (((List.range (kOf ns)).filter fun a => decide (bidAt ns a = b)).map fun a =>
      σ.getD (cl.idxOf (j, w) * kOf ns + a) 0).sum)

/-- expected share of bidder `i` bidding `b` in the auction of atom `d` -/
def atomWin (ns : List ℕ) (cl : List (ℕ × ℚ)) (σ : List ℚ) (d i : ℕ) (b : ℚ) : ℚ :=
  winC (capS ns σ) (nOf ns)
    (((List.range (nOf ns)).filter fun j => decide (j ≠ i)).map fun j => ltPair ns cl σ j (valAt ns d j) b)

/-- conditional expected utility of bidder `i` with type `v` deviating to the pure bid `b` -/
def uQ (ns : List ℕ) (cl : List (ℕ × ℚ)) (σ : List ℚ) (i : ℕ) (v b : ℚ) : ℚ :=
  (((List.range (mOf ns)).filter fun d => decide (valAt ns d i = v)).map fun d =>
      massAt ns d * ((v - b) * atomWin ns cl σ d i b)).sum /
    (((List.range (mOf ns)).filter fun d => decide (valAt ns d i = v)).map fun d => massAt ns d).sum

/-- pure-bid utilities of all coordinates -/
def UL (ns : List ℕ) (cl : List (ℕ × ℚ)) (σ : List ℚ) : List ℚ :=
  (List.range (cl.length * kOf ns)).map fun x =>
    uQ ns cl σ (cl.getD (x / kOf ns) (0, 0)).1 (cl.getD (x / kOf ns) (0, 0)).2 (bidAt ns (x % kOf ns))

/-! Nash's map on the clone game (legal bids only) and the normalisation of the cube. -/

def legalSum (ns : List ℕ) (v : ℚ) (f : ℕ → ℚ) : ℚ :=
  (((List.range (kOf ns)).filter fun a => decide (bidAt ns a ≤ v)).map f).sum

def nashL (ns : List ℕ) (cl : List (ℕ × ℚ)) (σ U : List ℚ) : List ℚ :=
  (List.range (cl.length * kOf ns)).map fun x =>
    let c := x / kOf ns
    let v := (cl.getD c (0, 0)).2
    let ut := ((List.range (kOf ns)).map fun a => σ.getD (c * kOf ns + a) 0 * U.getD (c * kOf ns + a) 0).sum
    if bidAt ns (x % kOf ns) ≤ v then
      (σ.getD x 0 + max 0 (U.getD x 0 - ut)) /
        (1 + legalSum ns v (fun a => max 0 (U.getD (c * kOf ns + a) 0 - ut)))
    else 0

/-- normalisation `ρ` of a cube point to a legal profile vector (blocks are lotteries on legal bids) -/
def rhoL (ns : List ℕ) (cl : List (ℕ × ℚ)) (h : ℚ) (z : List ℚ) : List ℚ :=
  (List.range (cl.length * kOf ns)).map fun x =>
    let c := x / kOf ns
    let v := (cl.getD c (0, 0)).2
    if bidAt ns (x % kOf ns) ≤ v then
      (z.getD x 0 + h) /
        (legalSum ns v (fun a => z.getD (c * kOf ns + a) 0) + h * (legalSum ns v (fun _ => 1)))
    else 0

/-! Constants for a fixed accuracy `ε`. -/

/-- the unpacked natural list of an instance string (empty if malformed) -/
def nsOf (s : List Bool) : List ℕ := (unpack s).getD []

/-- weak-fixed-point tolerance `δ = min(ε,1)^2 / (16 K^3)` -/
def deltaOf (ε : ℚ) (K : ℕ) : ℚ := (min ε 1) ^ 2 / (16 * (K : ℚ) ^ 3)
/-- normalisation offset `h = δ / (8 (K+1))` -/
def hOf (ε : ℚ) (K : ℕ) : ℚ := deltaOf ε K / (8 * ((K : ℚ) + 1))
/-- Lipschitz constant of the cube map -/
def lipOf (ε : ℚ) (n K : ℕ) : ℚ := 8 * ((n : ℚ) + 2) * ((K : ℚ) + 1) ^ 3 / hOf ε K
/-- grid size `M ≥ (d+1) d (2(d+1)(1+L)+2) / h` -/
def gridOf (ε : ℚ) (n K d : ℕ) : ℕ :=
  ⌈((d : ℚ) + 1) * ((d : ℚ) * (2 * ((d : ℚ) + 1) * (1 + lipOf ε n K) + 2)) / hOf ε K⌉₊ + 1

/-- the cube map `T_s = nash ∘ ρ` -/
def cubeMap (ε : ℚ) (s : List Bool) (z : List ℚ) : List ℚ :=
  let l := nsOf s
  let cl := clonesL l
  let σ := rhoL l cl (hOf ε (kOf l)) z
  nashL l cl σ (UL l cl σ)

/-- the answer: the encoded normalised profile -/
def ansOf (ε : ℚ) (s : List Bool) (z : List ℚ) : List Bool :=
  pack ((rhoL (nsOf s) (clonesL (nsOf s)) (hOf ε (kOf (nsOf s))) z).flatMap ratCode)

def dimOf (s : List Bool) : ℕ := dimL (nsOf s)
def MOf (ε : ℚ) (s : List Bool) : ℕ := gridOf ε (nOf (nsOf s)) (kOf (nsOf s)) (dimOf s)
def LOf (ε : ℚ) (s : List Bool) : ℚ := lipOf ε (nOf (nsOf s)) (kOf (nsOf s))

/-! Semantic side: the clone order of a decoded DFPA and the profile read off a coordinate vector. -/

/-- clones `(i,v)` of a DFPA in the order of `encodeDProfile` -/
def clonesA {n : ℕ} (A : DFPA (Fin n)) : List (ℕ × ℚ) :=
  (List.finRange n).flatMap fun i => (ordered (A.types i)).map fun v => (i.val, v.val)

/-- the rational profile whose `(i,v,b)` entry is the coordinate `idx(i,v)·|B| + idx(b)` of `σ` -/
def pOfL {n : ℕ} (A : DFPA (Fin n)) (σ : List ℚ) : A.RatProfile := fun i v b =>
  σ.getD ((clonesA A).idxOf (i.val, v.val) * A.bids.card + (ordered A.bids).idxOf b) 0

end CorrelatedAuctionComplexity.Main.MemL


