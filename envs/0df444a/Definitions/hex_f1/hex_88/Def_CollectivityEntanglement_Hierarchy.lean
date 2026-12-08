-- Prove2me | Definitions.hex_f1.hex_88.Def_CollectivityEntanglement_Hierarchy
-- name    : CollectivityEntanglement_Hierarchy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:03.631053+00:00
-- url     : https://prove2.me/theorems/f188c6d5-4d79-5f07-86d8-6b3155d10512
-- title:
--   The mean-field renormalization-group hierarchy as data
-- statement:
--   A `Skeleton` (tilings: stage sides, block sides $\ell_t$, cutoffs $z_t$, parent maps, depth; exactness) and a `Hierarchy` (effective dimensions, reference vectors at every stage, block coisometries $V_{s+1,j}$ with $V^\dagger V=\Pi^{(s)}_{L_j,\le z_{s+1}}$, $VV^\dagger=1$, Eqs. (S.232)-(S.237)); the global and cumulative maps $V_{s+1}$, $V_{k\to s}$, $P_{k\to s}$, $O^{[k\to s]}$ (S.238), (S.248); descendants $D_{k\leftarrow s}(v)$ (S.252); $\ell_{a:b}$, $Z_s$ (S.253); $\eta_{k+1:s}$ (S.313); $\chi_s$ (S.282); the effective Hamiltonians $H^{(s+1)}=V_{s+1}\acute H^{(s)}V_{s+1}^\dagger$ with terms (S.246); the reflection $u_v=P_v-Q_v$; the stage Kac form (S.258), (S.279); $J_K=\mu_0J$; $G_\alpha(\ell)$ (S.264), $F_\alpha(\ell,L)$ (S.265), $C_{D,\alpha}$ (S.267), $c_{\rm int}$ (S.287)-(S.288); the blocks of an exact cubic partition.
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Note 4, Eqs. (S.232)-(S.261), pp. 27-30 (PDF 42-45); Note 5, Eqs. (S.264)-(S.288), pp. 31-33 (PDF 46-48); Eq. (S.313), p. 36 (PDF 51)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace CollectivityEntanglement

/-!
# The mean-field renormalization-group hierarchy as data

D. Kim and T. Kuwahara, arXiv:2609.36113v2, Supplementary Note 4, Eqs. (S.232)-(S.261),
pp. 27-30 (PDF 42-45); Note 6 A, Eq. (S.313), p. 36 (PDF 51).

**Formalization Note.** The hierarchy is explicit data, never chosen inside a statement.
* A `Skeleton` fixes the exact cubic tilings: the side `side s` of the stage-`s` lattice
  `Λ^{(s)} = {0,…,side s − 1}^D` (`side 0 = ℓ_Λ`), the block sides `ℓ_t` and cutoffs `z_t` of the step
  `t−1 → t` (`ell t`, `z t`, `t ≥ 1`), the parent map of coordinates `par s : Fin (side s) →
  Fin (side (s+1))`, and the depth (number of steps). `IsExact` says that for every step `s < depth`
  the parent of a coordinate `a` is `⌊a/ℓ_{s+1}⌋` and `side s = ℓ_{s+1} · side (s+1)` (exact
  divisibility), so the blocks `L_j^{(s)} = {i : par(i) = j}` are the hypercubic blocks of side
  `ℓ_{s+1}` of an exact tiling.
* A `Hierarchy` adds the effective local dimensions `dim K_{s,j}` (stage 0: `d`), reference vectors
  `|0_i^{(s)}⟩` at every stage, and the block coisometries `V_{s+1,j} : ⊗_{i∈L_j} K_{s,i} → K_{s+1,j}`
  (Eq. (S.236)). `IsValid` asks the exact tiling, unit reference vectors at the defined stages
  `s ≤ depth`, and `V V† = 1`, `V†V = Π^{(s)}_{L_j,≤z_{s+1}}` (Eq. (S.237)) at every step. Whether the
  reference vectors are top eigenvectors of stage ground states is a separate hypothesis
  (`IsRefOf`) of the statements that use it, as in the paper.
* The global maps `V_{s+1} = ⊗_j V_{s+1,j}` (Eq. (S.238)), the cumulative maps `V_{k→s}`,
  `P_{k→s}` (Eq. (S.248)) and the descendant sets `D_{k←s}(v)` (Eq. (S.252)) are computed from the
  data. For `s < k` the cumulative objects are `0`/`∅` (never used).
* The effective Hamiltonians are computed by the recursion (S.240)-(S.246): stage 0 is the
  microscopic `h`; stage `s+1` has terms `h_j^{(s+1)} = V_{s+1} H́^{(s)}_{L_j} V_{s+1}†` and
  `h_{jj'}^{(s+1)} = V_{s+1} H́^{(s)}_{L_j,L_{j'}} V_{s+1}†`, written on the full stage-`(s+1)` space (the
  other block coisometries contribute `V V† = 1`), where `H́^{(s)}` is the centering of stage `s` with
  the stage-`s` reference vectors.
-/

open Classical

/-- The side of the stage-`s` lattice: `ℓ_Λ` at stage `0`, `sideS s` at stage `s+1`. -/
def stageSide (ℓΛ : ℕ) (sideS : ℕ → ℕ) : ℕ → ℕ
  | 0 => ℓΛ
  | s + 1 => sideS s

/-- The tilings and cutoffs of a hierarchy (see the module note). -/
structure Skeleton (D ℓΛ : ℕ) where
  /-- number of renormalization steps -/
  depth : ℕ
  /-- `sideS s` is the side of the stage-`(s+1)` lattice -/
  sideS : ℕ → ℕ
  /-- `ell t = ℓ_t`, the block side of the step `t−1 → t` -/
  ell : ℕ → ℕ
  /-- `z t = z_t`, the deviation cutoff of the step `t−1 → t` -/
  z : ℕ → ℕ
  /-- the parent of a stage-`s` coordinate -/
  par : (s : ℕ) → Fin (stageSide ℓΛ sideS s) → Fin (stageSide ℓΛ sideS (s + 1))

namespace Skeleton

variable {D ℓΛ : ℕ} (S : Skeleton D ℓΛ)

/-- The side of the stage-`s` lattice. -/
def side (s : ℕ) : ℕ := stageSide ℓΛ S.sideS s

/-- The sites of the stage-`s` lattice `Λ^{(s)}`. -/
abbrev Site (s : ℕ) := Fin D → Fin (S.side s)

/-- `n^{(s)} = |Λ^{(s)}|` (Eq. (S.232)). -/
def nS (s : ℕ) : ℕ := S.side s ^ D

/-- The parent site of a stage-`s` site. -/
def parSite (s : ℕ) (i : S.Site s) : S.Site (s + 1) := fun k => S.par s (i k)

/-- The block `L_j^{(s)}` of stage-`s` sites grouped into the stage-`(s+1)` site `j`. -/
def blockSet (s : ℕ) (j : S.Site (s + 1)) : Finset (S.Site s) :=
  Finset.univ.filter fun i => S.parSite s i = j

/-- Exact cubic tilings at every step `s < depth` (Eq. (S.235) and Note 8 A): `ℓ_{s+1} ≥ 1`,
`side s = ℓ_{s+1} · side (s+1)` and `par(a) = ⌊a / ℓ_{s+1}⌋`. -/
def IsExact : Prop :=
  ∀ s, s < S.depth → 1 ≤ S.ell (s + 1) ∧ S.side s = S.ell (s + 1) * S.side (s + 1) ∧
    ∀ a : Fin (S.side s), ((S.par s a : ℕ)) = (a : ℕ) / S.ell (s + 1)

/-- The descendants `D_{k←s}(v) ⊆ Λ^{(k)}` of a stage-`s` site `v` (Eq. (S.252)); empty if
`s < k`. -/
def desc (k : ℕ) : (s : ℕ) → S.Site s → Finset (S.Site k)
  | 0 => fun v => if h : k = 0 then (by subst h; exact {v}) else ∅
  | s + 1 => fun v =>
      if k ≤ s then (Finset.univ.filter fun w : S.Site s => S.parSite s w = v).biUnion (desc k s)
      else if h : k = s + 1 then (by subst h; exact {v}) else ∅

/-- The stage-`k` descendant region `Y^{(k←s)} = ⋃_{v∈Y} D_{k←s}(v)` (Eq. (S.252)). -/
def descSet (k s : ℕ) (Y : Finset (S.Site s)) : Finset (S.Site k) := Y.biUnion (S.desc k s)

/-- `ℓ_{a:b} := Π_{t=a}^{b} ℓ_t` (Eq. (S.253)). -/
def ellProd (a b : ℕ) : ℕ := ∏ t ∈ Finset.Icc a b, S.ell t

/-- `Z_s := Π_{t=1}^{s} z_t` (Eq. (S.253)). -/
def Zs (s : ℕ) : ℕ := ∏ t ∈ Finset.Icc 1 s, S.z t

/-- `η_{k+1:s} := Π_{t=k+1}^{s} (2√z_t + √(z_t + 1))` (Eq. (S.313)); `η_s := η_{1:s}`. -/
def eta (k s : ℕ) : ℝ :=
  ∏ t ∈ Finset.Icc (k + 1) s, (2 * Real.sqrt (S.z t) + Real.sqrt ((S.z t : ℝ) + 1))

/-- `χ_s := Π_{t=1}^{s} (log(eℓ_t))^{1/2}` (Eq. (S.282)). -/
def chi (s : ℕ) : ℝ := ∏ t ∈ Finset.Icc 1 s, Real.sqrt (Real.log (Real.exp 1 * S.ell t))

/-- The local dimensions of every stage: `d` at stage `0`, `dimsS s` at stage `s+1`. -/
def dimsOf (d : ℕ) (dimsS : (s : ℕ) → S.Site (s + 1) → ℕ) : (s : ℕ) → S.Site s → ℕ
  | 0 => fun _ => d
  | s + 1 => dimsS s

end Skeleton

/-- An MFRG hierarchy given as data: tilings and cutoffs, effective local dimensions, reference
vectors and block coisometries (see the module note). -/
structure Hierarchy (D ℓΛ d : ℕ) where
  /-- the tilings and cutoffs -/
  skel : Skeleton D ℓΛ
  /-- `dimsS s j = dim K_{s+1,j}` -/
  dimsS : (s : ℕ) → skel.Site (s + 1) → ℕ
  /-- the reference vectors `|0_i^{(s)}⟩` -/
  ref : (s : ℕ) → RefVecs (skel.dimsOf d dimsS s)
  /-- the block coisometries `V_{s+1,j}` -/
  V : (s : ℕ) → (j : skel.Site (s + 1)) →
    Matrix (Fin (dimsS s j)) (CfgOn (skel.dimsOf d dimsS s) (skel.blockSet s j)) ℂ

namespace Hierarchy

variable {D ℓΛ d : ℕ} (H : Hierarchy D ℓΛ d)

/-- The local dimensions at stage `s`. -/
abbrev dims (s : ℕ) : H.skel.Site s → ℕ := H.skel.dimsOf d H.dimsS s

/-- `d^{(s)} := max_i dim K_{s,i}` (Eq. (S.232)). -/
def dMax (s : ℕ) : ℕ := Finset.univ.sup (H.dims s)

/-- The low-deviation projection `Π^{(s)}_{L_j,≤z}` on the block `L_j^{(s)}` (Eq. (S.235)), as an
operator on the block configurations. -/
def blockPiLe (s : ℕ) (j : H.skel.Site (s + 1)) (z : ℕ) :
    Matrix (CfgOn (H.dims s) (H.skel.blockSet s j)) (CfgOn (H.dims s) (H.skel.blockSet s j)) ℂ :=
  piLe (ι := ↥(H.skel.blockSet s j)) (dims := fun i => H.dims s i) (fun i => H.ref s i)
    Finset.univ z

/-- Validity of the data (see the module note): exact tilings, unit reference vectors at the
defined stages and coisometries `V_{s+1,j}` with `V V† = 1`, `V†V = Π^{(s)}_{L_j,≤z_{s+1}}`. -/
def IsValid : Prop :=
  H.skel.IsExact ∧ (∀ s, s ≤ H.skel.depth → (H.ref s).IsUnit) ∧
  ∀ s, s < H.skel.depth → ∀ j, IsCoisometryOnto (H.V s j) (H.blockPiLe s j (H.skel.z (s + 1)))

/-- The global coarse-graining map `V_{s+1} = ⊗_j V_{s+1,j}` (Eq. (S.238)). -/
def Vstep (s : ℕ) : Matrix (Cfg (H.dims (s + 1))) (Cfg (H.dims s)) ℂ :=
  fun y x => ∏ j, H.V s j (y j) (restrict (H.skel.blockSet s j) x)

/-- The compression `C_{s→s+1}(X) = V_{s+1} X V_{s+1}†` (Eq. (S.409)). -/
def Cstep (s : ℕ) (X : Op (H.dims s)) : Op (H.dims (s + 1)) := H.Vstep s * X * (H.Vstep s)ᴴ

/-- The cumulative map `V_{k→s} = V_s ⋯ V_{k+1}`, `V_{k→k} = 1` (Eq. (S.248)); `0` for `s < k`. -/
def Vto (k : ℕ) : (s : ℕ) → Matrix (Cfg (H.dims s)) (Cfg (H.dims k)) ℂ
  | 0 => if h : k = 0 then (by subst h; exact 1) else 0
  | s + 1 => if k ≤ s then H.Vstep s * Vto k s
      else if h : k = s + 1 then (by subst h; exact 1) else 0

/-- `P_{k→s} := V_{k→s}† V_{k→s}` (Eq. (S.248)). -/
def Pto (k s : ℕ) : Op (H.dims k) := (H.Vto k s)ᴴ * H.Vto k s

/-- `O^{[k→s]} := V_{k→s} O V_{k→s}†` (Eq. (S.248)). -/
def compress (k s : ℕ) (O : Op (H.dims k)) : Op (H.dims s) := H.Vto k s * O * (H.Vto k s)ᴴ

/-- One renormalization step of the Hamiltonian (Eqs. (S.245)-(S.246)): from the stage-`s`
decomposition `h`, center with the stage-`s` reference vectors and compress the block terms. -/
def nextHam (s : ℕ) (h : TwoLocal (H.dims s)) : TwoLocal (H.dims (s + 1)) where
  h1 j := H.Cstep s ((h.center (H.ref s)).internal (H.skel.blockSet s j))
  h2 j j' := if j = j' then 0 else
    H.Cstep s ((h.center (H.ref s)).inter (H.skel.blockSet s j) (H.skel.blockSet s j'))

/-- The stage-`s` Hamiltonian decomposition `H^{(s)} = Σ_i h_i^{(s)} + Σ_{i<j} h_{ij}^{(s)}`
(Eq. (S.240)), computed from the microscopic `h` (stage `0`). -/
def stageH (h : TwoLocal (microDims D ℓΛ d)) : (s : ℕ) → TwoLocal (H.dims s)
  | 0 => h
  | s + 1 => H.nextHam s (stageH h s)

/-- The stage-`s` reflection `u_v^{(s)} := P_v^{(s)} − Q_v^{(s)}` (Eq. (S.358)). -/
def reflection (s : ℕ) (v : H.skel.Site s) : Op (H.dims s) :=
  Pproj (H.ref s) v - Qproj (H.ref s) v

end Hierarchy

/-- The stage Kac form `J^{(s)}_{ij} = J^{(s)} µ^{(s)}_{ij} r_{ij}^{−α} / [n^{(s)}]^β` on a box of side
`L` (Eqs. (S.258), (S.279)), with `µ^{(s)}_{ij} = µ_s` on the Moore neighbourhood and `1` otherwise. -/
def stageKac (bc : BC) {D L : ℕ} (α Js μs : ℝ) (x y : Site D L) : ℝ :=
  Js * muW bc μs x y * ((dist bc x y : ℝ) ^ (-α)) / ((nSites D L : ℝ) ^ beta D α)

/-- `J_K := µ₀ J` (p. 33). -/
def JK (J μ0 : ℝ) : ℝ := μ0 * J

/-- `G_α(ℓ)` (Eq. (S.264)). -/
def Galpha (D : ℕ) (α : ℝ) (ℓ : ℝ) : ℝ :=
  if 2 * α < D + 1 then ℓ ^ ((D : ℝ) - α)
  else if 2 * α = D + 1 then ℓ ^ (((D : ℝ) - 1) / 2) * Real.sqrt (Real.log (Real.exp 1 * ℓ))
  else ℓ ^ (((D : ℝ) - 1) / 2)

/-- `F_α(ℓ, L)` (Eq. (S.265)): five branches; not the `F_α(n, m)` of Eq. (S.105). -/
def FalphaL (D : ℕ) (α : ℝ) (ℓ L : ℝ) : ℝ :=
  if α < D / 2 then ℓ ^ ((D : ℝ) / 2) * L ^ ((D : ℝ) / 2 - α)
  else if α = D / 2 then ℓ ^ ((D : ℝ) / 2) * Real.sqrt (Real.log (Real.exp 1 * L))
  else if α < (D + 1) / 2 then ℓ ^ ((D : ℝ) - α)
  else if α = (D + 1) / 2 then ℓ ^ (((D : ℝ) - 1) / 2) * Real.sqrt (Real.log (Real.exp 1 * ℓ))
  else ℓ ^ (((D : ℝ) - 1) / 2)

/-- The explicit `C_{D,α}` for `D/2 < α < (D+1)/2` (Eq. (S.267)). -/
def CDalpha (D : ℕ) (α : ℝ) : ℝ :=
  CD D * (1 + (D : ℝ) ^ ((D : ℝ) - α) * (1 + 1 / ((D : ℝ) - α)) + 1 / (2 * α - D) +
    1 / ((D : ℝ) + 1 - 2 * α))

/-- `c_int := max{1, C_far, D^α C_nb}` with `C_far := 16(2D)^α`, `C_nb := 16(C + C_D)`
(Eqs. (S.287)-(S.288)), for a value `C` of `C_{D,α}`. -/
def cintOf (D : ℕ) (α C : ℝ) : ℝ :=
  max 1 (max (16 * (2 * (D : ℝ)) ^ α) ((D : ℝ) ^ α * (16 * (C + CD D))))

/-- `c_int` with the explicit `C_{D,α}` of Eq. (S.267) (used for `D/2 < α < (D+1)/2`). -/
def cint (D : ℕ) (α : ℝ) : ℝ := cintOf D α (CDalpha D α)

/-- The block of side `m` of the exact cubic partition of a box of side `L` indexed by the coarse
site `v` (Lemma 9): the sites `x` with `⌊x_k / m⌋ = v_k` for every `k`. -/
def cubeBlock {D L Lc : ℕ} (m : ℕ) (v : Site D Lc) : Finset (Site D L) :=
  Finset.univ.filter fun x => ∀ k, (x k : ℕ) / m = (v k : ℕ)

end CollectivityEntanglement


