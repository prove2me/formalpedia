-- Prove2me | Definitions.hex_10.hex_8d.Def_CollectivityEntanglement_Transport
-- name    : CollectivityEntanglement_Transport
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:26:01.56293+00:00
-- url     : https://prove2.me/theorems/108d0f4c-9bef-5789-8101-7cf07d8f4981
-- title:
--   Transport maps, compressed fluctuations and the effective reflection cost
-- statement:
--   The microscopic Hermitian operator basis and its coefficient operators (S.188)-(S.189); $W_i^{(k)}$ (S.403); the transport $T^i_{k\to s}$ (S.410), $E^{k\to s}_i$, $A^{0\to s}_{i,v_0}$ (S.411); $B_i^{(k)}$ (S.404); $\Theta$, $\bar\Theta$ (S.440); $C_k(v,Y)$ (S.381), (S.441); $\delta_{s,v}(Y)$ (S.358); $\kappa_k$, $\kappa_0^{\rm seed}$ (S.421)-(S.422); $A_s(v,Y)$ (S.456); $C_{\rm rob}$, $c_{\rm rob}$ (S.464).
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Note 3 B, Eqs. (S.188)-(S.189), p. 22 (PDF 37); Note 7, Eqs. (S.358)-(S.464), pp. 40-51 (PDF 55-66)

import Mathlib
import Definitions.hex_f1.hex_88.Def_CollectivityEntanglement_Hierarchy

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace CollectivityEntanglement

/-!
# Transport maps, compressed fluctuations and the effective reflection cost

D. Kim and T. Kuwahara, arXiv:2609.36113v2, Supplementary Note 3 B, Eqs. (S.188)-(S.189),
p. 22 (PDF 37); Note 7, Eqs. (S.358), (S.381), (S.403)-(S.411), (S.421)-(S.422), (S.440)-(S.441),
(S.456), (S.464), pp. 40-51 (PDF 55-66).

**Formalization Note.** All maps act on operators on the full stage-`k` space (identities outside
the local support are implicit, as in the paper). The transport `T^{i}_{k→s}` of Eq. (S.410) is
`C_{s−1→s} ∘ W^{(s−1)}_{i_{s−1}} ∘ C_{s−2→s−1} ∘ ⋯ ∘ W^{(k+1)}_{i_{k+1}} ∘ C_{k→k+1}`, with `i_t` the
stage-`t` ancestor of `i`; the ancestor is selected as the stage-`t` site whose descendant set
contains `i` (a unique site in a valid hierarchy). The fixed microscopic Hermitian basis of
Note 3 B is indexed by `(a, b) ∈ Fin d × Fin d` (the paper's `v₀ ∈ {1, …, d²}`): `E_{aa}` for
`a = b`, `E_{ab} + E_{ba}` for `a < b`, and `i(E_{ba} − E_{ab})` for `a > b` (the paper's
`i(E_{pq} − E_{qp})`, `p < q`, with `(p, q) = (b, a)`); the coefficient operators are those of
Eq. (S.188). The bounding weights `J^{(k)}_{ij}` of Eq. (S.257) are data (`Jb k i j`).
-/

open Classical

/-- The microscopic Hermitian operator basis of Note 3 B, each of norm one. -/
def microBasis (d : ℕ) (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  if a = b then Matrix.single a a 1
  else if a < b then Matrix.single a b 1 + Matrix.single b a 1
  else Complex.I • (Matrix.single b a 1 - Matrix.single a b 1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ}

/-- The partial matrix element `⟨a|_i Φ |b⟩_i ⊗ 1_i` of an operator `Φ` at site `i`. -/
def partialME (i : ι) (a b : Fin (dims i)) (Φ : Op dims) : Op dims :=
  fun x y => if x i = y i then Φ (Function.update x i a) (Function.update y i b) else 0

/-- The coefficient operators of the expansion `Φ = Σ_{(a,b)} X_{(a,b)} ⊗ B_{(a,b)}` of Eq. (S.188):
`X^{(j)}_{aa}` for `a = b`, `(X_{ab} + X_{ba})/2` for `a < b`, `(X_{ba} − X_{ab})/(2i)` for `a > b`. -/
def basisCoeff (i : ι) (a b : Fin (dims i)) (Φ : Op dims) : Op dims :=
  if a = b then partialME i a a Φ
  else if a < b then (1 / 2 : ℂ) • (partialME i a b Φ + partialME i b a Φ)
  else (1 / (2 * Complex.I)) • (partialME i b a Φ - partialME i a b Φ)

namespace Hierarchy

variable {D ℓΛ d : ℕ} (H : Hierarchy D ℓΛ d)

/-- `W_i^{(k)}(X) := X − P_i^{(k)} X P_i^{(k)}` (Eq. (S.403)). -/
def Wmap (k : ℕ) (i : H.skel.Site k) (X : Op (H.dims k)) : Op (H.dims k) :=
  X - Pproj (H.ref k) i * X * Pproj (H.ref k) i

/-- The partial transport `W_{i_s} ∘ C_{s−1→s} ∘ ⋯ ∘ W_{i_{k+1}} ∘ C_{k→k+1}` of a stage-`k`
operator attached to the descendant `i` (identity at `s = k`, `0` for `s < k`). -/
def Gto (k : ℕ) (i : H.skel.Site k) (X : Op (H.dims k)) : (s : ℕ) → Op (H.dims s)
  | 0 => if h : k = 0 then (by subst h; exact X) else 0
  | s + 1 => if k ≤ s then
        ∑ w ∈ (Finset.univ.filter fun w => i ∈ H.skel.desc k (s + 1) w),
          H.Wmap (s + 1) w (H.Cstep s (Gto k i X s))
      else if h : k = s + 1 then (by subst h; exact X) else 0

/-- The transport `T^{i}_{k→s}` of Eq. (S.410) (`0` for `s ≤ k`). -/
def Tto (k : ℕ) (i : H.skel.Site k) (X : Op (H.dims k)) : (s : ℕ) → Op (H.dims s)
  | 0 => 0
  | s + 1 => if k ≤ s then H.Cstep s (H.Gto k i X s) else 0

/-- `E^{k→s}_i := T^i_{k→s}(Q_i^{(k)})` (Eq. (S.411)). -/
def Etrans (k s : ℕ) (i : H.skel.Site k) : Op (H.dims s) := H.Tto k i (Qproj (H.ref k) i) s

/-- The microscopic basis operator `X_{i,(a,b)}` on site `i` of stage `0`. -/
def Xmicro (i : H.skel.Site 0) (a b : Fin d) : Op (H.dims 0) := siteOp i (microBasis d a b)

/-- `A^{0→s}_{i,v₀} := T^i_{0→s}(W_i^{(0)}(X_{i,v₀}))` (Eq. (S.411)), `v₀ = (a, b)`. -/
def Aseed (s : ℕ) (i : H.skel.Site 0) (a b : Fin d) : Op (H.dims s) :=
  H.Tto 0 i (H.Wmap 0 i (H.Xmicro i a b)) s

/-- `B_i^{(k)} := ⟨0_i^{(k)}| H^{(k)}_{i,Y_k} |0_i^{(k)}⟩` (Eq. (S.404)), with `Y_k = Y^{(k←s)}`, for the
stage-`k` decomposition `hk`. -/
def Bk (k : ℕ) (hk : TwoLocal (H.dims k)) (i : H.skel.Site k) (Yk : Finset (H.skel.Site k)) :
    Op (H.dims k) :=
  Emap (H.ref k) i (hk.inter {i} Yk)

/-- The compressed complement fluctuation `inf_{b∈ℝ} ‖(X − b1)^{[k→s]}|ψ⟩‖` of a stage-`k`
operator `X` in a stage-`s` vector `ψ` (Eq. (S.440)). -/
def compFluct (k s : ℕ) (X : Op (H.dims k)) (ψ : Vec (H.dims s)) : ℝ :=
  ⨅ b : ℝ, vnorm (H.compress k s (X - (b : ℂ) • (1 : Op (H.dims k))) *ᵥ ψ)

/-- `Θ̄^{k→s}_v := (Σ_{i∈D_{k←s}(v)} (Θ^{k→s}_i)²)^{1/2}` with
`Θ^{k→s}_i := inf_b ‖(B_i^{(k)} − b1)^{[k→s]}|Ω^{(s)}⟩‖` (Eq. (S.440)), for the microscopic `h`. -/
def ThetaBar (h : TwoLocal (microDims D ℓΛ d)) (k s : ℕ) (v : H.skel.Site s)
    (Y : Finset (H.skel.Site s)) (Ωs : Vec (H.dims s)) : ℝ :=
  Real.sqrt (∑ i ∈ H.skel.desc k s v,
    H.compFluct k s (H.Bk k (H.stageH h k) i (H.skel.descSet k s Y)) Ωs ^ 2)

/-- `Θ̄^{0→s}_{v;v₀}` (Eq. (S.440)) from the coefficients `B^{(0)}_{i,v₀}` of the basis expansion of
`H^{(0)}_{i,Y₀}` (Eqs. (S.384), (S.417)). -/
def ThetaBarSeed (h : TwoLocal (microDims D ℓΛ d)) (s : ℕ) (v : H.skel.Site s)
    (Y : Finset (H.skel.Site s)) (Ωs : Vec (H.dims s)) (a b : Fin d) : ℝ :=
  Real.sqrt (∑ i ∈ H.skel.desc 0 s v,
    H.compFluct 0 s (basisCoeff (dims := H.dims 0) i a b
      ((H.stageH h 0).inter {i} (H.skel.descSet 0 s Y))) Ωs ^ 2)

/-- `C_k(v, Y) := (Σ_{i∈D_{k←s}(v)} Σ_{j∈Y_k} [J^{(k)}_{ij}]²)^{1/2}` (Eqs. (S.381), (S.441)). -/
def Ccoup (Jb : (k : ℕ) → H.skel.Site k → H.skel.Site k → ℝ) (k s : ℕ) (v : H.skel.Site s)
    (Y : Finset (H.skel.Site s)) : ℝ :=
  Real.sqrt (∑ i ∈ H.skel.desc k s v, ∑ j ∈ H.skel.descSet k s Y, Jb k i j ^ 2)

/-- The effective reflection cost `δ_{s,v}(Y) := |⟨Ω^{(s)}|u_v H^{(s)}_{v,Y} u_v|Ω^{(s)}⟩ −
⟨Ω^{(s)}|H^{(s)}_{v,Y}|Ω^{(s)}⟩|` (Eq. (S.358)) of the stage-`s` decomposition `hs`. -/
def deltaRefl (s : ℕ) (hs : TwoLocal (H.dims s)) (Ωs : Vec (H.dims s)) (v : H.skel.Site s)
    (Y : Finset (H.skel.Site s)) : ℝ :=
  ‖expect (H.reflection s v * hs.inter {v} Y * H.reflection s v) Ωs - expect (hs.inter {v} Y) Ωs‖

/-- `κ_k := 2^{s−k−1} (Π_{t=k+1}^{s} z_t)^{1/2}` (Eq. (S.421)). -/
def kappa (k s : ℕ) : ℝ :=
  (2 : ℝ) ^ (s - k - 1) * Real.sqrt (∏ t ∈ Finset.Icc (k + 1) s, (H.skel.z t : ℝ))

/-- `κ₀^{seed} := 2^s Z_s^{1/2}` (Eq. (S.422)). -/
def kappaSeed (s : ℕ) : ℝ := (2 : ℝ) ^ s * Real.sqrt (H.skel.Zs s)

/-- `A_s(v,Y) := 8 (ḡ^{(s)}/∆^{(s)})^{1/2} [d² κ₀^{seed} η_s C₀(v,Y) + Σ_{k<s} κ_k η_{k+1:s} C_k(v,Y)]`
(Eq. (S.456)). -/
def Arefl (Jb : (k : ℕ) → H.skel.Site k → H.skel.Site k → ℝ) (gs Δs : ℝ) (s : ℕ)
    (v : H.skel.Site s) (Y : Finset (H.skel.Site s)) : ℝ :=
  8 * Real.sqrt (gs / Δs) *
    ((d : ℝ) ^ 2 * H.kappaSeed s * H.skel.eta 0 s * H.Ccoup Jb 0 s v Y +
      ∑ k ∈ Finset.range s, H.kappa k s * H.skel.eta k s * H.Ccoup Jb k s v Y)

end Hierarchy

/-- `C_rob := 8(C + C_D)(d² + 1)` (Eq. (S.464)) for a value `C` of `C_{D,α}`. -/
def CrobOf (D d : ℕ) (C : ℝ) : ℝ := 8 * (C + CD D) * ((d : ℝ) ^ 2 + 1)

/-- `c_rob := 2 max{4 + 2√2, c_int}` (Eq. (S.464)) for a value `c` of `c_int`. -/
def crobOf (c : ℝ) : ℝ := 2 * max (4 + 2 * Real.sqrt 2) c

/-- `C_rob` with the explicit `C_{D,α}` of Eq. (S.267). -/
def Crob (D d : ℕ) (α : ℝ) : ℝ := CrobOf D d (CDalpha D α)

/-- `c_rob` with the explicit `c_int` of Eq. (S.288). -/
def crob (D : ℕ) (α : ℝ) : ℝ := crobOf (cint D α)

end CollectivityEntanglement


