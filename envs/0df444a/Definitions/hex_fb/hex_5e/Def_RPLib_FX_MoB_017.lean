-- Prove2me | Definitions.hex_fb.hex_5e.Def_RPLib_FX_MoB_017
-- name    : RPLib_FX_MoB_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:27:25.194795+00:00
-- url     : https://prove2.me/theorems/fb5e10cc-d554-509e-931b-7384fb2c3927
-- title:
--   Katz's fourth-moment reduction, library file 017
-- statement:
--   File 017 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C2_DiagL`: S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)
--   * `S4.Def_RP_MomentB_Pts`: S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections
--   * `S4.Def_RP_MomentB_Sec`: S4-MomentB, item 6b geometry: the planes `Z₁, Z₂` as sections of `A⁴ ⟶ A²`
--   * `S4.Def_RP_MomentB_Tau`: S4-MomentB, item 6b (B6, characteristic 2): the plane `Z₀ = {(a,a,c,c)}`
--   * `S4.Def_RP_MomentB_Sh4b`: S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)` (part 2)
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_7d.hex_11.Def_RPLib_FX_MoB_003
import Definitions.hex_47.hex_7d.Def_RPLib_FX_MoB_004
import Definitions.hex_0b.hex_6d.Def_RPLib_FX_MoB_005
import Definitions.hex_cb.hex_d1.Def_RPLib_FX_MoB_007
import Definitions.hex_f3.hex_eb.Def_RPLib_FX_MoB_011
import Definitions.hex_a1.hex_20.Def_RPLib_FX_MoB_012

/-!
# Katz's fourth-moment bound, library file 017

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C2_DiagL`: S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)
* `S4.Def_RP_MomentB_Pts`: S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections
* `S4.Def_RP_MomentB_Sec`: S4-MomentB, item 6b geometry: the planes `Z₁, Z₂` as sections of `A⁴ ⟶ A²`
* `S4.Def_RP_MomentB_Tau`: S4-MomentB, item 6b (B6, characteristic 2): the plane `Z₀ = {(a,a,c,c)}`
* `S4.Def_RP_MomentB_Sh4b`: S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)` (part 2)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C2_DiagL =====
section

/-! # S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)

The diagonal **`diagA K n : A¹ ⟶ A^n`** (the line `x₁ = ⋯ = xₙ` of `A^n`; for `n = 4` the line `L` of
S4-MomentB) and its closure **`diagZ K n : P¹ ⟶ (An.cpt K n).Z`** in `(P¹)^n`, with the square
**`diagA_j`** (`diagA ≫ j = chartA1 ≫ diagZ`) and **`isClosedImmersion_diagZ`** (a section of the first
projection). Hence **`An.hc_add_three_eq_zero_diag`**: `H^(q+3)_c(S, F) = 0` on `A^(n+1)` for every `S` inside the
diagonal line and every `F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

universe u

section Prod

end Prod

variable (K : Type u) [Field K]

/-- `diagA ≫ j = j₁ ≫ diagZ`: the closure of the diagonal line is the diagonal `P¹`. -/
theorem diagA_j : (n : ℕ) → (diagA K n).1 ≫ (An.cpt K n).j = (A1.cpt K).j ≫ (diagZ K n).1
  | 0 => by
      show A1.toSpecK K ≫ 𝟙 (Spec (CommRingCat.of K)) = (A1.cpt K).j ≫ (A1.cpt K).i ≫ (A1.cpt K).fbar
      rw [Category.comp_id]
      exact (A1.cpt K).comm.symm
  | n + 1 => prod_square (A1.cpt K) (An.cpt K n) (A1.cpt K).j (𝟙 _) (diagA K n).1 _ (𝟙 _) (diagZ K n).1 _
      (by rw [Category.id_comp, Category.comp_id]) (diagA_j n)

/-- The closure of the diagonal line is closed in `(P¹)^(n+1)`. -/
instance isClosedImmersion_diagZ (n : ℕ) : IsClosedImmersion (diagZ K (n + 1)).1 :=
  isClosedImmersion_lift_id ((A1.cpt K).i ≫ (A1.cpt K).fbar) ((An.cpt K n).i ≫ (An.cpt K n).fbar)
    (diagZ K n).1 _

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]
  (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ in
/-- **Dimension bound on the diagonal line of `A^(n+1)`** (e.g. `L ⊂ A^4` of S4-MomentB):
`H^(q+3)_c(S, F) = 0` for every `S` contained in the diagonal line and every sheaf `F` on `A^(n+1)`, for the
standard compactification `A^(n+1) ⊆ (P¹)^(n+1)`. -/
theorem An.hc_add_three_eq_zero_diag (n : ℕ) (S : Set (An k (n + 1))) (hS : S ⊆ diagLine k (n + 1))
    (F : EtSh Λ (An k (n + 1))) (q : ℕ) (e : (An.cpt k (n + 1)).Hc Λ S F (q + 3)) : e = 0 :=
  hc_curve_of k l hl m hΛ (An.cpt k (n + 1)) (diagZ k (n + 1)).1 (isClosedImmersion_diagZ k n)
    (A1.cpt k).i (A1.cpt k).isClosedImmersion_i S
    (fun x hx => by
      obtain ⟨a, rfl⟩ := hS hx
      refine ⟨(A1.cpt k).j a, ?_⟩
      have h := congrArg (fun g : A1 k ⟶ (An.cpt k (n + 1)).Z => g a) (diagA_j k (n + 1))
      simp only [Scheme.Hom.comp_apply] at h
      exact h.symm) F q e

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_MomentB_Pts =====
section

/-!
# S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections

* `cm j : A⁴ ⟶ A¹` (the coordinate maps, `crd_eq`), `an4_hom_ext`, `a1_hom_ext`: morphisms into
  `A⁴` / `A¹` over `K` are determined by their coordinates.
* `appTop_eq_of_ev`: functions with the same value at `x` agree on `Spec κ(x)`;
  `cm_eq_of_tv`: equal coordinate values give equal coordinate maps on `Spec κ(x)`.
* `mem_range_of_lift`: `x ∈ range g` once `Spec κ(x) ⟶ X` factors through `g`.
* `mem_diagLine`: a point with four equal coordinates is on the diagonal line;
  `inter12_sub`, `inter0_sub`: `Z₁ ∩ Z₂` and `Z₀ ∩ (Z₁ ∪ Z₂)` lie on it, so
  `hc3_inter12`, `hc3_inter0`: their `H^3_c` vanish (S4-EtPBC-C2's curve bound).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.MomentA
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtSheaves

variable (K : Type) [Field K] [IsAlgClosed K]

/-- Equal coordinate values at `x` give equal coordinate maps on `Spec κ(x)`. -/
theorem cm_eq_of_tv (x : An K 4) {i j : Fin 4} (h : tv K x i = tv K x j) :
    (An K 4).fromSpecResidueField x ≫ cm K i = (An K 4).fromSpecResidueField x ≫ cm K j := by
  apply a1_hom_ext
  · rw [Category.assoc, Category.assoc, cm_toSpecK, cm_toSpecK]
  · change ((An K 4).fromSpecResidueField x).appTop.hom ((cm K i).appTop.hom (γA K[X] X)) =
      ((An K 4).fromSpecResidueField x).appTop.hom ((cm K j).appTop.hom (γA K[X] X))
    rw [← crd_eq, ← crd_eq]
    exact appTop_eq_of_ev x _ _ h

/-- A point with four equal coordinates lies on the diagonal line. -/
theorem mem_diagLine (x : An K 4) (hall : ∀ j, tv K x j = tv K x 0) : x ∈ diagLine K 4 := by
  refine mem_range_of_lift (diagA K 4).1 x ((An K 4).fromSpecResidueField x ≫ cm K 0) ?_
  apply an4_hom_ext
  · rw [Category.assoc, (diagA K 4).2, Category.assoc, cm_toSpecK]
  · intro j
    rw [Category.assoc, Category.assoc, diagA_cm, Category.comp_id]
    exact (cm_eq_of_tv K x (hall j)).symm

theorem inter12_sub : Zp K 0 3 1 2 ∩ Zp K 0 2 1 3 ⊆ diagLine K 4 := by
  rintro x ⟨h1, h2⟩
  rw [mem_Zp] at h1 h2
  refine mem_diagLine K x fun j => ?_
  fin_cases j
  · rfl
  · exact h2.2.trans h1.1.symm
  · exact h2.1.symm
  · exact h1.1.symm

theorem inter0_sub : Zp K 0 1 2 3 ∩ (Zp K 0 3 1 2 ∪ Zp K 0 2 1 3) ⊆ diagLine K 4 := by
  rintro x ⟨h0, h12⟩
  rw [mem_Zp] at h0
  refine mem_diagLine K x fun j => ?_
  rcases h12 with h | h <;> rw [mem_Zp] at h <;> fin_cases j
  · rfl
  · exact h0.1.symm
  · exact h.2.symm.trans h0.1.symm
  · exact h.1.symm
  · rfl
  · exact h0.1.symm
  · exact h.1.symm
  · exact h.2.symm.trans h0.1.symm

variable {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ in
theorem hc3_inter12 (W : EtSh Λ (An K 4)) :
    Subsingleton ((An.cpt K 4).Hc Λ (Zp K 0 3 1 2 ∩ Zp K 0 2 1 3) W 3) :=
  ⟨fun a b => by
    rw [An.hc_add_three_eq_zero_diag K l hl m hΛ 3 _ (inter12_sub K) W 0 a,
      An.hc_add_three_eq_zero_diag K l hl m hΛ 3 _ (inter12_sub K) W 0 b]⟩

include hl hΛ in
theorem hc3_inter0 (W : EtSh Λ (An K 4)) :
    Subsingleton ((An.cpt K 4).Hc Λ (Zp K 0 1 2 3 ∩ (Zp K 0 3 1 2 ∪ Zp K 0 2 1 3)) W 3) :=
  ⟨fun a b => by
    rw [An.hc_add_three_eq_zero_diag K l hl m hΛ 3 _ (inter0_sub K) W 0 a,
      An.hc_add_three_eq_zero_diag K l hl m hΛ 3 _ (inter0_sub K) W 0 b]⟩

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Sec =====
section

/-!
# S4-MomentB, item 6b geometry: the planes `Z₁, Z₂` as sections of `A⁴ ⟶ A²`

`Z₁ : T₀ = T₃, T₁ = T₂` and `Z₂ : T₀ = T₂, T₁ = T₃` are the images of the sections
`sig1 (a, b) = (a, b, b, a)` and `sig2 (a, b) = (a, b, a, b)` of the projection `A⁴ ⟶ A²` onto
`(T₀, T₁)`; each is a composite of two one-coordinate sections `addC` of `An.proj`.

* `addC`, `addC_proj`, `addC_fst`; `c2` (coordinates of `A²`), `sig1`, `sig2`;
* `sig1_cm`, `sig2_cm` (coordinates), `tv_eq_of_comp`;
* `range_sig1 : range sig1 = Zp 0 3 1 2`, `range_sig2 : range sig2 = Zp 0 2 1 3`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.MomentA

variable (K : Type) [Field K] [IsAlgClosed K]

/-- A point of `Zp` with coordinates determined by `(T₀, T₁)` lies in the image of a section. -/
theorem mem_range_sec (σ : An K 2 ⟶ An K 4) (hσ : σ ≫ p42 K = 𝟙 _) (x : An K 4)
    (hc : ∀ j, (An K 4).fromSpecResidueField x ≫ p42 K ≫ σ ≫ cm K j =
      (An K 4).fromSpecResidueField x ≫ cm K j) : x ∈ Set.range σ := by
  refine mem_range_of_lift σ x ((An K 4).fromSpecResidueField x ≫ p42 K) ?_
  apply an4_hom_ext
  · have e : σ ≫ An.toSpecK K 4 = An.toSpecK K 2 := by
      rw [← toSpecK_p42, ← Category.assoc, hσ, Category.id_comp]
    rw [Category.assoc, Category.assoc, e, toSpecK_p42]
  · intro j
    simpa only [Category.assoc] using hc j

theorem range_sig1 : Set.range (sig1 K) = Zp K 0 3 1 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := sig1_cm K
  obtain ⟨q0, q1⟩ := p42_c2 K
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    rw [mem_Zp]
    exact ⟨tv_eq_of_comp K _ y (h0.trans h3.symm), tv_eq_of_comp K _ y (h1.trans h2.symm)⟩
  · intro x hx
    rw [mem_Zp] at hx
    refine mem_range_sec K (sig1 K) (sig1_p42 K) x fun j => ?_
    fin_cases j
    · show _ ≫ p42 K ≫ sig1 K ≫ cm K 0 = _
      rw [h0, q0]; rfl
    · show _ ≫ p42 K ≫ sig1 K ≫ cm K 1 = _
      rw [h1, q1]; rfl
    · show _ ≫ p42 K ≫ sig1 K ≫ cm K 2 = _
      rw [h2, q1]; exact cm_eq_of_tv K x hx.2
    · show _ ≫ p42 K ≫ sig1 K ≫ cm K 3 = _
      rw [h3, q0]; exact cm_eq_of_tv K x hx.1

theorem range_sig2 : Set.range (sig2 K) = Zp K 0 2 1 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := sig2_cm K
  obtain ⟨q0, q1⟩ := p42_c2 K
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    rw [mem_Zp]
    exact ⟨tv_eq_of_comp K _ y (h0.trans h2.symm), tv_eq_of_comp K _ y (h1.trans h3.symm)⟩
  · intro x hx
    rw [mem_Zp] at hx
    refine mem_range_sec K (sig2 K) (sig2_p42 K) x fun j => ?_
    fin_cases j
    · show _ ≫ p42 K ≫ sig2 K ≫ cm K 0 = _
      rw [h0, q0]; rfl
    · show _ ≫ p42 K ≫ sig2 K ≫ cm K 1 = _
      rw [h1, q1]; rfl
    · show _ ≫ p42 K ≫ sig2 K ≫ cm K 2 = _
      rw [h2, q0]; exact cm_eq_of_tv K x hx.1
    · show _ ≫ p42 K ≫ sig2 K ≫ cm K 3 = _
      rw [h3, q1]; exact cm_eq_of_tv K x hx.2

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Tau =====
section

/-!
# S4-MomentB, item 6b (B6, characteristic 2): the plane `Z₀ = {(a,a,c,c)}`

`Z₀ = {T₀ = T₁, T₂ = T₃}` is not the image of a section of `p42`; the swap `τ` of the coordinates
`T₁, T₂` of `A⁴` (a `CptIso` of `An.cpt K 4`) carries it to `Z₂ = {T₀ = T₂, T₁ = T₃}`.

* `tau K : CptIso (An.cpt K 4) (An.cpt K 4)`, `tau_cm0` … `tau_cm3`, `tauInv_cm0` … `tauInv_cm3`;
* `mem_Zp_tau`: `τ y ∈ Z₂ ↔ y ∈ Z₀`;
* **`sig0 K := sig2 K ≫ τ⁻¹`** (`(a, a, b, b)`), `sig0_cm`, **`range_sig0 : Set.range (sig0 K) = Zp K 0 1 2 3`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.MomentA RamanujanPetersson.EtArithA
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi

variable (K : Type) [Field K] [IsAlgClosed K]

section Gen

end Gen

theorem tv_tau (y : An K 4) {i j i' j' : Fin 4} (hi : (tau K).eX.hom ≫ cm K i = cm K i')
    (hj : (tau K).eX.hom ≫ cm K j = cm K j') :
    tv K ((tau K).eX.hom y) i = tv K ((tau K).eX.hom y) j ↔ tv K y i' = tv K y j' := by
  rw [tv_iff_comp, hi, hj, ← crd_eq, ← crd_eq]

theorem mem_Zp_tau (y : An K 4) : (tau K).eX.hom y ∈ Zp K 0 2 1 3 ↔ y ∈ Zp K 0 1 2 3 := by
  rw [mem_Zp, mem_Zp, tv_tau K y (tau_cm0 K) (tau_cm2 K), tv_tau K y (tau_cm1 K) (tau_cm3 K)]

theorem range_sig0 : Set.range (sig0 K) = Zp K 0 1 2 3 := by
  ext x
  rw [← mem_Zp_tau, ← range_sig2]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    change (sig2 K) y = (sig2 K ≫ (tau K).eX.inv ≫ (tau K).eX.hom) y
    rw [Iso.inv_hom_id, Category.comp_id]
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have hx : ((tau K).eX.hom ≫ (tau K).eX.inv) x = x := by rw [Iso.hom_inv_id]; simp
    calc (sig0 K) y = (tau K).eX.inv ((sig2 K) y) := rfl
      _ = (tau K).eX.inv ((tau K).eX.hom x) := by rw [← hy]
      _ = x := hx

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Sh4b =====
section

/-!
# S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)` (part 2)

* `hcSig : H^k_c(A⁴, (σa ≫ σb)_* G) ≃+ H^k_c(A², G)`;
* **`hcPlane : H^k_c(range (σa ≫ σb), W) ≃+ H^k_c(A², (σa ≫ σb)^* W)`**.
-/

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.FourierB RamanujanPetersson.Lisse2D

variable (K : Type) [Field K] [IsAlgClosed K]

variable (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p]
  [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- Two steps: `H^k_c(A⁴, (σa ≫ σb)_* G) ≃+ H^k_c(A², G)`. -/
def hcSig (σa : An K 2 ⟶ An K 3) (hσa : σa ≫ An.proj K 2 = 𝟙 _) (σb : An K 3 ⟶ An K 4)
    (hσb : σb ≫ An.proj K 3 = 𝟙 _) (G : EtSh Λ (An K 2)) (k : ℕ) :
    (An.cpt K 4).Hc Λ Set.univ ((push (σa ≫ σb) Λ).obj G) k ≃+ (An.cpt K 2).Hc Λ Set.univ G k :=
  (hcIsoL Λ (An.cpt K 4) ((pushCompIso Λ σa σb).app G).symm k).toAddEquiv.trans
    ((hcSectStep K Λ p l hl m hΛ 3 σb hσb ((push σa Λ).obj G) k).trans
      (hcSectStep K Λ p l hl m hΛ 2 σa hσa G k))

end RamanujanPetersson.MomentB

end

end


