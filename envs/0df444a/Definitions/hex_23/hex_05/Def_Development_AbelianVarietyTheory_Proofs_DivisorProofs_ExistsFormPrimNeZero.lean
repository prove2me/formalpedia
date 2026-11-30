-- Prove2me | Definitions.hex_23.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormPrimNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormPrimNeZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T00:35:42.830865+00:00
-- url     : https://prove2.me/theorems/23054baf-ddb4-5b24-9fbd-2194bdf5ceef
-- title:
--   Exists Form Prim Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Form Prim Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormPrimNeZero.lean

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Theorems.hex_74.hex_c0.Thm_GlobalTheory_Cris_ExpBij_dpExp_bijOn
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_de.hex_3c.Thm_GlobalTheory_Cris_dpExp_add_and_natural
import Theorems.hex_e6.hex_70.Thm_GlobalTheory_Cris_dpExp_zero
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.Diag MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DeRham.MultGrp
section Log
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}
theorem exp_add (T : Thick κ s) {a b : T.B} (ha : a ∈ T.J) (hb : b ∈ T.J) :
    dpExp T.δ (a + b) = dpExp T.δ a * dpExp T.δ b :=
  (GlobalTheory.Cris.dpExp_add_and_natural T.B T.B T.J T.J T.δ T.δ T.nil).1 a ha b hb
theorem map_exp {T T' : Thick κ s} (φ : T ⟶ T') {a : T.B} (ha : a ∈ T.J) :
    φ.φ (dpExp T.δ a) = dpExp T'.δ (φ.φ a) :=
  (GlobalTheory.Cris.dpExp_add_and_natural T.B T'.B T.J T'.J T.δ T'.δ T.nil).2 _ φ.dp a ha
theorem exists_exp (T : Thick κ s) {u : T.B} (hu : T.π u = 1) : ∃ a ∈ T.J, dpExp T.δ a = u :=
  (GlobalTheory.Cris.ExpBij.dpExp_bijOn T.B T.J T.δ T.nil).surjOn ((T.ker _).1 (by rw [map_sub, hu, map_one, sub_self]))
theorem isUnit_of_π (T : Thick κ s) {u : T.B} (hu : IsUnit (T.π u)) : IsUnit u := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨v, rfl⟩ := T.surj v
  obtain ⟨a, ha, e⟩ := exists_exp T ((map_mul _ _ _).trans hv)
  refine IsUnit.of_mul_eq_one (v * dpExp T.δ (-a)) ?_
  rw [← _root_.mul_assoc, ← e, ← exp_add T ha (neg_mem ha), add_neg_cancel, dpExp_zero]
theorem exists_log (T : Thick κ s) {u v : T.B} (hu : IsUnit (T.π u)) (h : T.π u = T.π v) :
    ∃ a, a ∈ T.J ∧ dpExp T.δ a * u = v := by
  obtain ⟨w, hw⟩ := (isUnit_of_π T hu).exists_right_inv
  obtain ⟨a, ha, e⟩ := exists_exp T (u := v * w) (by rw [map_mul, ← h, ← map_mul, hw, map_one])
  exact ⟨a, ha, by rw [e]; linear_combination v * hw⟩
theorem log_unique (T : Thick κ s) {u a b : T.B} (hu : IsUnit (T.π u)) (ha : a ∈ T.J) (hb : b ∈ T.J)
    (h : dpExp T.δ a * u = dpExp T.δ b * u) : a = b :=
  (GlobalTheory.Cris.ExpBij.dpExp_bijOn T.B T.J T.δ T.nil).injOn ha hb ((isUnit_of_π T hu).mul_right_cancel h)
end Log
section Coord
variable {S : Scheme.{0}} {A A' : Type} [CommRing A] [CommRing A']
def coordVal (x : Sp A ⟶ (Gm S).left) : A :=
  charVal (Over.homMk x rfl : Over.mk (x ≫ (Gm S).hom) ⟶ Gm S) (ULift.up 1)
theorem isUnit_coordVal (x : Sp A ⟶ (Gm S).left) : IsUnit (coordVal x) :=
  IsUnit.of_mul_eq_one _ (by
    rw [coordVal, ← charVal_add, add_neg_cancel, charVal_zero])
theorem coordVal_map (φ : A →+* A') (x : Sp A ⟶ (Gm S).left) :
    coordVal (spMap φ ≫ x) = φ (coordVal x) :=
  (left_eq_iff φ (Category.assoc _ _ _) _ _).1 rfl _
end Coord
variable {R : Type} [CommRing R]
abbrev gmStr (R : Type) [CommRing R] : (Gm (Sp R)).left ⟶ Sp R := (Gm (Sp R)).hom ≫ 𝟙 _
def unitLift (T : Thick (dp0 R) (gmStr R)) : T.B := (T.surj (coordVal T.x)).choose
theorem π_unitLift (T : Thick (dp0 R) (gmStr R)) : T.π (unitLift T) = coordVal T.x :=
  (T.surj _).choose_spec
theorem π_map_unitLift {T T' : Thick (dp0 R) (gmStr R)} (φ : T ⟶ T') :
    T'.π (φ.φ (unitLift T)) = coordVal T'.x := by
  rw [← φ.comm, π_unitLift, ← φ.pt, coordVal_map]
theorem exists_dlog {T T' : Thick (dp0 R) (gmStr R)} (φ : T ⟶ T') :
    ∃ a, a ∈ T'.J ∧ dpExp T'.δ a * φ.φ (unitLift T) = unitLift T' :=
  exists_log T' (π_map_unitLift φ ▸ isUnit_coordVal _) ((π_map_unitLift φ).trans (π_unitLift T').symm)
def dlogVal {T T' : Thick (dp0 R) (gmStr R)} (φ : T ⟶ T') : T'.B := (exists_dlog φ).choose
theorem dlogVal_mem {T T' : Thick (dp0 R) (gmStr R)} (φ : T ⟶ T') : dlogVal φ ∈ T'.J :=
  (exists_dlog φ).choose_spec.1
theorem exp_dlogVal {T T' : Thick (dp0 R) (gmStr R)} (φ : T ⟶ T') :
    dpExp T'.δ (dlogVal φ) * φ.φ (unitLift T) = unitLift T' :=
  (exists_dlog φ).choose_spec.2
def dlog (R : Type) [CommRing R] : Form (gmStr R) :=
  ⟨⟨fun _ _ φ ↦ dlogVal φ, fun T T' T'' φ ψ ↦ by
    change (dlogVal (φ ≫ ψ) : T''.B) = ψ.φ (dlogVal φ) + dlogVal ψ
    have h1 := ψ.mem (dlogVal_mem φ)
    refine log_unique T'' (π_map_unitLift (φ ≫ ψ) ▸ isUnit_coordVal _) (dlogVal_mem _)
      (add_mem h1 (dlogVal_mem ψ)) ?_
    rw [exp_dlogVal, exp_add _ h1 (dlogVal_mem ψ), ← map_exp ψ (dlogVal_mem φ), ← exp_dlogVal ψ,
      ← exp_dlogVal φ, map_mul, Thick.comp_φ]
    ring⟩, fun T T' φ _ h ↦ by
    have := dlogVal_mem φ
    rwa [h, Ideal.mem_bot] at this⟩
open AddMonoidAlgebra TrivSqZeroExt in

def eulerSec (R : Type) [CommRing R] : AddMonoidAlgebra R (ULift.{0} ℤ) →ₐ[R]
    TrivSqZeroExt (AddMonoidAlgebra R (ULift.{0} ℤ)) (AddMonoidAlgebra R (ULift.{0} ℤ)) :=
  AddMonoidAlgebra.lift R _ _
    { toFun := fun x ↦ inl (single x.toAdd 1) + inr (single x.toAdd (x.toAdd.down : R))
      map_one' := by ext1 <;> simp [AddMonoidAlgebra.one_def]
      map_mul' := fun x y ↦ by
        ext1 <;> simp [single_mul_single, add_comm, single_add] }
end GlobalTheory.DeRham.MultGrp


