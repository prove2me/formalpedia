-- Prove2me | solution 1 for GlobalTheory.TraceOrth.char_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:12:57.860489+00:00
-- url     : https://prove2.me/submissions/8735e019-6998-4073-a2c3-21390b4654c6

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_43.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_TorsionRationalOverFiniteExtensionLevelStructure
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_14.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTraceOrthogonality
import Theorems.hex_ef.hex_4c.Thm_GlobalTheory_TraceOrth_const_ext
import Theorems.hex_c9.hex_9b.Thm_GlobalTheory_TraceOrth_cu_transl
import Theorems.hex_13.hex_4a.Thm_GlobalTheory_TraceOrth_exists_comm
import Theorems.hex_ec.hex_5a.Thm_GlobalTheory_TraceOrth_transl_transl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.TraceOrth
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : RigLB A} {Y : Scheme.{0}} {x x' : Y ⟶ S}
variable {Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left} {p : ℕ}
  (β : LB.Gen (isoLB A L Ψ ((p : ℤ) ^ 2))) (β₀ : LB.Gen (isoLB A L (mulT A (Over.mk x) p).left ((p : ℤ) ^ 2)))
variable {β β₀}
theorem solution [IsDomain Γ(Y, ⊤)] [IsCommMonObj A] (hA : IsAbelianScheme A) (hβ : β.IsGen) (hβ₀ : β₀.IsGen) {D : Type} [Group D] [Fintype D]
    (e : D →* (Over.mk x ⟶ A)) (he : ∀ d, e d ^ p = 1) {c : Over.mk x ⟶ A} (hc : c ∈ transKer A Ψ)
    (hnt : ∃ d, ¬ WeilIs A L.L ((p : ℤ) ^ 2) (e d) c 1) {Z : Scheme.{0}} (r : Z ⟶ (Over.mk x ⊗ A).left) (z : Z) {J}
    (hJ : Good L.L z J) :
    ∑ d, (gam β β₀ (r ≫ (translT A (e d * c)).left) z J * (gam β β₀ (r ≫ (translT A (e d)).left) z J)⁻¹).val = 0 := by
  choose χ hw hχ using fun d => exists_comm hA hβ hβ₀ (he d) hc
  have hm : ∀ d d', χ (d * d') = χ d * χ d' := fun d d' => const_ext L x fun Z r z J hJ => by
    have h₁ := hχ (d * d') Z r z J hJ
    have h₂ := hχ d Z (r ≫ (translT A (e d')).left) z J hJ
    have h₃ := hχ d' Z r z J hJ
    rw [cu_transl, Category.assoc, Category.assoc, Category.assoc, transl_transl, transl_transl, transl_transl,
      mul_right_comm, mul_comm c, ← map_mul] at h₂
    rw [map_mul]
    apply Additive.ofMul.injective
    have a₁ := congrArg Additive.ofMul h₁
    have a₂ := congrArg Additive.ofMul h₂
    have a₃ := congrArg Additive.ofMul h₃
    simp only [ofMul_mul] at a₁ a₂ a₃ ⊢
    linear_combination (norm := abel) a₂ + a₃ - a₁
  let X : D →* Γ(Y, ⊤) := (Units.coeHom _).comp (MonoidHom.mk' χ hm)
  have hX : X ≠ 1 := fun h => by
    obtain ⟨d, hd⟩ := hnt
    have : χ d = 1 := Units.ext (DFunLike.congr_fun h d)
    exact hd (this ▸ hw d)
  have h0 := congrArg (cf r z) (sum_hom_units_eq_zero X hX)
  rw [map_sum, map_zero] at h0
  rw [← zero_mul (gam β β₀ (r ≫ (translT A c).left) z J * (gam β β₀ r z J)⁻¹).val, ← h0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Eq.trans (congrArg Units.val ?_) (Units.val_mul (cu r z (χ d)) _)
  apply Additive.ofMul.injective
  have a := congrArg Additive.ofMul (hχ d Z r z J hJ)
  simp only [ofMul_mul, ofMul_inv] at a ⊢
  linear_combination (norm := abel) a
