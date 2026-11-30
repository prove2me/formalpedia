-- Prove2me | solution 1 for GlobalTheory.TraceClasses.eta_norm_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:19:55.667526+00:00
-- url     : https://prove2.me/submissions/d7348451-fed2-462f-8259-f2ba65dd89ae

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Theorems.hex_d1.hex_11.Thm_GlobalTheory_TraceClasses_norm_pi
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceClasses
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
variable {F K}
namespace GlobalTheory.TraceClasses
theorem _root_.solution {E L A ι : Type} [Field E] [Field L] [Algebra F E] [Algebra K L] [Field A]
    [Algebra F A] [Fintype ι] {B : ι → Type} [∀ i, Field (B i)]
    [∀ i, Algebra K (B i)] (ψ : ∀ i, A ⊗[F] K →+* B i) (h1 : ∀ i x, ψ i (1 ⊗ₜ x) = algebraMap K _ x)
    (hb : Function.Bijective fun y i => ψ i y) (hc : BaseChangeAt F E K L A)
    (hm : ∀ a b : Aˣ, eta F E A (a * b) = eta F E A a * eta F E A b) (x : (A ⊗[F] K)ˣ) :
    eta F E A (Units.map (Algebra.norm A : A ⊗[F] K →* A) x) =
      ∏ i, eta K L (B i) (Units.map (ψ i : A ⊗[F] K →* B i) x) := by
  letI : ∀ i, Algebra A (B i) := fun i => ((ψ i).comp (algebraMap A _)).toAlgebra
  letI : ∀ i, Algebra F (B i) := fun i => ((algebraMap K (B i)).comp (algebraMap F K)).toAlgebra
  haveI : ∀ i, IsScalarTower F K (B i) := fun i => .of_algebraMap_eq fun _ => rfl
  haveI : ∀ i, IsScalarTower F A (B i) := fun i => .of_algebraMap_eq fun t => by
    change algebraMap K (B i) (algebraMap F K t) = ψ i (algebraMap A _ (algebraMap F A t))
    rw [← h1, ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  let f : A ⊗[F] K →ₐ[A] ∀ i, B i := { RingHom.pi ψ with commutes' := fun _ => rfl }
  let e : A ⊗[F] K ≃ₐ[A] ∀ i, B i := AlgEquiv.ofBijective f hb
  haveI : Module.Finite F K := Module.Finite.of_restrictScalars_finite ℚ _ _
  haveI : Module.Finite A (∀ i, B i) := Module.Finite.equiv e.toLinearEquiv
  haveI : ∀ i, Module.Finite A (B i) := fun i =>
    Module.Finite.of_surjective (LinearMap.proj (R := A) (φ := B) i) (Function.surjective_eval i)
  let η : Aˣ →* ℤˣ := MonoidHom.mk' (eta F E A) hm
  have h2 : Units.map (Algebra.norm A : A ⊗[F] K →* A) x =
      ∏ i, Units.map (Algebra.norm A : B i →* A) (Units.map (ψ i : A ⊗[F] K →* B i) x) := by
    ext
    rw [Units.coe_prod, Units.coe_map, ← Algebra.norm_eq_of_algEquiv e, norm_pi]
    rfl
  rw [h2]
  exact (map_prod η _ _).trans (Finset.prod_congr rfl fun i _ => (hc (B i) _).symm)
end GlobalTheory.TraceClasses
