-- Prove2me | solution 2 for GlobalTheory.SqCls.finite_cls_of_normed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:28:09.169684+00:00
-- url     : https://prove2.me/submissions/8c513437-7e19-42f4-acc7-49773a5177b8

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_91.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryTorusNormClassesAtAllPlaces
import Theorems.hex_7d.hex_43.Thm_GlobalTheory_SqCls_finite_units_quot_sq_field
import Theorems.hex_39.hex_fe.Thm_GlobalTheory_SqCls_finite_units_quot_sq_of_reduced
import Theorems.hex_c2.hex_aa.Thm_GlobalTheory_SqCls_finite_cls_of_fixSub
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.SqCls
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
namespace GlobalTheory.SqCls
theorem _root_.solution [NumberField F] [NumberField E] (P : PPol σ r) (k : Type) [NontriviallyNormedField k]
    [CompleteSpace k] [ProperSpace k] [Algebra F k] (hred : IsReduced (k ⊗[F] Fld P)) : Finite (Cls P k) := by
  have h2 : (2 : k) ≠ 0 := by
    have := (algebraMap F k).injective.ne (two_ne_zero (α := F))
    rwa [map_ofNat, map_zero] at this
  haveI : Module.Finite F (Fld P) := Module.Finite.of_restrictScalars_finite ℚ F (Fld P)
  haveI : IsReduced (fixSub P k) := isReduced_of_injective (fixSub P k).val Subtype.val_injective
  exact finite_cls_of_fixSub P k
    (finite_units_quot_sq_of_reduced (k := k) (by intro K _ _ _; exact finite_units_quot_sq_field h2 K) (fixSub P k))
end GlobalTheory.SqCls
