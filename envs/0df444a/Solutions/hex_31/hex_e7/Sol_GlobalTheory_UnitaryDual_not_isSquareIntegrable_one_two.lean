-- Prove2me | solution 1 for GlobalTheory.UnitaryDual.not_isSquareIntegrable_one_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:36:28.780787+00:00
-- url     : https://prove2.me/submissions/1b4abb63-534e-4b5e-8864-feeb275fb786

import Mathlib
import Definitions.hex_82.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSquareIntegrable_ca479af861b9c59c
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_6e.hex_96.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsSquareIntegrableOfTrivial_41026cddd03fe9ef
import Theorems.hex_b6.hex_e5.Thm_GlobalTheory_UnitaryDual_not_isSquareIntegrable_of_trivial
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel MeasureTheory
open GlobalTheory GlobalTheory.UnitaryDual
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.UnitaryDual
theorem _root_.solution :
    ¬ IsSquareIntegrable (IrrGL.of (detRep (Fin 2) (1 : kˣ →* ℂˣ))
      ((isSmooth_ofChar_iff _).2 isSmoothChar_one.detChar) (isIrreducible_ofChar _)) := by
  let φ := IrrGL.equivOf (detRep (Fin 2) (1 : kˣ →* ℂˣ))
      ((isSmooth_ofChar_iff _).2 isSmoothChar_one.detChar) (isIrreducible_ofChar _)
  refine not_isSquareIntegrable_of_trivial _ φ.symm.toLinearEquiv fun g w =>
    (φ.symm.toIntertwiningMap.isIntertwining _ _ g w).trans ?_
  exact (ofChar_apply (detChar (Fin 2) (1 : kˣ →* ℂˣ)) g _).trans (one_mul _)
end GlobalTheory.UnitaryDual
