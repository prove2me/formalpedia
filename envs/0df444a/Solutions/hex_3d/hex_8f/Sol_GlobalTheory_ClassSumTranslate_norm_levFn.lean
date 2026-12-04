-- Prove2me | solution 1 for GlobalTheory.ClassSumTranslate.norm_levFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:03:36.407084+00:00
-- url     : https://prove2.me/submissions/a9f0493f-4d24-44fb-8984-5ee3ae16e6cd

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_6a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateUnitaryLifts
import Theorems.hex_fa.hex_3a.Thm_GlobalTheory_ClassSumTranslate_norm_char
import Theorems.hex_de.hex_d6.Thm_Formalism_IndefR_Lev_subgroupCharExtension_one_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
open GlobalTheory.ClassSumTranslate
variable {D : D7}
namespace GlobalTheory.ClassSumTranslate
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank)
    (x : GL (Fin V.rank) (Lev.EAf D)) : ‖((levFn β (flagL L) x : ℂˣ) : ℂ)‖ = 1 := by
  have h2 : ext1 (flagL L).P.H (flagL L).P.chi (rTup β (flagL L) x) = 1 := subgroupCharExtension_one_apply _ _
  have hf : ∀ PP : Pl D.host.E, Finite (kP PP) := fun PP => by
    first | infer_instance | exact Ideal.finiteQuotientOfFreeOfNeBot _ PP.ne_bot
  unfold levFn
  rw [h2, one_mul, Units.val_mul, norm_mul, Units.coe_prod, Units.coe_prod, norm_prod, norm_prod,
    Finset.prod_eq_one, Finset.prod_eq_one, one_mul]
  · intro PP _
    exact norm_char _ _
  · intro PP _
    rw [Units.coe_prod, norm_prod]
    exact Finset.prod_eq_one fun c _ => norm_char _ _
end GlobalTheory.ClassSumTranslate
