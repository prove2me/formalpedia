-- Prove2me | solution 1 for GlobalTheory.HoweLocal.mem_localNorms_of_liftUF_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:52:38.184148+00:00
-- url     : https://prove2.me/submissions/8f4b120d-56ef-433b-8149-9824d050d048

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_20.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalNormsOfLiftUFEq
import Theorems.hex_af.hex_3a.Thm_GlobalTheory_HoweLocal_map_div_mem_normGroup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_ac.hex_0c.Thm_GlobalTheory_HoweLocal_liftUF_val
import Theorems.hex_a6.hex_ab.Thm_GlobalTheory_IdemSupport_inv_mem_iff
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_f2.hex_0f.Thm_GlobalTheory_QuadSymbol_eta_eq_one_iff
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.HoweLocal
namespace GlobalTheory.HoweLocal
theorem _root_.solution (hC : GlobalTheory.Published.QuadraticClassFieldTheory)
    (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (h2 : Module.finrank F E = 2)
    (v : Pl F) (a : (Fv F v)ˣ) (t : Fˣ) (z : (AE F E)ˣ)
    (h : GlobalTheory.HoweLocal.liftUF v a =
      Units.map (algebraMap F (AF F)).toMonoidHom t * Units.map (Algebra.norm (AF F) : AE F E →* AF F) z) :
    a ∈ (Units.map (Algebra.norm (Fv F v) : Fv F v ⊗[F] E →* Fv F v)).range := by
  haveI : Algebra.IsQuadraticExtension F E := ⟨h2⟩
  have hP := ((hC.1 F E).2.2.2 t).2
  have hfin : ∀ u : Pl F, u ≠ v →
      GlobalTheory.QuadSymbol.eta F E (u.adicCompletion F) (GlobalTheory.QuadSymbol.finDiag F t u) = 1 := by
    intro u hu
    have := map_div_mem_normGroup (evFin F u) _ t z h 1 (by
      rw [liftUF_val, map_add, map_one,
        show evFin F u (GlobalTheory.LatVac.liftV v ((a : Fv F v) - 1)) = 0 from evalV_singleFin_ne hu _, add_zero]
      rfl)
    rw [mul_one, inv_mem_iff] at this
    exact GlobalTheory.QuadSymbol.eta_eq_one_iff.2 this
  have hinf : ∀ w : InfinitePlace F,
      GlobalTheory.QuadSymbol.eta F E w.Completion (GlobalTheory.QuadSymbol.infDiag F t w) = 1 := by
    intro w
    have := map_div_mem_normGroup (evInf F w) _ t z h 1 (by
      rw [liftUF_val, map_add, map_one,
        show evInf F w (GlobalTheory.LatVac.liftV v ((a : Fv F v) - 1)) = 0 from map_zero (GlobalTheory.AutFunCompare.evW w), add_zero]
      rfl)
    rw [mul_one, inv_mem_iff] at this
    exact GlobalTheory.QuadSymbol.eta_eq_one_iff.2 this
  unfold GlobalTheory.QuadSymbol.etaProd at hP
  rw [Finset.prod_eq_one fun w _ => hinf w, mul_one, finprod_eq_single _ v hfin] at hP
  have ht := GlobalTheory.QuadSymbol.eta_eq_one_iff.1 hP
  have hv := map_div_mem_normGroup (evFin F v) _ t z h a (by
    rw [liftUF_val, map_add, map_one, GlobalTheory.LatVac.evFin_liftV, add_sub_cancel])
  have := mul_mem ht hv
  rw [show GlobalTheory.QuadSymbol.finDiag F t v = GlobalTheory.QuadSymbol.toUnits F (Fv F v) t from rfl, mul_inv_cancel_left] at this
  exact this
end GlobalTheory.HoweLocal
