-- Prove2me | solution 1 for PositivityTheory.ThKF.A.actsD_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:50.811915+00:00
-- url     : https://prove2.me/submissions/e806bf88-3a22-43e4-a08f-5ca35039d065

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_7b.hex_85.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_NonemptyCoord
import Definitions.hex_7d.hex_e9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanEvaluationVector
import Theorems.hex_8b.hex_f8.Thm_PositivityTheory_ThKF_A_actsD_of
import Theorems.hex_e2.hex_5e.Thm_PositivityTheory_ThKF_A_archimedean_evaluation_vector
import Theorems.hex_25.hex_d5.Thm_PositivityTheory_ThKF_A_Coord_hasDerivAt_D
import Theorems.hex_df.hex_bc.Thm_PositivityTheory_ThKF_W_mixedSpaceVecPairAsAdeles_real_smul
import Theorems.hex_08.hex_ea.Thm_PositivityTheory_ThKF_W_pureA_schrInf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.A
open scoped TensorProduct NNReal ENNReal Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Real RealInnerProductSpace Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKF.W GlobalTheory.HeisSchA GlobalTheory.RealWeil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace PositivityTheory.ThKF.A
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (M : Model σ X W) (C : Coord F (Fin n × Fin d)) {u}
    (hu : At (evI F) u) (f : SInf F (Fin n × Fin d)) : ActsD (evI F) (M.heisLine ψ u) f (C.D (vec M u) f) := by
  refine actsD_of (T := fun t => schrInf F ψ (t • vec M u) f) (fun h => ⟨by rw [h, map_zero], fun t => funext fun x => mul_zero _⟩)
    (fun t g _ => ?_) (C.hasDerivAt_D hψ _ f)
  have e : realAd F t = rAd (F := F) t := by
    rw [realAd, Algebra.algebraMap_eq_smul_one]; rfl
  rw [pureA_schrInf, mixedSpaceVecPairAsAdeles_real_smul, archimedean_evaluation_vector M hu, ← map_smul, ← e]
  rfl
end PositivityTheory.ThKF.A
