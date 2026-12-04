-- Prove2me | solution 1 for PositivityTheory.ThKR.fr_adMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:17:48.679184+00:00
-- url     : https://prove2.me/submissions/ec69d5d5-9037-4e37-a9c3-c38f506dd4c1

import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_35.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelGood
import Theorems.hex_74.hex_7f.Thm_PositivityTheory_ThKR_sigR_sigR
import Theorems.hex_e6.hex_85.Thm_PositivityTheory_ThKR_map_cT_inclR
import Theorems.hex_45.hex_76.Thm_PositivityTheory_ThKR_gram_adMat
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_43.hex_4e.Thm_GlobalTheory_Orb_archMat_eq_archEquiv
import Theorems.hex_35.hex_05.Thm_GlobalTheory_Orb_continuous_infEmb
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open PositivityTheory PositivityTheory.ThKR
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Orb (archMat archMat_apply archMat_eq_archEquiv continuous_infEmb)
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
namespace PositivityTheory.ThKR
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) :
    Sieg.Fr (sigR (AF F) σ) (JR (F := F) (AF F) J) (adMat F X) (adMat F Y) where
  ss := sigR_sigR (AF F) (sigma_sigma h)
  herm := by
    have cJ : Formalism.UG.cT (σ : E →+* E) J = J := Matrix.ext fun i j => hJ.1 i j
    rw [JR, ← map_cT_inclR, cJ]
  xx := by rw [gram_adMat, hW.xx, Matrix.map_zero _ (map_zero _)]
  yy := by rw [gram_adMat, hW.yy, Matrix.map_zero _ (map_zero _)]
  xy := by rw [gram_adMat, hW.xy, Matrix.map_one _ (map_zero _) (map_one _)]
end PositivityTheory.ThKR
