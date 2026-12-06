-- Prove2me | solution 2 for Formalism.L2.SG.Pf.GeneratorChange.dl_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:46:58.607636+00:00
-- url     : https://prove2.me/submissions/b702419b-cb93-48fa-9399-294bdaaa6b3e

import Mathlib
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_a2.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocRealAtOrd
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Theorems.hex_27.hex_41.Thm_Formalism_L2_SG_Pf_GeneratorChange_zhat_comb
import Theorems.hex_f1.hex_56.Thm_Formalism_L2_SG_Pf_BBTie_bt_det_unitri_sub
import Theorems.hex_23.hex_ba.Thm_Formalism_L2_SG_Pf_BBTie_bt_lead_tri


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GeneratorChange
open Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.L2.SG.Pf.AtPt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
open Formalism.L2.SG.Pf.BBTie
variable {r : ℕ}
namespace Formalism.L2.SG.Pf.GeneratorChange
theorem _root_.solution (f f' : Fin (r + 1) → V) (C : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (hC0 : ∀ a b, b < a → C a b = 0) (hC1 : ∀ a, C a a = 1) (l : ℕ) :
    H.Dl f (comb C f') l = H.Dl f f' l := by
  unfold HermSp.Dl
  split_ifs with hl
  · rw [zhat_comb, bt_lead_tri hl _ _ hC0, Matrix.det_mul, bt_det_unitri_sub hl C hC0 hC1, mul_one]
  · rfl
end Formalism.L2.SG.Pf.GeneratorChange
