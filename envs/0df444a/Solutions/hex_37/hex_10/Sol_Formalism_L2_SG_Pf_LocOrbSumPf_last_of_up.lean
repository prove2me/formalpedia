-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocOrbSumPf.last_of_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:50:44.431355+00:00
-- url     : https://prove2.me/submissions/dd98d84d-74dc-46f2-ac3a-94ed78e3c5ea

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LocOrbSumPf
theorem _root_.solution {R : Type} [CommRing R] {n : ℕ} (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h1 : ∀ a, ρ a a = 1) (h2 : ∀ a b, b < a → ρ a b = 0) (j : Fin (n + 1)) :
    ρ (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
  by_cases hj : j = Fin.last n
  · rw [if_pos hj, hj, h1]
  · rw [if_neg hj]; exact h2 _ _ (lt_of_le_of_ne (Fin.le_last j) hj)
end Formalism.L2.SG.Pf.LocOrbSumPf
