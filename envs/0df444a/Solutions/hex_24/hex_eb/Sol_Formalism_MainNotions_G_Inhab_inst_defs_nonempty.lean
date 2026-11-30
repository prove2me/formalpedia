-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.inst_defs_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:14:36.378774+00:00
-- url     : https://prove2.me/submissions/9d2ce48d-4c3b-4ab3-ba1e-78ef6fa7f475

import Definitions.hex_6c.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLoc
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Theorems.hex_27.hex_7a.Thm_Formalism_MainNotions_G_exists_inst_defs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.FrobeniusOrbits
variable (D : D7) (L : SizeData₂ D)
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (K : Consts) (Ce : ℝ) : ∃ X : Inst D L, EpDef X Ce ∧ KapIDef X K := by
  obtain ⟨X, -, -, hE, hK⟩ := exists_inst_defs (instOf D L) K Ce
  exact ⟨X, hE, hK⟩
end Formalism.MainNotions.G.Inhab
