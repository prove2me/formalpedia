-- Prove2me | solution 1 for local_indices_at_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:43:38.628621+00:00
-- url     : https://prove2.me/submissions/7f1b7407-28a6-49f9-934d-fb93c7d2ddcc

import Definitions.hex_24.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocOpenHolds
import Definitions.hex_48.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataIndices
import Theorems.hex_6f.hex_7d.Thm_MassDataIdxSteps_locOpen_holds
import Theorems.hex_97.hex_fd.Thm_MassDataIdxSteps_massDataIndices_of_locOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : Formalism.L2.SG.TypedSets.LocIn (Formalism.L2.SG.TypedSets.TypX X)) (A : Formalism.L2.SG.TypedSets.AnIn), Formalism.L2.SG.TypedSets.InIndicesAt X hb hK FdN FdN' u u' X0 L A :=
  MassDataIdxSteps.massDataIndices_of_locOpen MassDataIdxSteps.locOpen_holds
