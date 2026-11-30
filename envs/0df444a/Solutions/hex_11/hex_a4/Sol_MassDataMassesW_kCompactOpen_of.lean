-- Prove2me | solution 1 for MassDataMassesW.kCompactOpen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:54:15.604073+00:00
-- url     : https://prove2.me/submissions/45a53525-2a6a-486e-8ff7-b996a39e2e92

import Definitions.hex_63.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_TensLiftSelf
import Definitions.hex_f6.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactStabGLHat
import Theorems.hex_20.hex_76.Thm_MassDataMassesW_KCptW_kf_iff
import Theorems.hex_41.hex_4b.Thm_MassDataMassesW_KCptW_isCompact_stabGLHat
import Theorems.hex_ce.hex_7c.Thm_MassDataMassesW_KCptW_isOpen_stabGLHat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub KCptW
namespace MassDataMassesW
theorem _root_.solution (hO : LatHatOpen) (hC : LatHatCompact) : KCompactOpen := by
  intro D X
  have : FiniteDimensional X.B.I.F X.B.I.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  have hMo := hO (F := X.B.I.F) X.B.I.L X.B.I.L_span X.B.I.L_fg
  have hMc := hC (F := X.B.I.F) X.B.I.L X.B.I.L_span X.B.I.L_fg
  have eK : (KX X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)) =
      incAf X.B.I.cm.sig X.B.I.J ⁻¹' stabGLHat (F := X.B.I.F) (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)) := by
    ext g
    exact kf_iff X.B.I.cm.sig X.B.I.J _ g
  have hinc : Continuous (incAf X.B.I.cm.sig X.B.I.J) := continuous_subtype_val
  rw [eK]
  refine ⟨?_, (isOpen_stabGLHat X.B.I.L hMc hMo).preimage hinc⟩
  exact (PI.AdicCompletionValuation.isClosed_HR (Af X.B.I.F) X.B.I.cm.sig X.B.I.J).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_stabGLHat X.B.I.L X.B.I.L_span hMc)
end MassDataMassesW
