-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.wave_local_positive_compact_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:54.378738+00:00
-- url     : https://prove2.me/submissions/b3387425-0c66-4fdb-865b-9f9bc1a5bee7

import Definitions.hex_f6.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockKWaveC
import Definitions.hex_e1.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPosCompactSupport
import Definitions.hex_e6.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeStandardCompact
import Definitions.hex_06.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorIsomorphismCompactSupport
import Definitions.hex_0d.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocalPositiveCompactSupport
import Theorems.hex_bf.hex_5e.Thm_Formalism_FourierDecayAlt_P_wave_local_compact_support_route
import Theorems.hex_e3.hex_34.Thm_Formalism_FourierDecayAlt_P_degree_of_plane_wave
import Theorems.hex_0a.hex_ed.Thm_Formalism_FourierDecayAlt_P_module_form_pos_compact_support
import Theorems.hex_50.hex_4a.Thm_Formalism_FourierDecayAlt_P_size_standard_compact
import Theorems.hex_a2.hex_d6.Thm_Formalism_FourierDecayAlt_P_vector_isomorphism_compact_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBL.WaveLocBPCpt := fun hA hPSC =>
  Formalism.FourierDecayAlt.P.wave_local_compact_support_route hA hPSC Formalism.FourierDecayAlt.P.degree_of_plane_wave Formalism.FourierDecayAlt.P.size_standard_compact
    Formalism.FourierDecayAlt.P.vector_isomorphism_compact_support Formalism.FourierDecayAlt.P.module_form_pos_compact_support
end Formalism.FourierDecayAlt.P
