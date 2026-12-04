-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.factIwLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:00:12.727666+00:00
-- url     : https://prove2.me/submissions/80862e2d-a422-4e45-98a4-319ff634e62b

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Theorems.hex_83.hex_bd.Thm_Formalism_MainNotions_Gaps_LG_iw_le
import Theorems.hex_44.hex_f9.Thm_Formalism_MainNotions_Gaps_LG_iw_T_not_mem
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ad.hex_5e.Thm_Formalism_MainNotions_Gaps_LevGap_map_int_mem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution : FactIwLe := by
  intro R H T pz piG h i v hv s
  obtain ⟨pzc, hpzc⟩ := Formalism.MainNotions.Gaps.LevGap.map_int_mem (H.conj : H.E →+* H.E) pz
  have hpz : (((hostPar H T pz piG).pz : 𝓞 H.E) : H.E) * (pzc : H.E) = (((hostPar H T pz piG).T : ℕ) : H.E) := by
    have e1 : ((pzc : 𝓞 H.E) : H.E) = H.conj (pz : H.E) := hpzc
    rw [e1]; exact h.pz_norm
  exact iw_le (hostPar H T pz piG) rfl pzc hpz v (iw_T_not_mem H h i v hv) s.core
end Formalism.MainNotions.Gaps.LG
