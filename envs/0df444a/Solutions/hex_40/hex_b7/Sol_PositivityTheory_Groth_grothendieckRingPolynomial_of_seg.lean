-- Prove2me | solution 1 for PositivityTheory.Groth.grothendieckRingPolynomial_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T09:46:13.929748+00:00
-- url     : https://prove2.me/submissions/77accebd-9c5f-4050-a3ba-5ad4cc891093

import Mathlib
import Definitions.hex_9a.hex_c5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_GrothOfThree
import Definitions.hex_9d.hex_e9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_LUnlinkedIrrOfSeg
import Definitions.hex_ad.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_EmbeddingMiddleFactorTriple
import Definitions.hex_4f.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
import Theorems.hex_18.hex_00.Thm_Formalism_FrobeniusOrbits_Principal_comm_of
import Theorems.hex_df.hex_96.Thm_P2M_PositivityTheory_Exh_midP__6e446ce4a234
import Theorems.hex_ad.hex_57.Thm_P2M_PositivityTheory_Exh_refineP__0a86dd3f16d0
import Theorems.hex_28.hex_12.Thm_P2M_PositivityTheory_Exh_swapP__3c5ca62f8c32
import Theorems.hex_ad.hex_52.Thm_PositivityTheory_Exh_irreducibleAdmissibleGL
import Theorems.hex_83.hex_43.Thm_PositivityTheory_Exh_lUnlinkedIrr_of_seg
import Theorems.hex_da.hex_dc.Thm_PositivityTheory_Groth_ClsOfF_comm_of
import Theorems.hex_14.hex_9e.Thm_PositivityTheory_Groth_groth_of_three


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Groth
namespace PositivityTheory.Groth
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) : GlobalTheory.Published.GrothendieckRingPolynomial := by
  have hu := Exh.lUnlinkedIrr_of_seg hZ
  refine groth_of_three hZ (fun k _ _ _ _ => hu k) (fun k _ _ _ _ => ?_)
  exact ⟨Exh.midP' k Exh.irreducibleAdmissibleGL, Exh.refineP' k,
    Exh.swapP' k (ClsOfF.comm_of (hu k))⟩
end PositivityTheory.Groth
