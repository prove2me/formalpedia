-- Prove2me | solution 1 for GlobalTheory.LeviHC.relativeCentre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:04.227616+00:00
-- url     : https://prove2.me/submissions/c577cef2-4dc5-4a21-851f-c00088a28f2f

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_2a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeCentre
import Theorems.hex_ab.hex_8a.Thm_GlobalTheory_LeviHC_RelCentre_exists_filtB
import Theorems.hex_ec.hex_88.Thm_GlobalTheory_LeviHC_RelCentre_central_of_filtB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open Matrix GlobalTheory.SmoothForms
open GlobalTheory GlobalTheory.LeviHC
namespace GlobalTheory.LeviHC
theorem _root_.solution : RelativeCentre := by
  intro A _ _ n X hX B hB z hz hc
  obtain ⟨d, hd⟩ := RelCentre.exists_filtB hB hz
  exact RelCentre.central_of_filtB hX B hB d z hd hc
end GlobalTheory.LeviHC
