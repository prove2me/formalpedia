-- Prove2me | solution 1 for P2M_GlobalTheory_EvInj_finprod_ne_zero__96db7a70c5aa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:03:18.39679+00:00
-- url     : https://prove2.me/submissions/49b0a1d8-d8d9-42d4-87d7-a76d78243bc8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_74.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenInjectiveExtends

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.EvInj
namespace GlobalTheory.EvInj
theorem _root_.solution {ι : Type} {g : ι → ℂ} (h : ∀ i, g i ≠ 0) : ∏ᶠ i, g i ≠ 0 := by
  classical
  rw [finprod_def]
  split_ifs
  · exact Finset.prod_ne_zero_iff.2 fun i _ => h i
  · exact one_ne_zero
end GlobalTheory.EvInj
