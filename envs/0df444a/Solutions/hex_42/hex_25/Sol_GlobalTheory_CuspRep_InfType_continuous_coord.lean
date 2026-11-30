-- Prove2me | solution 1 for GlobalTheory.CuspRep.InfType.continuous_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:30:05.870012+00:00
-- url     : https://prove2.me/submissions/e286b949-f25f-41e0-b3bf-5fea0a38169d

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.InfType
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.InfType
theorem _root_.solution (τ : E →+* ℂ) : Continuous (coord τ) := by
  unfold coord
  split_ifs
  · exact continuous_apply _
  · exact Complex.continuous_conj.comp (continuous_apply _)
end GlobalTheory.CuspRep.InfType
