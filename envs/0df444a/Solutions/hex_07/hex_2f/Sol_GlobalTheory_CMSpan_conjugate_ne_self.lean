-- Prove2me | solution 1 for GlobalTheory.CMSpan.conjugate_ne_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:22:54.425469+00:00
-- url     : https://prove2.me/submissions/6cb1fc06-e4fa-432b-9e4f-4ad9b0ec50e9

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_ae.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeImageSpansReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
open GlobalTheory GlobalTheory.CMSpan
open ComplexConjugate
namespace GlobalTheory.CMSpan
theorem _root_.solution {E : Type} [Field E] [IsTotallyComplex E] (σ : E →+* ℂ) :
    ComplexEmbedding.conjugate σ ≠ σ := fun h =>
  IsTotallyComplex.complexEmbedding_not_isReal σ (ComplexEmbedding.isReal_iff.2 h)
end GlobalTheory.CMSpan
