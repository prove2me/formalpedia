-- Prove2me | solution 1 for GlobalTheory.WhitBump.FinBump.bumpFin_zero_of_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:59.929304+00:00
-- url     : https://prove2.me/submissions/1f7d9188-faf8-47d3-b312-5e8bacb0a885

import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_5a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentMemUpperUnipotent
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerBumpFiniteFactorProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
open GlobalTheory GlobalTheory.WhitBump GlobalTheory.WhitBump.FinBump
namespace GlobalTheory.WhitBump.FinBump
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
    {g : GL (Fin n) (Af E)}
    (h : ¬ ∃ u ∈ GlobalTheory.SmGL.unipB (Af E) (Fin n), u⁻¹ * g ∈ GroundTheory.Automorphic.AdelicGLn.integralFiniteGL E n) :
    bumpFin g = 0 := by
  unfold bumpFin; rw [dif_neg h]
end GlobalTheory.WhitBump.FinBump
