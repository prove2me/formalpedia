-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.unramified_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:36.989456+00:00
-- url     : https://prove2.me/submissions/4a216adc-ddfb-441a-a173-9eae3dbf0e4a

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra K E]
omit [Algebra K E]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution :
    (∀ P : HeightOneSpectrum (𝓞 E),
      Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) P.asIdeal) ↔
    ∀ (P : Ideal (𝓞 E)) [P.IsPrime], P ≠ ⊥ →
      Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) P :=
  ⟨fun H P hP h => H ⟨P, hP, h⟩, fun H P => H P.asIdeal P.ne_bot⟩
end GlobalTheory.NormLevelCompare
