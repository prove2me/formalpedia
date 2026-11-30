-- Prove2me | solution 1 for GlobalTheory.HypPrimVec.mem_of_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:15:33.371481+00:00
-- url     : https://prove2.me/submissions/3e1ecb7a-c8fa-4761-b8d2-a8a491cfd4ca

import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_09.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIdealCoprimeConjMulEqSpanSingletonStatement
import Definitions.hex_7e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimitiveVectorNormNegHyperbolicPair
import Theorems.hex_07.hex_02.Thm_GlobalTheory_HypPrimVec_mem_dual_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.HypPrimVec
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace GlobalTheory.HypPrimVec
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) {x : S.V}
    (h : ∀ y ∈ Λ, ∃ o : 𝓞 E, algebraMap (𝓞 E) E o = S.hT y x) : x ∈ Λ := by
  have hx : x ∈ Formalism.HermitianLatticesTheory.dual S.hT Λ := (mem_dual_iff Λ x).2 h
  rwa [hU] at hx
end GlobalTheory.HypPrimVec
