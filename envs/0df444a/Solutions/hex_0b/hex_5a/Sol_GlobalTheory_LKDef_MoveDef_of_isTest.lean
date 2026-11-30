-- Prove2me | solution 1 for GlobalTheory.LKDef.MoveDef.of_isTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:06:39.293444+00:00
-- url     : https://prove2.me/submissions/e54a9e2f-73c4-4a66-b614-4154024fd06a

import Mathlib
import Definitions.hex_52.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkedSumIrr
import Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent
import Definitions.hex_f3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsSamePolarization
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.LKDef
namespace MoveDef
theorem _root_.solution (H : MoveDef) (G : HTGroup p) (ha : G.a = 1) (hn : Odd G.n) (wt sel : Polynomial G.F → ℂ)
    (hsel : IsSel G sel) (L : G.Level) (f : G.GAf → ℂ)
    (hf : IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f) (r : ℕ) (hr : 0 < r) (K : Subgroup (Gr G r))
    (φ : Gr G r → ℂ) (hφ : IsTest (sigG G r) (KHT p G.m G.n r G.Fw) K φ) :
    markedSumIrr G wt sel L.K.toSubgroup f r K φ = dSumIrr G wt L.K.toSubgroup f r K φ :=
  H p G ha hn wt sel hsel _ f r K φ hr hf.2.2.1 hφ.2.2.1
end MoveDef
end GlobalTheory.LKDef
