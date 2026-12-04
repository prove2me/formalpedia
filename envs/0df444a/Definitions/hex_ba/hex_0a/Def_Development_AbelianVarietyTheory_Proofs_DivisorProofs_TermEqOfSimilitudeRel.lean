-- Prove2me | Definitions.hex_ba.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermEqOfSimilitudeRel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermEqOfSimilitudeRel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:43:42.927633+00:00
-- url     : https://prove2.me/theorems/ba0a6312-0eca-5590-a09c-54db7e6781c5
-- title:
--   Term Eq Of Similitude Rel
-- statement:
--   Definitions and structural lemmas for Term Eq Of Similitude Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TermEqOfSimilitudeRel.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_1b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzIsogenyClassPointSumCompMulEquivStatement
import Definitions.hex_87.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsSamePolarizationStatement
import Definitions.hex_55.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairTermEqPointSumAnyTrivialisationStatement
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.LKMid.RelMove
section Generic
variable {S A : Type*} [Ring S] [CommRing A] [Algebra A S]
end Generic
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
def cj (y : G.Cˣ) : G.Cˣ × ℚˣ ≃* G.Cˣ × ℚˣ := (MulAut.conj y).prodCongr (MulEquiv.refl ℚˣ)
end GlobalTheory.LKMid.RelMove
namespace GlobalTheory.LKMid.Pair
end GlobalTheory.LKMid.Pair


