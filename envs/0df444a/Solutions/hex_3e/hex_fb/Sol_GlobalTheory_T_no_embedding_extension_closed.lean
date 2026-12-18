-- Prove2me | solution 1 for GlobalTheory.T.no_embedding_extension_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:31:48.769054+00:00
-- url     : https://prove2.me/submissions/6f165bcc-b600-4bd5-8fe1-bcc29833dbab

import Mathlib
import Definitions.hex_1c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoEmbeddingExtensionClosed
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_1e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoEmbeddingExtensionClosedStatement
import Theorems.hex_db.hex_df.Thm_GlobalTheory_FrobFilt_noEmb_of_shortExact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B : GlobalTheory.Vert.Model O) (S : ShortComplex B.X.Modules), S.ShortExact → NoEmb B S.X₁ → NoEmb B S.X₃ → NoEmb B S.X₂ := by
  first | exact @GlobalTheory.FrobFilt.noEmb_of_shortExact | exact GlobalTheory.FrobFilt.noEmb_of_shortExact | (intros; apply GlobalTheory.FrobFilt.noEmb_of_shortExact <;> assumption)
end _root_.GlobalTheory.T
