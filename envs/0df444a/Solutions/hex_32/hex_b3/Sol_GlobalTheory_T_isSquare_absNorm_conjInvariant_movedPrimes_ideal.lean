-- Prove2me | solution 1 for GlobalTheory.T.isSquare_absNorm_conjInvariant_movedPrimes_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:00:41.627601+00:00
-- url     : https://prove2.me/submissions/bb687b4c-9333-4dd4-ac82-3f8294ee805d

import Mathlib
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSquareAbsNormConjInvariantMovedPrimesIdeal
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSquareAbsNormConjInvariantMovedPrimesIdealStatement
import Theorems.hex_de.hex_ff.Thm_GlobalTheory_SquareNorm_isSquare_absNorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (𝔡 : Ideal (𝓞 E)), 𝔡 ≠ ⊥ → 𝔡.map (H.bar : 𝓞 E →+* 𝓞 E) = 𝔡 → (∀ P : Ideal (𝓞 E), P.IsPrime → 𝔡 ≤ P → P.map (H.bar : 𝓞 E →+* 𝓞 E) ≠ P) → IsSquare (Ideal.absNorm 𝔡) := by
  first | exact @GlobalTheory.SquareNorm.isSquare_absNorm | exact GlobalTheory.SquareNorm.isSquare_absNorm | (intros; apply GlobalTheory.SquareNorm.isSquare_absNorm <;> assumption)
end _root_.GlobalTheory.T
