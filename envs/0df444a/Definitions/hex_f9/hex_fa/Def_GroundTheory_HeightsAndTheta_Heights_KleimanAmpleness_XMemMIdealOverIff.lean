-- Prove2me | Definitions.hex_f9.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XMemMIdealOverIff
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XMemMIdealOverIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T00:07:58.411913+00:00
-- url     : https://prove2.me/theorems/f9fae1c7-f613-5c4b-abee-a76b932acf59
-- title:
--   XMem MIdeal Over Iff
-- statement:
--   Definitions and structural lemmas for XMem MIdeal Over Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/XMemMIdealOverIff.lean

import Mathlib
import Definitions.hex_cc.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerLast
import Definitions.hex_69.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTail
import Definitions.hex_f9.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_InterNumRestrictSt
import Definitions.hex_49.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraLast
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
section Generic
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ a, Fintype (ι a)] {k : Type} [Field k]
def genPtOf (W : Ideal (NumbersDVR.MRing ι k)) [W.IsPrime] :
    (Σ a, ι a) → FractionRing (NumbersDVR.MRing ι k ⧸ W) :=
  fun p => algebraMap _ _ (Ideal.Quotient.mk W (X p))
end Generic
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


