-- Prove2me | Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:37:56.059328+00:00
-- url     : https://prove2.me/theorems/a5228deb-5728-4fb7-92a6-ae699089a6e0
-- title:
--   PModel Generic Point
-- statement:
--   Definitions and structural lemmas for PModel Generic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelGenericPoint.lean

import Mathlib
import Definitions.hex_33.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreSide
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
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
namespace ModelGenericPoint
variable {O : Type} [CommRing O] {K : Type} {ι : K → Type} (P : Ideal (NumbersDVR.MRing ι O))
def genPt : (Σ k, ι k) → FractionRing (NumbersDVR.MRing ι O ⧸ P) :=
  fun p => algebraMap (NumbersDVR.MRing ι O ⧸ P) _ (Ideal.Quotient.mk P (X p))
end ModelGenericPoint
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


