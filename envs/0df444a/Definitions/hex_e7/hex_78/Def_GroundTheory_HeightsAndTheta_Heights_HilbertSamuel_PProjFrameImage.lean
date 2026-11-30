-- Prove2me | Definitions.hex_e7.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameImage
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjFrameImage
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:30:38.368803+00:00
-- url     : https://prove2.me/theorems/e7786fe7-6d81-5d40-8b42-f99a1f2f39b7
-- title:
--   PProj Frame Image
-- statement:
--   Definitions and structural lemmas for PProj Frame Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PProjFrameImage.lean

import Mathlib
import Definitions.hex_02.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
namespace ProjFrameImage
variable {D : ℕ} {Ω : Type} [Field Ω] {κ : Type} [Fintype κ]
def coneEval (x : Ix κ → Ω) :
    MvPolynomial Unit (MRing (GlobalTheory κ) ⧸ coordIdeal ℤ x) →+* Polynomial Ω :=
  eval₂Hom (Ideal.Quotient.lift (coordIdeal ℤ x) (coneMap ℤ x).toRingHom
    (fun _a ha => (RingHom.mem_ker).1 ha)) (fun _ => 1)
end ProjFrameImage
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


