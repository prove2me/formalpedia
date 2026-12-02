-- Prove2me | Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T16:14:28.783599+00:00
-- url     : https://prove2.me/theorems/a6c2da09-6c01-5d97-9956-a9218a94e4da
-- title:
--   PSmall Gen Heights Nonneg
-- statement:
--   Definitions and structural lemmas for PSmall Gen Heights Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
namespace SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def killBlocksBelow (j : ℕ) : MRing ι →+* MRing ι :=
  eval₂Hom C fun p ↦ if ((Fintype.equivFin K p.1 : Fin _) : ℕ) < j then 0 else X p
def chainIdeal (V : Ideal (MRing ι)) (j : ℕ) : Ideal (MRing ι) :=
  if j ≤ Fintype.card K then V.comap (killBlocksBelow j)
  else (Ideal.span {(2 : ℤ)}).comap (constantCoeff : MRing ι →+* ℤ)
end SmallGenHeightsNonneg
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


