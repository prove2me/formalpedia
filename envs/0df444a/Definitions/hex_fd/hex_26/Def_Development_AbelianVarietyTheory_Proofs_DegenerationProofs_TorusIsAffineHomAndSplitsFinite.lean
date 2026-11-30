-- Prove2me | Definitions.hex_fd.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusIsAffineHomAndSplitsFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusIsAffineHomAndSplitsFinite
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:59:18.482626+00:00
-- url     : https://prove2.me/theorems/fd266886-b4a3-4748-a77a-da3722b4c6a7
-- title:
--   Torus Is Affine Hom And Splits Finite
-- statement:
--   Definitions and structural lemmas for Torus Is Affine Hom And Splits Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorusIsAffineHomAndSplitsFinite.lean

import Mathlib
import Definitions.hex_fd.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_GenericFiberGluing_SemistableCompleteSplit
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_d2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAffineHomOfIsAffineHomPullbackSndOfFpqc
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSpecialise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory
end GlobalTheory


