-- Prove2me | Definitions.hex_0b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisBaseChangeLocalAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisBaseChangeLocalAlgebra
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:08:00.817672+00:00
-- url     : https://prove2.me/theorems/0bf518a8-c5e5-5901-b55a-bd018d11ddc6
-- title:
--   Is Lie Eigenbasis Base Change Local Algebra
-- statement:
--   Definitions and structural lemmas for Is Lie Eigenbasis Base Change Local Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLieEigenbasisBaseChangeLocalAlgebra.lean

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
namespace GlobalTheory.EigBasisLocal
open EigenSplit LieEigen
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts scaleD)
end GlobalTheory.EigBasisLocal


