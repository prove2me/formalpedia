-- Prove2me | Definitions.hex_f5.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeIsometryConjPointSplitUpToIndexStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeIsometryConjPointSplitUpToIndexStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T02:21:43.361763+00:00
-- url     : https://prove2.me/theorems/f5910a0d-1a2e-5a44-9297-cda705b61ec7
-- title:
--   Exists Lattice Isometry Conj Point Split Up To Index Statement
-- statement:
--   Definitions and structural lemmas for Exists Lattice Isometry Conj Point Split Up To Index Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeIsometryConjPointSplitUpToIndexStatement.lean

import Mathlib
import Definitions.hex_3a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeIsometryConjPointSplitUpToIndex
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj


