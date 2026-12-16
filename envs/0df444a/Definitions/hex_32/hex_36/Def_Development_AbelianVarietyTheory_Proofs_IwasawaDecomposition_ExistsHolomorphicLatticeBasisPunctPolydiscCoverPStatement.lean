-- Prove2me | Definitions.hex_32.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLatticeBasisPunctPolydiscCoverPStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLatticeBasisPunctPolydiscCoverPStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:50:35.289808+00:00
-- url     : https://prove2.me/theorems/3236b373-a992-5798-b804-366453ae5c36
-- title:
--   Exists Holomorphic Lattice Basis Punct Polydisc Cover PStatement
-- statement:
--   Definitions and structural lemmas for Exists Holomorphic Lattice Basis Punct Polydisc Cover PStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicLatticeBasisPunctPolydiscCoverPStatement.lean

import Mathlib
import Definitions.hex_2d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLatticeBasisPunctPolydiscCoverP
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory


