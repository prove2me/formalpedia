-- Prove2me | Definitions.hex_66.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:03:44.860572+00:00
-- url     : https://prove2.me/theorems/6642daf4-4946-5dde-91f9-f3c06d7a1ec7
-- title:
--   Torsion Prechart Points Separate
-- statement:
--   Definitions and structural lemmas for Torsion Prechart Points Separate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPrechartPointsSeparate.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowEqScaleAndExistsUniqueTorsion
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointsGenericFiniteStatement
import Definitions.hex_ec.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFiniteFreePointsSeparateStatement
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ChartSep
end GlobalTheory.ChartSep
namespace GlobalTheory.ChartSep
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ} {q : PrimeSpectrum R}
end GlobalTheory.ChartSep
namespace GlobalTheory.ChartSep
end GlobalTheory.ChartSep


