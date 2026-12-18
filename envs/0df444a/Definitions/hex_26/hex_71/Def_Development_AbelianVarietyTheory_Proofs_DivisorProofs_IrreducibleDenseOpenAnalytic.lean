-- Prove2me | Definitions.hex_26.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleDenseOpenAnalytic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleDenseOpenAnalytic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:09:57.952359+00:00
-- url     : https://prove2.me/theorems/2671194e-5812-5b4c-99ed-59a3c5e0303c
-- title:
--   Irreducible Dense Open Analytic
-- statement:
--   Definitions and structural lemmas for Irreducible Dense Open Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleDenseOpenAnalytic.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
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
namespace GlobalTheory.GroupBplus.Aff
section ChartAssemble
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {N : ℕ}
end ChartAssemble
end GlobalTheory.GroupBplus.Aff


