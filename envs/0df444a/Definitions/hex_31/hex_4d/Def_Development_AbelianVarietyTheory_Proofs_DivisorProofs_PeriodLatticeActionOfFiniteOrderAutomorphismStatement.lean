-- Prove2me | Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodLatticeActionOfFiniteOrderAutomorphismStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodLatticeActionOfFiniteOrderAutomorphismStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:02:05.837384+00:00
-- url     : https://prove2.me/theorems/314da00e-0841-557a-a64b-c72f1b3a7632
-- title:
--   Period Lattice Action Of Finite Order Automorphism Statement
-- statement:
--   Definitions and structural lemmas for Period Lattice Action Of Finite Order Automorphism Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodLatticeActionOfFiniteOrderAutomorphismStatement.lean

import Mathlib
import Definitions.hex_dd.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodLatticeActionOfFiniteOrderAutomorphism
import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
open AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory


