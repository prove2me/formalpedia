-- Prove2me | Definitions.hex_cf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionFlatLocallyQuasiFiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionFlatLocallyQuasiFiniteStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:04:00.645999+00:00
-- url     : https://prove2.me/theorems/cfea49be-cbcb-5e92-82b9-7ee93ef314ce
-- title:
--   Torsion Flat Locally Quasi Finite Statement
-- statement:
--   Definitions and structural lemmas for Torsion Flat Locally Quasi Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TorsionFlatLocallyQuasiFiniteStatement.lean

import Mathlib
import Definitions.hex_d0.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionFlatLocallyQuasiFinite
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory


