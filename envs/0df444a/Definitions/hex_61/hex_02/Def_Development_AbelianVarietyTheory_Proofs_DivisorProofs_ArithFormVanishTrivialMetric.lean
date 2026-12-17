-- Prove2me | Definitions.hex_61.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormVanishTrivialMetric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormVanishTrivialMetric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:51:15.914387+00:00
-- url     : https://prove2.me/theorems/610299dd-2657-5a51-896f-d4862cd6c7f0
-- title:
--   Arith Form Vanish Trivial Metric
-- statement:
--   Definitions and structural lemmas for Arith Form Vanish Trivial Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithFormVanishTrivialMetric.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_43.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernIntegralIndependentOfCoefficientStatement
import Definitions.hex_83.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFunctionalVanishesOnMonomialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.VertDeg
end GlobalTheory.VertDeg


