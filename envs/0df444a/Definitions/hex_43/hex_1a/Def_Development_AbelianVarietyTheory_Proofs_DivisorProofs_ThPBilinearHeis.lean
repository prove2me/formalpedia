-- Prove2me | Definitions.hex_43.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThPBilinearHeis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThPBilinearHeis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T13:44:48.845764+00:00
-- url     : https://prove2.me/theorems/431a422c-f947-5d1f-bd67-4c3ffd318c64
-- title:
--   Th PBilinear Heis
-- statement:
--   Definitions and structural lemmas for Th PBilinear Heis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThPBilinearHeis.lean

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_9f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThAHeisEntireLinearInjective
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_02.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PolyDerivMonomialOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdTh
end GlobalTheory.AdTh


