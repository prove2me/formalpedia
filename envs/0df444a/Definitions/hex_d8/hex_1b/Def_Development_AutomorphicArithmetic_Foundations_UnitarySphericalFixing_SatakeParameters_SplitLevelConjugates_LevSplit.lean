-- Prove2me | Definitions.hex_d8.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SplitLevelConjugates_LevSplit
-- name    : Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SplitLevelConjugates_LevSplit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T10:08:43.897517+00:00
-- url     : https://prove2.me/theorems/d81b4b25-a33d-5540-a421-6ecb5a708fe2
-- title:
--   Lev Split
-- statement:
--   Definitions and structural lemmas for Lev Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/UnitarySphericalFixing/SatakeParameters/SplitLevelConjugates/LevSplit.lean

import Mathlib
import Definitions.hex_c5.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SplitLevelConjugates_IsPrincipalCongruenceAt
import Definitions.hex_7d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitReductionStandardFrameConj
import Definitions.hex_43.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_G0LiftUnitaryCentralFrame
import Definitions.hex_e7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugateSplitPlaceUnitaryLocEqTransposeInv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.CenFrame
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.TypeRec.factG
namespace UpperTheory.One.M.B
variable {D : D7}
end UpperTheory.One.M.B
end


