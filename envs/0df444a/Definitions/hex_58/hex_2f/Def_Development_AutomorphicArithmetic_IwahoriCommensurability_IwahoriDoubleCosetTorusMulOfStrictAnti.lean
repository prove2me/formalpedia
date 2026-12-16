-- Prove2me | Definitions.hex_58.hex_2f.Def_Development_AutomorphicArithmetic_IwahoriCommensurability_IwahoriDoubleCosetTorusMulOfStrictAnti
-- name    : Development_AutomorphicArithmetic_IwahoriCommensurability_IwahoriDoubleCosetTorusMulOfStrictAnti
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:12:56.825271+00:00
-- url     : https://prove2.me/theorems/582f6f4f-18f0-53a1-8713-7a6a393739dd
-- title:
--   Iwahori Double Coset Torus Mul Of Strict Anti
-- statement:
--   Definitions and structural lemmas for Iwahori Double Coset Torus Mul Of Strict Anti, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IwahoriCommensurability/IwahoriDoubleCosetTorusMulOfStrictAnti.lean

import Mathlib
import Definitions.hex_3a.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryPrimeFunction
import Definitions.hex_ed.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetTorusNilpotent
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
import Definitions.hex_c6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddCharConductorMaxIdeal
import Definitions.hex_ac.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeedOrbKVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG
namespace UpperTheory.IwMul
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
end UpperTheory.IwMul


