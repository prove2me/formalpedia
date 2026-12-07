-- Prove2me | Definitions.hex_1b.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCharacterTwistNontrivialGalois
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCharacterTwistNontrivialGalois
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:09:16.00442+00:00
-- url     : https://prove2.me/theorems/1b4f973f-5340-59e9-968d-5b80d9e93611
-- title:
--   Weil Character Twist Nontrivial Galois
-- statement:
--   Definitions and structural lemmas for Weil Character Twist Nontrivial Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilCharacterTwistNontrivialGalois.lean

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_d5.Thm_GlobalTheory_LBC_IsTwInt_conj
import Theorems.hex_23.hex_e7.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_map_conj_eq
import Theorems.hex_3d.hex_21.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_algebraMap
import Theorems.hex_28.hex_1b.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_modulus_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
namespace GlobalTheory.CompanionTheory.WcVol
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep (eq_one_or_eq_conj conj map_conj_eq continuous_conj modulus_algebraMap modulus_conj)
end GlobalTheory.CompanionTheory.WcVol


