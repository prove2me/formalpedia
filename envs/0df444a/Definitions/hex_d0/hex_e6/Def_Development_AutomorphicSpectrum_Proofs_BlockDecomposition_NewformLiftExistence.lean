-- Prove2me | Definitions.hex_d0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftExistence
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftExistence
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:04.429312+00:00
-- url     : https://prove2.me/theorems/d0e6423a-fef5-5b4f-8fdc-fdfb457f9e26
-- title:
--   Newform Lift Existence
-- statement:
--   Definitions and structural lemmas for Newform Lift Existence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftExistence.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField Ad3 Ad3.R
open GroundTheory.Global.RationalSymbol (prime unitAt)
open GroundTheory.Automorphic.GodementSection (adeleAt)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.RankinSelbergQ
open DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end GlobalTheory.CompanionTheory.RankinSelbergQ


