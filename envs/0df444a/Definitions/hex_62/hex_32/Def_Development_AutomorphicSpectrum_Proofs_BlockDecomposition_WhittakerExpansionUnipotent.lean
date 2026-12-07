-- Prove2me | Definitions.hex_62.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerExpansionUnipotent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerExpansionUnipotent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:16.516404+00:00
-- url     : https://prove2.me/theorems/6232f430-264e-5a37-a22d-ca1ddab9a6bd
-- title:
--   Whittaker Expansion Unipotent
-- statement:
--   Definitions and structural lemmas for Whittaker Expansion Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerExpansionUnipotent.lean

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
namespace GlobalTheory.CompanionTheory.GA.WhitU
abbrev idl (a : ℚˣ) : (𝔸[ℚ])ˣ := Units.map (algebraMap ℚ 𝔸[ℚ]).toMonoidHom a
end GlobalTheory.CompanionTheory.GA.WhitU


