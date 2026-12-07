-- Prove2me | Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorRankThreeUnramified
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorRankThreeUnramified
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:16.305581+00:00
-- url     : https://prove2.me/theorems/97ff6cc8-9c1e-55ee-82b7-9dd08192a721
-- title:
--   Local LFactor Rank Three Unramified
-- statement:
--   Definitions and structural lemmas for Local LFactor Rank Three Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLFactorRankThreeUnramified.lean

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
namespace GlobalTheory.CompanionTheory.EulerThree.HalfWt
open GlobalTheory.CompanionTheory.EulerThree
def parA (D : Dat) (c : HeckeCharacter ℚ) (v : Pl) : ℂ :=
  (((D.ν v * localChar c v) (unifUnit (Qv v)) : ℂˣ) : ℂ)
def parB (c : HeckeCharacter ℚ) (v : Pl) : ℂ :=
  ((localChar c v (unifUnit (Qv v)) : ℂˣ) : ℂ)
def parC (D : Dat) (c : HeckeCharacter ℚ) (v : Pl) : ℂ :=
  ((((D.ν v)⁻¹ * localChar c v) (unifUnit (Qv v)) : ℂˣ) : ℂ)
end GlobalTheory.CompanionTheory.EulerThree.HalfWt


