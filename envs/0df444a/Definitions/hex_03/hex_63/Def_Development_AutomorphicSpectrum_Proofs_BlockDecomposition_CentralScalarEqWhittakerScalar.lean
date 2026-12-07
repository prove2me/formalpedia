-- Prove2me | Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralScalarEqWhittakerScalar
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralScalarEqWhittakerScalar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:08:35.020301+00:00
-- url     : https://prove2.me/theorems/0363b9ae-56ec-5f08-a89f-0ada38ffbc92
-- title:
--   Central Scalar Eq Whittaker Scalar
-- statement:
--   Definitions and structural lemmas for Central Scalar Eq Whittaker Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralScalarEqWhittakerScalar.lean

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_7d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusAverageIdentity
import Definitions.hex_51.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalWhittakerCentralCharacterStatement
import Definitions.hex_64.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCentralCharacterAtZeroStatement
import Definitions.hex_ab.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGlobalCentralScalarEqOneStatement
import Definitions.hex_c1.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalBoundNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.CenTheta
noncomputable section
namespace GlobalTheory.CompanionTheory.CenTheta
def CenFix (K : Type) [Field K] [NumberField K] : Prop :=
  Module.finrank ℚ K = 2 → IsTotallyComplex K →
  ∀ (DK : DatK K) c n t S, AdmK DK c n t S → ∀ M : ∀ v : Pl, LM c v, AdmM M → ∀ z : Jd,
    ∃ u : ℂ, ‖u‖ = 1 ∧ (∀ g, WM n t M (dg2 z z * g) = u * WM n t M g) ∧
      ∀ (R : Finset (Pl →₀ ℤ)) (Sv : Finset Pl) (κ₀ : ℂ),
        (∀ g ∈ Gp M, HasSum (fun α : ℚˣ => κ₀ * WM n t M (dg2 (pri α) 1 * g))
          (thA R Sv n t M g - th0 R Sv n t M g)) →
        (∀ g ∈ Gp M, ∀ x : 𝔸[ℚ], th0 R Sv n t M (uni2 x * g) = th0 R Sv n t M g) →
        (∀ γ : GL (Fin 2) ℚ, (γ.val).det = 1 → ∀ g ∈ Gp M,
          thA R Sv n t M (dia2 γ * g) = thA R Sv n t M g) →
        ∀ g ∈ Gp M, th0 R Sv n t M (dg2 z z * g) = u * th0 R Sv n t M g
end GlobalTheory.CompanionTheory.CenTheta


