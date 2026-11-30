-- Prove2me | Definitions.hex_57.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleDeterminantTwist
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleDeterminantTwist
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:07:42.62714+00:00
-- url     : https://prove2.me/theorems/576726f9-9b36-5d2f-9a31-4de2873cc92e
-- title:
--   Jacquet Module Determinant Twist
-- statement:
--   Definitions and structural lemmas for Jacquet Module Determinant Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetModuleDeterminantTwist.lean

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f1.hex_18.Thm_GroundTheory_Automorphic_Iwasawa_mem_blockUpper
import Theorems.hex_ec.hex_d2.Thm_GroundTheory_Automorphic_Measures_coe_parabolicCoord_symm_single
import Theorems.hex_7f.hex_c2.Thm_GroundTheory_Automorphic_Measures_modularCharacter_blockUpper
import Theorems.hex_77.hex_b4.Thm_GroundTheory_Automorphic_Measures_mul_single_mul_apply
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GlobalTheory.CompanionTheory.JacBridge
open GlobalTheory.SmGL Matrix
open scoped Kronecker
open GroundTheory.Automorphic.Parabolic (levi jacquetRep JacquetModule sqrtModular invSqrtModular leviIncl unipotentRadical
  jacquetRep_mk mem_unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper mem_blockUpper)
open GroundTheory.Automorphic.Measures (adLie parabolicCoord ParabolicIndex coe_adLie coe_parabolicCoord_symm_single
  mul_single_mul_apply modularCharacter_blockUpper)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β' : Type} [Fintype β'] [LinearOrder β'] {m' : β' → Type} [∀ j, Fintype (m' j)]
  [∀ j, DecidableEq (m' j)] {N : ℕ}
def adCoord {γ : Fin N → ℕ} (p : blockUpper k N γ) :
    (ParabolicIndex N γ → k) →ₗ[k] (ParabolicIndex N γ → k) :=
  (((parabolicCoord k N γ).symm.trans ((adLie k N γ p).trans (parabolicCoord k N γ))) :
    (ParabolicIndex N γ → k) →ₗ[k] (ParabolicIndex N γ → k))
def parabolicBlockPair (e' : (Σ j, m' j) ≃ Fin N) (γ : Fin N → ℕ) (s : ParabolicIndex N γ) : Lex (β' × β') :=
  toLex (blk e' s.1.1, blk e' s.1.2)
section DetAd
variable {e' : (Σ j, m' j) ≃ Fin N} {γ : Fin N → ℕ}
  (hγ : ∀ x y, γ x < γ y ↔ blk e' x < blk e' y) (g : Levi k m') (p : blockUpper k N γ)
  (hp : (p : GL (Fin N) k) = leviEmb k e' g)
end DetAd
section Main
end Main
end GlobalTheory.CompanionTheory.JacBridge


