-- Prove2me | Definitions.hex_3a.hex_92.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MemImgLatIff
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MemImgLatIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:20:07.496023+00:00
-- url     : https://prove2.me/theorems/3a929fd6-c3e2-4d3c-9b77-0c4dfcd2f7f8
-- title:
--   Mem Img Lat Iff
-- statement:
--   Definitions and structural lemmas for Mem Img Lat Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/MemImgLatIff.lean

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
namespace Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.L2.Th1.H
variable {ι : Type} [Fintype ι] {V V₁ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁]
structure Copies (e : V ≃ₗ[ℂ] (ι → V₁)) (H : Sesq V) (H₁ : Sesq V₁) (α : V → ℂ) (α₁ : V₁ → ℂ)
    (Λ : AddSubgroup V) (Λ₁ : AddSubgroup V₁) (δ Ae : V ≃ₗ[ℂ] V) (δ₁ Ae₁ : V₁ ≃ₗ[ℂ] V₁) : Prop where
  form : ∀ x y, H x y = ∑ i, H₁ (e x i) (e y i)
  char : ∀ x ∈ Λ, α x = ∏ i, α₁ (e x i)
  lat : ∀ x, x ∈ Λ ↔ ∀ i, e x i ∈ Λ₁
  map : ∀ x i, e (δ x) i = δ₁ (e x i)
  cay : ∀ x i, e (Ae x) i = Ae₁ (e x i)
variable {e : V ≃ₗ[ℂ] (ι → V₁)} {H : Sesq V} {H₁ : Sesq V₁} {α : V → ℂ} {α₁ : V₁ → ℂ}
  {Λ : AddSubgroup V} {Λ₁ : AddSubgroup V₁} {δ Ae : V ≃ₗ[ℂ] V} {δ₁ Ae₁ : V₁ ≃ₗ[ℂ] V₁}
def prodReps (e : V ≃ₗ[ℂ] (ι → V₁)) (S₁ : Finset V₁) : Finset V :=
  (Fintype.piFinset fun _ : ι => S₁).image e.symm
end Formalism.L2.PairingIndexBounds.Eq.J


