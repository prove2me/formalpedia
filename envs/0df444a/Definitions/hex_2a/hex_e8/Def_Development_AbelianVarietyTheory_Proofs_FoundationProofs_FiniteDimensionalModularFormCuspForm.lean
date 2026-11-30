-- Prove2me | Definitions.hex_2a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalModularFormCuspForm
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalModularFormCuspForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:58.907565+00:00
-- url     : https://prove2.me/theorems/2ae8b7f4-003c-5ff2-8695-aba531649965
-- title:
--   Finite Dimensional Modular Form Cusp Form
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Modular Form Cusp Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteDimensionalModularFormCuspForm.lean

import Mathlib
import Definitions.hex_52.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EtaSixProductDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Manifold
noncomputable section
namespace GlobalTheory.HeckeFamilyMatrices.FinDim
open Asymptotics Filter Topology Function
def coeffMap {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (k : ℤ)
    (m : ℕ) : ModularForm Γ k →ₗ[ℂ] (Fin m → ℂ) where
  toFun f n := (qExpansion h f).coeff n
  map_add' f g := by
    funext n
    simp only [Pi.add_apply]
    rw [ModularForm.coe_add, ModularForm.qExpansion_add hh hΓ f g, map_add]
  map_smul' c f := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [ModularForm.coe_smul, ModularForm.qExpansion_smul hh hΓ c f, PowerSeries.coeff_smul, smul_eq_mul]
end GlobalTheory.HeckeFamilyMatrices.FinDim


