-- Prove2me | solution 1 for GlobalTheory.DetEqv.OpenPart.descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:11:07.899665+00:00
-- url     : https://prove2.me/submissions/94ff51ae-8a30-47ce-835a-6b467cfffd59

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSBEventuallySliceEq
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalUnique
import Theorems.hex_eb.hex_83.Thm_GlobalTheory_DetEqv_OpenPart_tens_apply
import Theorems.hex_97.hex_10.Thm_GlobalTheory_DetEqv_OpenPart_nonarchimedean_local_field_t2Space
import Theorems.hex_17.hex_0e.Thm_GlobalTheory_DetEqv_OpenPart_integrable_slice
import Theorems.hex_34.hex_1e.Thm_GlobalTheory_DetEqv_OpenPart_exists_SB_integral_one
import Theorems.hex_bb.hex_62.Thm_GlobalTheory_DetEqv_OpenPart_comp_vecMul_mem_SB
import Theorems.hex_23.hex_7d.Thm_GlobalTheory_DetEqv_OpenPart_integral_comp_vecMul
import Theorems.hex_74.hex_51.Thm_GlobalTheory_DetEqv_Transl_map_eq_zero_of_fiber_integral
import Theorems.hex_b1.hex_03.Thm_GlobalTheory_DetEqv_fibre_integral_mem_SB
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SmGL_absPow_neg
import Theorems.hex_60.hex_be.Thm_P2M_GlobalTheory_SplitWeil_nabs_pos__162ed63212bf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.OpenPart
open Set Filter Topology Matrix MeasureTheory GlobalTheory.SplitWeil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.DetEqv.OpenPart
theorem _root_.solution {n : ℕ} (hV : VanishAt k n) {Y : Type} [TopologicalSpace Y] {m : ℕ} (hnm : n < m)
    (μ : kˣ →* ℂˣ) (hμ : ∀ t : ℝ, μ ≠ GlobalTheory.SmGL.absPow k (t : ℂ))
    (L : SB ((Fin m → k) × (Y × Matrix (Fin n) (Fin m) k)) →ₗ[ℂ] ℂ)
    (hL : ∀ (c : Fin m → k) (g : GL (Fin m) k) (F F' : SB ((Fin m → k) × (Y × Matrix (Fin n) (Fin m) k))),
      (∀ u y R, (F' : (Fin m → k) × (Y × Matrix (Fin n) (Fin m) k) → ℂ) (u, y, R) =
        (F : (Fin m → k) × (Y × Matrix (Fin n) (Fin m) k) → ℂ)
          (c + u ᵥ* (g : Matrix (Fin m) (Fin m) k), y, R * (g : Matrix (Fin m) (Fin m) k))) →
      L F' = (μ (GeneralLinearGroup.det g) : ℂ) * L F) : L = 0 := by
  borelize k
  haveI := nonarchimedean_local_field_t2Space k
  let ν : Measure k := Measure.addHaar
  obtain ⟨χ, hχ⟩ := exists_SB_integral_one ν m
  have key : ∀ (F : SB ((Fin m → k) × (Y × Matrix (Fin n) (Fin m) k)))
      (G : SB (Y × Matrix (Fin n) (Fin m) k)),
      (∀ z, ∫ u, (F : (Fin m → k) × (Y × Matrix (Fin n) (Fin m) k) → ℂ) (u, z)
        ∂(Measure.pi fun _ : Fin m => ν) = (G : Y × Matrix (Fin n) (Fin m) k → ℂ) z) →
      L F = L (tens χ G) := by
    intro F G h
    rw [← sub_eq_zero, ← map_sub]
    refine GlobalTheory.DetEqv.Transl.map_eq_zero_of_fiber_integral k ν _ m L ?_ _ fun z => ?_
    · intro c Φ Φ' hΦ
      have := hL c 1 Φ Φ' fun u y R => by
        rw [hΦ, Units.val_one, vecMul_one, Matrix.mul_one, add_comm]
      simpa using this
    · have := integral_sub (integrable_slice ν F z) (integrable_slice ν (tens χ G) z)
      simp only [Submodule.coe_sub, Pi.sub_apply]
      rw [this, h]
      simp only [tens_apply]
      rw [integral_mul_const, hχ, one_mul, sub_self]
  have h0 : L ∘ₗ tens χ = 0 := by
    refine hV Y m hnm (μ * GlobalTheory.SmGL.absPow k 1) (fun t ht => hμ (t - 1) ?_) _ fun g G G' hG => ?_
    · rw [Complex.ofReal_sub, sub_eq_add_neg, GlobalTheory.SmGL.absPow_add, ← ht, Complex.ofReal_one,
        GlobalTheory.SmGL.absPow_neg, mul_inv_cancel_right]
    · have hN : (nabs k (GeneralLinearGroup.det g) : ℂ) ≠ 0 := by
        exact_mod_cast (GlobalTheory.SmGL.nabs_pos' k _).ne'
      have e1 := hL 0 g (tens χ G) (tens ⟨_, comp_vecMul_mem_SB χ g⟩ G') fun u y R => by
        rw [tens_apply, tens_apply, zero_add, hG]
      have e2 := key (tens ⟨_, comp_vecMul_mem_SB χ g⟩ G')
        (((nabs k (GeneralLinearGroup.det g) : ℂ))⁻¹ • G') fun z => by
          simp only [tens_apply]
          rw [integral_mul_const, integral_comp_vecMul, hχ, mul_one]
          rfl
      rw [e2, map_smul, map_smul, smul_eq_mul] at e1
      simp only [LinearMap.comp_apply, MonoidHom.mul_apply, Units.val_mul, GlobalTheory.SmGL.val_absPow,
        Complex.cpow_one]
      rw [mul_right_comm, ← e1]
      field_simp
  ext F
  rw [key F ⟨_, fibre_integral_mem_SB k ν _ m F F.2⟩ fun z => rfl]
  exact LinearMap.congr_fun h0 _
end GlobalTheory.DetEqv.OpenPart
