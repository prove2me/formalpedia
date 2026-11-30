-- Prove2me | solution 1 for GlobalTheory.NormDl.dv_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:39:41.993101+00:00
-- url     : https://prove2.me/submissions/a5520b3f-0537-458f-9913-d51c06dadc20

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
import Theorems.hex_2a.hex_70.Thm_GlobalTheory_NormDl_tr_subHom
import Theorems.hex_d8.hex_26.Thm_GlobalTheory_NormDl_subHom_period
import Theorems.hex_d9.hex_0e.Thm_GlobalTheory_NormDl_theta_subHom
import Theorems.hex_b3.hex_bc.Thm_GlobalTheory_NormDl_dv_subHom
import Theorems.hex_ae.hex_da.Thm_GlobalTheory_NormDl_prim_subHom
import Theorems.hex_32.hex_76.Thm_GlobalTheory_NormDl_prim_prod
import Theorems.hex_6c.hex_0e.Thm_GlobalTheory_NormDl_prim_ne_zero
import Theorems.hex_bc.hex_c9.Thm_GlobalTheory_NormDl_wron_prod
import Theorems.hex_a8.hex_79.Thm_GlobalTheory_NormDl_tr_norm
import Theorems.hex_c3.hex_8b.Thm_GlobalTheory_NormDl_dv_mean
import Theorems.hex_1a.hex_5e.Thm_GlobalTheory_ThAdd_Dv_mul
import Theorems.hex_93.hex_3a.Thm_GlobalTheory_ThAdd_Ig_mul
import Theorems.hex_28.hex_0d.Thm_GlobalTheory_ThAdd_prim_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
namespace GlobalTheory.NormDl
theorem _root_.solution {A : ValuationSubring Ω} {n : ℕ} (l : ℕ) [NeZero l] {φ a b : HahnSeries ℚ Ω}
    (ha : Prim A a) (hb : Prim A b) (tφ : subHom ε 1 1 φ = φ) (ta : subHom ε 1 1 a = a) (tb : subHom ε 1 1 b = b)
    (hE : Dv A l n (φ * a * b - (theta 1 a * b - a * theta 1 b))) :
    Dv A l n (hq ε l φ * (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l a) * (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l b) -
      (theta 1 (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l a) * (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l b) -
        (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l a) * theta 1 (∏ j ∈ Finset.range l, subHom ε (j : ℕ) l b))) := by
  have a0 := prim_ne_zero ha
  have b0 := prim_ne_zero hb
  have tc : subHom ε 1 1 (a * b) = a * b := by rw [map_mul, ta, tb]
  have tθ : ∀ x : HahnSeries ℚ Ω, subHom ε 1 1 x = x → subHom ε 1 1 (theta 1 x) = theta 1 x := fun x hx => by
    have := theta_subHom ε 1 1 x
    rw [hx] at this
    simpa using this.symm
  set E := φ * a * b - (theta 1 a * b - a * theta 1 b) with hEdef
  have tE : subHom ε 1 1 E = E := by
    simp only [hEdef, map_sub, map_mul, tφ, ta, tb, tθ a ta, tθ b tb]
  obtain ⟨m, hm⟩ : ∃ m, l = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne l)
  set R := ∏ i ∈ Finset.range m, subHom ε ((i + 1 : ℕ) : ℚ) l (a * b) with hR
  have hN : ∏ i ∈ Finset.range l, subHom ε (i : ℕ) l (a * b) = R * subHom ε 0 l (a * b) := by
    have : Finset.range l = Finset.range (m + 1) := by rw [hm]
    rw [this, Finset.prod_range_succ', Nat.cast_zero]
  have iR : Ig A R := (prim_prod _ fun i => prim_subHom ε _ l (prim_mul ha hb)).1
  have tR : subHom ε l 1 R = R := by
    rw [hR, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [tr_subHom, subHom_period ε _ l tc]
  have hw := dv_mean ε l ((dv_subHom ε 0 l hE).mul iR)
    (by rw [map_mul, tR, tr_subHom, subHom_period ε _ l tE])
  convert hw using 1
  rw [wron_prod l (U := fun j : ℕ => subHom ε (j : ℕ) l a) (V := fun j : ℕ => subHom ε (j : ℕ) l b)
    (fun i => (map_ne_zero _).2 a0) (fun i => (map_ne_zero _).2 b0), mul_assoc (hq ε l φ), ← Finset.prod_mul_distrib]
  simp only [← map_mul]
  have hhq : hq ε l φ = ∑ j ∈ Finset.range l, HahnSeries.C ((l : Ω)⁻¹) * subHom ε (j : ℕ) l φ := by
    rw [← Finset.mul_sum, HahnSeries.C_mul_eq_smul]; rfl
  rw [hhq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← tr_norm ε l (mul_ne_zero a0 b0) tc j, hN, theta_subHom, theta_subHom]
  simp only [map_mul, tr_subHom, zero_add, hEdef, map_sub]
  have h1 : subHom ε (j : ℕ) l a ≠ 0 := (map_ne_zero _).2 a0
  have h2 : subHom ε (j : ℕ) l b ≠ 0 := (map_ne_zero _).2 b0
  field_simp
end GlobalTheory.NormDl
