-- Prove2me | solution 1 for Nikodym.Scaffold.no_collision
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:01:28.602701+00:00
-- url     : https://prove2.me/submissions/068b6936-55b7-4e54-a5bd-f620aaf22f5a

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Theorems.hex_c3.hex_e0.Thm_Nikodym_Scaffold_pt_castSucc
import Theorems.hex_59.hex_b5.Thm_Nikodym_Scaffold_pt_last
import Theorems.hex_d8.hex_b1.Thm_Nikodym_Scaffold_dir_castSucc
import Theorems.hex_06.hex_04.Thm_Nikodym_Scaffold_dir_last
import Theorems.hex_b9.hex_83.Thm_Nikodym_Scaffold_ptFamily_castSucc
import Theorems.hex_12.hex_2b.Thm_Nikodym_Scaffold_ptFamily_last
import Theorems.hex_4d.hex_63.Thm_Nikodym_Scaffold_injOn_A
import Theorems.hex_02.hex_0e.Thm_Nikodym_Scaffold_eq_zero_of_map_eq_zero_of_small
import Theorems.hex_1b.hex_ae.Thm_Nikodym_Scaffold_base_sub_base_eq
import Theorems.hex_cd.hex_7d.Thm_Nikodym_Scaffold_abs_mul_sub_prefixSum_le
import Theorems.hex_80.hex_80.Thm_Nikodym_Scaffold_digit_eq_of_trace_eq_zero
import Theorems.hex_be.hex_7e.Thm_Nikodym_Params_D_one
import Theorems.hex_bf.hex_02.Thm_Nikodym_Params_D_zero
import Theorems.hex_03.hex_3d.Thm_Nikodym_Scaffold_D_cons_succ
import Theorems.hex_cd.hex_fc.Thm_Nikodym_Scaffold_D_cons_zero
import Theorems.hex_06.hex_34.Thm_Nikodym_Scaffold_D_zero
import Theorems.hex_93.hex_d9.Thm_Nikodym_Scaffold_box_sub
import Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
import Theorems.hex_88.hex_a6.Thm_Nikodym_Scaffold_radix_apply
import Theorems.hex_43.hex_8a.Thm_Nikodym_Scaffold_trace_sub
attribute [local simp] Nikodym.Params.D_one
attribute [local simp] Nikodym.Params.D_zero
attribute [local simp] Nikodym.Scaffold.D_cons_succ
attribute [local simp] Nikodym.Scaffold.D_cons_zero
attribute [local simp] Nikodym.Scaffold.D_zero
attribute [local simp] Nikodym.Scaffold.coe_boxFinset
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.mem_boxFinset
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff
attribute [local simp] Nikodym.Scaffold.radix_apply


attribute [local simp] Nikodym.Scaffold.pt_castSucc
attribute [local simp] Nikodym.Scaffold.pt_last
attribute [local simp] Nikodym.Scaffold.dir_castSucc
attribute [local simp] Nikodym.Scaffold.dir_last
attribute [local simp] Nikodym.Scaffold.ptFamily_castSucc
attribute [local simp] Nikodym.Scaffold.ptFamily_last

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (S : Scaffold b σ φ K₀ K₁) (hn : Fintype.card ι = n) (hn1 : 1 ≤ n)
    (hqF : Fintype.card F = q) (hq1 : 1 ≤ q) (hρ : ρ = 1 / (100 * (k + 1) * Real.sqrt n))
    (hγ : γ = 1 / 10) {s : ℤ} {A : Finset R} (hA : A ⊆ S.boxFinset (γ * Params.M n q))
    (hAs : ∀ a ∈ A, trace σ a = s) {B : Finset (Fin k → R)} (hB : B ⊆ digitSpace S n q k ρ)
    (hBc : ∀ w ∈ B, ∀ w' ∈ B, color σ n q k w = color σ n q k w')
    {a a' w w' : Fin k → R} (ha : a ∈ Fintype.piFinset fun _ ↦ A) (hw : w ∈ B)
    (ha' : a' ∈ Fintype.piFinset fun _ ↦ A) (hw' : w' ∈ B) (μ : F)
    (hcol : pt φ n q k a' w' = pt φ n q k a w + μ • dir φ w) : a' = a ∧ w' = w := by
  rw [Fintype.mem_piFinset] at ha ha'
  -- the last coordinate determines `μ`
  have hlast := congrFun hcol (Fin.last k)
  simp only [Pi.add_apply, Pi.smul_apply, pt_last, dir_last, smul_eq_mul, mul_one] at hlast
  have hμ : μ = φ (base n q k w') - φ (base n q k w) := by rw [hlast]; ring
  -- the first `k` coordinates
  have hcoord : ∀ i : Fin k, φ (a' i) = φ (a i) + μ * φ (w i) := fun i ↦ by
    have := congrFun hcol (Fin.castSucc i)
    simpa only [Pi.add_apply, Pi.smul_apply, pt_castSucc, dir_castSucc, smul_eq_mul] using this
  by_cases hww : w' = w
  · subst hww
    have hμ0 : μ = 0 := by rw [hμ, sub_self]
    refine ⟨funext fun i ↦ ?_, rfl⟩
    have := hcoord i
    rw [hμ0, zero_mul, add_zero] at this
    exact S.injOn_A hn hn1 hqF hq1 hγ hA (ha' i) (ha i) this
  · exfalso
    classical
    -- the largest index where `w'` and `w` differ
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hww
    set Dset : Finset (Fin k) := Finset.univ.filter fun i ↦ w' i ≠ w i with hDset
    have hne : Dset.Nonempty := ⟨i₀, by simp [hDset, hi₀]⟩
    set i : Fin k := Dset.max' hne with hi
    have hi_mem : w' i ≠ w i := by
      have := Finset.max'_mem Dset hne
      simpa [hDset] using this
    have hgt : ∀ j, i < j → w' j = w j := fun j hj ↦ by
      by_contra hj'
      have hjD : j ∈ Dset := by simp [hDset, hj']
      exact absurd (Finset.le_max' Dset j hjD) (not_le.mpr hj)
    -- `t = b(w') - b(w) = yᵢ(w') - yᵢ(w)` and `μ = φ t`
    set t : R := prefixSum n q k w' i - prefixSum n q k w i with ht
    have hbt : base n q k w' - base n q k w = t := base_sub_base_eq w w' i hgt
    have hμt : μ = φ t := by rw [hμ, ← map_sub, hbt]
    -- `δ = a'ᵢ - aᵢ - wᵢ t` lies in the kernel of `φ` and in a small box
    have hδ0 : φ (a' i - a i - w i * t) = 0 := by
      rw [map_sub, map_sub, map_mul, hcoord i, hμt]
      ring
    have hδ : ∀ ε, |σ ε (a' i - a i - w i * t)| ≤
        2 * γ * Params.M n q + 2 * ρ ^ 2 * (k + 1) * Params.M n q := fun ε ↦ by
      have h1 : ∀ ε, |σ ε (a' i - a i)| ≤ γ * Params.M n q + γ * Params.M n q :=
        box_sub (S.mem_boxFinset.mp (hA (ha' i))) (S.mem_boxFinset.mp (hA (ha i)))
      have h2 : ∀ ε, |σ ε (w i * t)| ≤ 2 * ρ ^ 2 * (k + 1) * Params.M n q := fun ε ↦
        abs_mul_sub_prefixSum_le S hn1 hq1 hρ (hB hw) (hB hw') i ε
      have := box_sub h1 h2 ε
      linarith
    have heq : a' i - a i = w i * t :=
      sub_eq_zero.mp (S.eq_zero_of_map_eq_zero_of_small hn hn1 hqF hq1 hρ hγ hδ hδ0)
    -- the traces of `a'ᵢ` and `aᵢ` agree, so `trace (wᵢ t) = 0`
    have htr : trace σ (w i * t) = 0 := by
      rw [← heq, trace_sub, hAs _ (ha' i), hAs _ (ha i), sub_self]
    -- decoding gives `wᵢ = w'ᵢ`, a contradiction
    exact hi_mem
      (S.digit_eq_of_trace_eq_zero hn hn1 hq1 hρ (hB hw) (hB hw') (hBc w hw w' hw') i htr).symm
end Nikodym.Scaffold
