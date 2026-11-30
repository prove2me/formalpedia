-- Prove2me | solution 1 for LevelTowerAlt.proj_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:25:55.547192+00:00
-- url     : https://prove2.me/submissions/4fc755e9-fb73-4f15-8386-e1b718585012

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_72.hex_0a.Thm_P2M_LevelTowerAlt_emb_uniq__0ca2cfa9a935
import Theorems.hex_7b.hex_99.Thm_LevelTowerAlt_coef_conj
import Theorems.hex_96.hex_d5.Thm_LevelTowerAlt_dec_spec
import Theorems.hex_c7.hex_22.Thm_LevelTowerAlt_sum_coef
import Theorems.hex_c6.hex_fb.Thm_LevelTowerAlt_proj_apply
import Theorems.hex_7e.hex_2e.Thm_LevelTowerAlt_ip_sum_right
import Theorems.hex_6c.hex_20.Thm_LevelTowerAlt_ip_sum_left
import Theorems.hex_55.hex_2f.Thm_LevelTowerAlt_ip_zero_left
import Theorems.hex_df.hex_36.Thm_LevelTowerAlt_eq_zero_of_re
import Theorems.hex_8e.hex_f8.Thm_LevelTowerAlt_real_indep
import Theorems.hex_87.hex_04.Thm_LevelTowerAlt_gram_conj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
namespace LevelTowerAlt
section Emb
variable {E : Type} [Field E] [NumberField E]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable (ρ : 𝓞 E →+* Module.End ℂ W)
variable {ρ}
variable (ρ)
end Emb
section Riem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
private theorem coef_ne_lemma {u t : 𝓞 E →+* ℂ} (h : u ≠ t) :
    ∑ j, coef j u * t (RingOfIntegers.basis E j) = 0 := by
  classical
  have h0 := emb_uniq₂ (W := ℂ) (w := fun u => ∑ j, coef j u * t (RingOfIntegers.basis E j))
    (w' := fun u => if u = t then 1 else 0) (fun a => by
      have h1 := dec_spec (W := ℂ) (RingHom.toAddMonoidHom t) a
      simp only [smul_eq_mul] at h1
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact h1.symm) u
  simpa [h] using h0
private theorem ker_conj_lemma_2 {I : Submodule (𝓞 E) Λ} (hI : IsIsoSub R.form I) (s : 𝓞 E →+* ℂ) {r : ℕ}
    {v : Fin r → Λ} (hv : ∀ a, v a ∈ I) (c : Fin r → ℂ)
    (hc : ∑ a, c a • proj R.B s (R.P (v a)) = 0) :
    ∑ a, conj (c a) • proj R.B ((starRingEnd ℂ).comp s) (R.P (v a)) = 0 := by
  apply eq_zero_of_re R
  have hG : ∀ a b, R.ip (proj R.B ((starRingEnd ℂ).comp s) (R.P (v a)))
      (proj R.B ((starRingEnd ℂ).comp s) (R.P (v b))) =
      conj (R.ip (proj R.B s (R.P (v a))) (proj R.B s (R.P (v b)))) :=
    fun a b => gram_conj R hI s (hv a) (hv b)
  have h1 : conj (R.ip (∑ a, c a • proj R.B s (R.P (v a))) (∑ a, c a • proj R.B s (R.P (v a)))) = 0 := by
    rw [hc, ip_zero_left, map_zero]
  simp only [ip_sum_left, ip_sum_right, ip_smul_left, ip_smul_right, map_sum, map_mul,
    Complex.conj_conj] at h1
  simp only [ip_sum_left, ip_sum_right, ip_smul_left, ip_smul_right, hG, Complex.conj_conj]
  rw [h1, Complex.zero_re]
end Riem
end LevelTowerAlt
end
end

set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution {I : Submodule (𝓞 E) Λ} (hI : IsIsoSub R.form I) (s : 𝓞 E →+* ℂ) {r : ℕ} {v : Fin r → Λ}
    (hv : ∀ a, v a ∈ I) (hli : LinearIndependent (𝓞 E) v) :
    LinearIndependent ℂ fun a => proj R.B s (R.P (v a)) := by
  classical
  have hZ : LinearIndependent ℤ
      (fun p : Module.Free.ChooseBasisIndex ℤ (𝓞 E) × Fin r => RingOfIntegers.basis E p.1 • v p.2) :=
    linearIndependent_smul (RingOfIntegers.basis E).linearIndependent hli
  have hRl := real_indep R hZ
  have key : ∀ γ : Fin r → (𝓞 E →+* ℂ) → ℂ, (∀ a t, γ a ((starRingEnd ℂ).comp t) = conj (γ a t)) →
      ∑ a, ∑ t, γ a t • proj R.B t (R.P (v a)) = 0 → ∀ a t, γ a t = 0 := by
    intro γ hγ h0
    let x : Fin r → Module.Free.ChooseBasisIndex ℤ (𝓞 E) → ℂ := fun a j => ∑ t, γ a t * coef j t
    have hxreal : ∀ a j, conj (x a j) = x a j := by
      intro a j
      simp only [x, map_sum, map_mul]
      exact Fintype.sum_equiv (cjEquiv E) _ _ (fun t => by simp [cjEquiv, hγ, coef_conj])
    have hop : ∀ a (y : Fin g → ℂ), ∑ t, γ a t • proj R.B t y =
        ∑ j, x a j • R.B (RingOfIntegers.basis E j) y := by
      intro a y
      simp only [x, proj_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    have hsum : ∑ p : Module.Free.ChooseBasisIndex ℤ (𝓞 E) × Fin r,
        (x p.2 p.1).re • R.P (RingOfIntegers.basis E p.1 • v p.2) = 0 := by
      rw [← h0, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hop]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [R.act]
      have hx : x a j = ((x a j).re : ℂ) := (Complex.conj_eq_iff_re.mp (hxreal a j)).symm
      conv_rhs => rw [hx]
      rw [Complex.coe_smul]
    have hre : ∀ a j, (x a j).re = 0 := fun a j => Fintype.linearIndependent_iff.mp hRl _ hsum (j, a)
    have hx0 : ∀ a j, x a j = 0 := fun a j => by
      rw [← Complex.conj_eq_iff_re.mp (hxreal a j), hre, Complex.ofReal_zero]
    intro a t
    calc γ a t = ∑ u, γ a u * (if u = t then 1 else 0) := by simp
      _ = ∑ u, γ a u * ∑ j, coef j u * t (RingOfIntegers.basis E j) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u = t
          · subst hu
            rw [if_pos rfl, sum_coef]
          · rw [if_neg hu, coef_ne_lemma hu]
      _ = ∑ j, x a j * t (RingOfIntegers.basis E j) := by
          simp only [x, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => by ring
      _ = 0 := by simp [hx0]
  have main : ∀ c : Fin r → ℂ, ∑ a, c a • proj R.B s (R.P (v a)) = 0 →
      ∀ a, c a + (if s = (starRingEnd ℂ).comp s then conj (c a) else 0) = 0 := by
    intro c hc a
    have hc' := ker_conj_lemma_2 R hI s hv c hc
    let γ : Fin r → (𝓞 E →+* ℂ) → ℂ := fun a t =>
      (if t = s then c a else 0) + (if t = (starRingEnd ℂ).comp s then conj (c a) else 0)
    have hγ : ∀ a t, γ a ((starRingEnd ℂ).comp t) = conj (γ a t) := by
      intro a t
      have e1 : ((starRingEnd ℂ).comp t = s) ↔ (t = (starRingEnd ℂ).comp s) :=
        ⟨fun h => by rw [← h, cj_cj], fun h => by rw [h, cj_cj]⟩
      have e2 : ((starRingEnd ℂ).comp t = (starRingEnd ℂ).comp s) ↔ (t = s) :=
        ⟨fun h => by rw [← cj_cj t, h, cj_cj], fun h => by rw [h]⟩
      simp only [γ]
      rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl, map_add, apply_ite (starRingEnd ℂ),
        apply_ite (starRingEnd ℂ), map_zero, Complex.conj_conj, add_comm]
    have hzero : ∑ a, ∑ t, γ a t • proj R.B t (R.P (v a)) = 0 := by
      simp only [γ, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [hc, hc', add_zero]
    have h3 := key γ hγ hzero a s
    simpa [γ] using h3
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h1 := main c hc a
  have h2 : Complex.I * c a + (if s = (starRingEnd ℂ).comp s then conj (Complex.I * c a) else 0) = 0 :=
    main (fun a => Complex.I * c a) (by
      simp only [mul_smul]
      rw [← Finset.smul_sum, hc, smul_zero]) a
  by_cases hs : s = (starRingEnd ℂ).comp s
  · rw [if_pos hs] at h1 h2
    rw [map_mul, Complex.conj_I] at h2
    have h4 : (2 : ℂ) * Complex.I * c a = 0 := by linear_combination Complex.I * h1 + h2
    simpa [Complex.I_ne_zero] using h4
  · rw [if_neg hs, add_zero] at h1
    exact h1
end LevelTowerAlt
