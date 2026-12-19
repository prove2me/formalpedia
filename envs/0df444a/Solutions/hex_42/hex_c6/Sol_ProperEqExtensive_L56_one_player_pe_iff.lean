-- Prove2me | solution 1 for ProperEqExtensive.L56.one_player_pe_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:42:20.492929+00:00
-- url     : https://prove2.me/submissions/1bdf502c-124a-4d28-a78e-6c4dbab6feee

import Mathlib
import Theorems.hex_2e.hex_43.Thm_ProperEqExtensive_theorem_4_2
import Theorems.hex_dd.hex_c5.Thm_ProperEqExtensive_Sec21_seqPoly_bounds
import Theorems.hex_e8.hex_c0.Thm_ProperEqExtensive_Sec21_nfProperEqPoint_mem
import Theorems.hex_cb.hex_fc.Thm_ProperEqExtensive_Sec4_ustar_root_isGreatest
import Theorems.hex_0d.hex_c7.Thm_ProperEqExtensive_Sec4_ustar_attained
import Theorems.hex_0d.hex_c2.Thm_ProperEqExtensive_Sec4_seqProper_limit_support
import Theorems.hex_14.hex_6a.Thm_ProperEqExtensive_L41_lp4_feasible

namespace ProperEqExtensive.OPI

open ProperEqExtensive Filter Topology

lemma ustar_le_root (T : TFDP) (u : Fin T.m → ℝ) (σ : Fin T.m) : T.ustar u σ ≤ T.ustar u T.root := by
  obtain ⟨y, hy, -, hip, -⟩ := Sec4.ustar_attained T u σ
  rw [← hip]
  exact (Sec4.ustar_root_isGreatest T u).2 ⟨y, hy, rfl⟩

lemma uvec_const (Γ : EFG) (hΓ : Γ.n = 1) (i : Fin Γ.n) (z x : Γ.Profile) :
    Γ.uvec i z = Γ.uvec i x := by
  have he : (Finset.univ.erase i : Finset (Fin Γ.n)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    apply (Finset.mem_erase.1 hj).1
    apply Fin.ext
    have := j.isLt; have := i.isLt; omega
  funext σ
  simp only [EFG.uvec, he, Finset.prod_empty]

theorem top_proper (Γ : EFG) (hΓ : Γ.n = 1) (xs : Γ.Profile)
    (hsup : ∀ i, xs i ∈ (Γ.T i).seqPoly ∧ ∀ σ, (Γ.T i).ustar (Γ.uvec i xs) σ <
      (Γ.T i).ustar (Γ.uvec i xs) (Γ.T i).root → xs i σ = 0) : Γ.IsNFProperEqPoint xs := by
  set x := xs with hxdef
  have hu : ∀ i (z : Γ.Profile), Γ.uvec i z = Γ.uvec i x := fun i z => uvec_const Γ hΓ i z x
  apply ((theorem_4_2).2 Γ xs).1
  set η : ℕ → ℝ := fun t => (1 / 2) * (1 / ((t : ℝ) + 1)) with hη
  have hη0 : ∀ t, 0 < η t := fun t => by simp only [hη]; positivity
  have hη1 : ∀ t, η t ≤ 1 / 2 := fun t => by
    simp only [hη]
    have : 1 / ((t : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    linarith
  have hηlim : Tendsto η atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
    simpa [hη] using this
  have hy : ∀ t i, ∃ y, (Γ.T i).IsSeqProperBRFloor (Γ.uvec i x) (η t) y := fun t i =>
    L41.lp4_feasible (Γ.T i) (Γ.uvec i x) (η t) (hη0 t) (by linarith [hη1 t])
  choose y hyspec using hy
  refine ⟨fun t i σ => (1 - η t) * xs i σ + η t * y t i σ, η, hη0, hηlim, ?_, ?_⟩
  · rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro σ
    have hyb : ∀ t, 0 ≤ y t i σ ∧ y t i σ ≤ 1 :=
      fun t => (Sec21.seqPoly_bounds _ _ (hyspec t i).1).1 σ
    have h1 : Tendsto (fun t => (1 - η t) * xs i σ) atTop (𝓝 ((1 - 0) * xs i σ)) :=
      ((tendsto_const_nhds.sub hηlim).mul tendsto_const_nhds)
    have h2 : Tendsto (fun t => η t * y t i σ) atTop (𝓝 0) := by
      apply squeeze_zero (fun t => mul_nonneg (hη0 t).le (hyb t).1)
        (fun t => mul_le_of_le_one_right (hη0 t).le (hyb t).2) hηlim
    simpa using h1.add h2
  · intro t i
    rw [hu]
    have hxsm : xs i ∈ (Γ.T i).seqPoly := (hsup i).1
    have hym := (hyspec t i).1
    have hyp : ∀ σ, 0 < y t i σ := fun σ =>
      lt_of_lt_of_le (pow_pos (div_pos (hη0 t) two_pos) _) ((hyspec t i).2.1 σ)
    have hxs0 : ∀ σ, 0 ≤ xs i σ := fun σ => (hxsm.2.2 σ)
    refine ⟨⟨?_, fun j => ?_, fun σ => ?_⟩, fun σ => ?_, fun σ σ' hlt => ?_⟩
    · show (1 - η t) * xs i (Γ.T i).root + η t * y t i (Γ.T i).root = 1
      rw [hxsm.1, hym.1]; ring
    · show (1 - η t) * xs i _ + η t * y t i _ = ∑ σ ∈ _, ((1 - η t) * xs i σ + η t * y t i σ)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hxsm.2.1 j, ← hym.2.1 j]
    · have := hη1 t
      have := hxs0 σ; have := hym.2.2 σ; have := hη0 t
      show 0 ≤ (1 - η t) * xs i σ + η t * y t i σ
      exact add_nonneg (mul_nonneg (by linarith) (hxs0 σ)) (mul_nonneg (hη0 t).le (hym.2.2 σ))
    · have := hη1 t; have := hxs0 σ; have := hyp σ; have := hη0 t
      show 0 < (1 - η t) * xs i σ + η t * y t i σ
      have : 0 ≤ (1 - η t) * xs i σ := mul_nonneg (by linarith) (hxs0 σ)
      nlinarith
    · show (1 - η t) * xs i σ + η t * y t i σ ≤ η t * ((1 - η t) * xs i σ' + η t * y t i σ')
      have hσ0 : xs i σ = 0 := by
        apply (hsup i).2 σ
        have := ustar_le_root (Γ.T i) (Γ.uvec i x) σ'
        linarith
      rw [hσ0, mul_zero, zero_add]
      have hr := (hyspec t i).2.2 σ σ' hlt
      have := hη1 t; have := hη0 t
      have : 0 ≤ (1 - η t) * xs i σ' := mul_nonneg (by linarith) (hxs0 σ')
      nlinarith

theorem main (Γ : EFG) (hΓ : Γ.n = 1) (x : Γ.Profile) :
    Γ.IsNFProperEqPoint x ↔ ∀ i, x i ∈ (Γ.T i).seqPoly ∧
      ∀ σ, (Γ.T i).ustar (Γ.uvec i x) σ < (Γ.T i).ustar (Γ.uvec i x) (Γ.T i).root → x i σ = 0 := by
  refine ⟨fun h i => ⟨Sec21.nfProperEqPoint_mem Γ x h i, ?_⟩, top_proper Γ hΓ x⟩
  obtain ⟨xt, εt, hε0, hεlim, hxlim, hxt⟩ := ((theorem_4_2).2 Γ x).2 h
  have hu : ∀ t, Γ.uvec i (xt t) = Γ.uvec i x := fun t => uvec_const Γ hΓ i _ _
  have hBR : ∀ t, (Γ.T i).IsSeqProperBR (Γ.uvec i x) (εt t) (xt t i) := fun t => by
    have := hxt t i; rwa [hu t] at this
  exact Sec4.seqProper_limit_support (Γ.T i) (Γ.uvec i x) (fun t => xt t i) εt hεlim hBR (x i)
    ((continuous_apply i).tendsto x |>.comp hxlim)

end ProperEqExtensive.OPI

open ProperEqExtensive in
theorem solution (Γ : EFG) (hΓ : Γ.n = 1) (x : Γ.Profile) :
    Γ.IsNFProperEqPoint x ↔ ∀ i, x i ∈ (Γ.T i).seqPoly ∧
      ∀ σ, (Γ.T i).ustar (Γ.uvec i x) σ < (Γ.T i).ustar (Γ.uvec i x) (Γ.T i).root → x i σ = 0 :=
  ProperEqExtensive.OPI.main Γ hΓ x
