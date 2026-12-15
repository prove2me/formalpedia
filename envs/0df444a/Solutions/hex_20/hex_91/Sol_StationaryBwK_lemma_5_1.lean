-- Prove2me | solution 1 for StationaryBwK.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:57:14.109086+00:00
-- url     : https://prove2.me/submissions/bd11c4d7-4962-43d9-b672-bd84848ef4db

import Mathlib
import Definitions.hex_f0.hex_41.Def_StationaryBwK_Benchmark
import Definitions.hex_9b.hex_4b.Def_StationaryBwK_Play
import Definitions.hex_38.hex_1a.Def_StationaryBwK_Model
import Definitions.hex_eb.hex_f2.Def_StationaryBwK_Regret

open MeasureTheory

namespace StationaryBwK

/-- the match term of `zProc` at round `t` -/
noncomputable def hTerm {Ω : Type*} {d K : ℕ} (ρ : ℝ) (I : ℕ → Ω → Option (Fin d))
    (c : ℕ → Fin d → Fin K → Ω → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ) (t : ℕ) (a : Fin K)
    (ω : Ω) : ℝ :=
  match I t ω with
  | none => 0
  | some i => (1 / ρ) * (c t i a ω - C t ω i a)

theorem aux_zProc_succ {Ω : Type*} {d K : ℕ} (ρ : ℝ) (R : ℕ → Ω → Fin K → ℝ)
    (C : ℕ → Ω → Fin d → Fin K → ℝ) (r : ℕ → Fin K → Ω → ℝ) (c : ℕ → Fin d → Fin K → Ω → ℝ)
    (I : ℕ → Ω → Option (Fin d)) (τ : ℕ) (a : Fin K) (ω : Ω) :
    zProc ρ R C r c I (τ+1) a ω = zProc ρ R C r c I τ a ω +
      ((R (τ+1) ω a - r (τ+1) a ω) + hTerm ρ I c C (τ+1) a ω) := by
  unfold zProc hTerm
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  abel

theorem aux_condExp_Icc {Ω : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m0) {f : Ω → ℝ} (hf : Integrable f μ)
    (h0 : ∀ ω, 0 ≤ f ω) (h1 : ∀ ω, f ω ≤ 1) :
    ∀ᵐ ω ∂μ, μ[f | m] ω ∈ Set.Icc (0:ℝ) 1 := by
  have a0 : 0 ≤ᵐ[μ] μ[f | m] := condExp_nonneg (Filter.Eventually.of_forall h0)
  have a1 : μ[f | m] ≤ᵐ[μ] μ[fun _ : Ω => (1:ℝ) | m] :=
    condExp_mono hf (integrable_const _) (Filter.Eventually.of_forall h1)
  have hc : μ[fun _ : Ω => (1:ℝ) | m] = fun _ => 1 := condExp_const (μ := μ) hm (1:ℝ)
  filter_upwards [a0, a1] with ω h0 h1
  rw [hc] at h1
  exact ⟨h0, h1⟩


theorem aux_match_eq {d : ℕ} (ρ : ℝ) (c C : Fin d → ℝ) (j : Option (Fin d)) :
    (match j with | none => 0 | some i => (1 / ρ) * (c i - C i)) =
      ∑ i : Fin d, (if j = some i then (1 / ρ) * (c i - C i) else 0) := by
  cases j with
  | none => simp
  | some k => simp [Finset.sum_ite_eq]

theorem aux_I_meas {Ω : Type*} {d K : ℕ} {m : MeasurableSpace Ω}
    (A : ℕ → Ω → Fin K) (I : ℕ → Ω → Option (Fin d)) (t : ℕ)
    (h : choiceSigma A I t ≤ m) (s : Set (Option (Fin d))) :
    MeasurableSet[m] (I t ⁻¹' s) := by
  apply h
  have h2 : MeasurableSpace.comap (I t) ⊤ ≤ choiceSigma A I t := le_sup_right
  exact h2 _ ⟨s, trivial, rfl⟩


section Ctx
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℋ : Filtration ℕ m0} {d K : ℕ} {T : ℕ} {B : ℝ} {a₀ : Fin K}
  {R : ℕ → Ω → Fin K → ℝ} {C : ℕ → Ω → Fin d → Fin K → ℝ}
  {A : ℕ → Ω → Fin K} {I : ℕ → Ω → Option (Fin d)}

theorem aux_R_int (hEnv : IsBwKEnvironment ℋ T a₀ R C) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) : Integrable (fun ω => R t ω a) μ := by
  obtain ⟨hR1, hC1, hR0, hC0, hRm, hCm⟩ := hEnv
  have hm : Measurable (fun ω => R t ω a) := (hRm t ht a).mono (ℋ.le t) le_rfl
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have := hR1 t ht ω a
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2]

theorem aux_C_int (hEnv : IsBwKEnvironment ℋ T a₀ R C) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (i : Fin d) (a : Fin K) : Integrable (fun ω => C t ω i a) μ := by
  obtain ⟨hR1, hC1, hR0, hC0, hRm, hCm⟩ := hEnv
  have hm : Measurable (fun ω => C t ω i a) := (hCm t ht i a).mono (ℋ.le t) le_rfl
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have := hC1 t ht ω i a
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2]

theorem aux_rCond_mem (hEnv : IsBwKEnvironment ℋ T a₀ R C) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) : ∀ᵐ ω ∂μ, rCond μ ℋ R t a ω ∈ Set.Icc (0:ℝ) 1 := by
  have h1 := hEnv.1
  exact aux_condExp_Icc (ℋ.le _) (aux_R_int hEnv ht a)
    (fun ω => (h1 t ht ω a).1) (fun ω => (h1 t ht ω a).2)

theorem aux_cCond_mem (hEnv : IsBwKEnvironment ℋ T a₀ R C) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (i : Fin d) (a : Fin K) : ∀ᵐ ω ∂μ, cCond μ ℋ C t i a ω ∈ Set.Icc (0:ℝ) 1 := by
  have h1 := hEnv.2.1
  exact aux_condExp_Icc (ℋ.le _) (aux_C_int hEnv ht i a)
    (fun ω => (h1 t ht ω i a).1) (fun ω => (h1 t ht ω i a).2)

theorem aux_H_condExp_term (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) (i : Fin d) :
    μ[({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) | ℋ (t - 1)] =ᵐ[μ] 0 := by
  have hFG : ℋ (t - 1) ≤ (ℋ (t - 1) ⊔ choiceSigma A I t) := le_sup_left
  have hGm : (ℋ (t - 1) ⊔ choiceSigma A I t) ≤ m0 := sup_le (ℋ.le _) ((hPl.1 t ht).trans (ℋ.le t))
  have hS : MeasurableSet[(ℋ (t - 1) ⊔ choiceSigma A I t)] {ω | I t ω = some i} :=
    (le_sup_right : choiceSigma A I t ≤ (ℋ (t - 1) ⊔ choiceSigma A I t)) _ (aux_I_meas A I t le_rfl {some i})
  have hcc_int : Integrable (cCond μ ℋ C t i a) μ := integrable_condExp
  have hC_int := aux_C_int (μ := μ) hEnv ht i a
  have hg_int : Integrable (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) μ :=
    (hcc_int.sub hC_int).const_mul _
  have h1 := condExp_indicator (m := (ℋ (t - 1) ⊔ choiceSigma A I t)) hg_int hS
  have hcc_G : μ[cCond μ ℋ C t i a | ℋ (t - 1) ⊔ choiceSigma A I t] = cCond μ ℋ C t i a :=
    condExp_of_stronglyMeasurable hGm (stronglyMeasurable_condExp.mono hFG) hcc_int
  have hCG : μ[fun ω => C t ω i a | ℋ (t - 1) ⊔ choiceSigma A I t] =ᵐ[μ] cCond μ ℋ C t i a := hPl.2.2 t ht i a
  have hsub : μ[cCond μ ℋ C t i a - fun ω => C t ω i a | ℋ (t - 1) ⊔ choiceSigma A I t]
      =ᵐ[μ] μ[cCond μ ℋ C t i a | ℋ (t - 1) ⊔ choiceSigma A I t] - μ[fun ω => C t ω i a | ℋ (t - 1) ⊔ choiceSigma A I t] := condExp_sub hcc_int hC_int _
  have hgeq : (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) =
      (1 / ρ) • (cCond μ ℋ C t i a - fun ω => C t ω i a) := by
    funext ω; simp [smul_eq_mul]
  have hsmul := condExp_smul (μ := μ) (1 / ρ) (cCond μ ℋ C t i a - fun ω => C t ω i a) (ℋ (t - 1) ⊔ choiceSigma A I t)
  have h2 : μ[fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a) | ℋ (t - 1) ⊔ choiceSigma A I t] =ᵐ[μ] 0 := by
    rw [hgeq]
    filter_upwards [hsmul, hsub, hCG] with ω e1 e2 e3
    rw [e1]
    simp only [Pi.smul_apply, Pi.sub_apply] at e2 ⊢
    rw [e2, hcc_G, e3]
    simp
  have h3 : μ[({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) | ℋ (t - 1) ⊔ choiceSigma A I t] =ᵐ[μ] 0 := by
    filter_upwards [h1, h2] with ω e1 e2
    rw [e1, Set.indicator_apply]
    split_ifs
    · exact e2
    · rfl
  have h4 := condExp_condExp_of_le (μ := μ) (f := ({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a))) hFG hGm
  have h5 : μ[μ[({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) | ℋ (t - 1) ⊔ choiceSigma A I t] | ℋ (t - 1)] =ᵐ[μ] μ[(0 : Ω → ℝ) | ℋ (t - 1)] :=
    condExp_congr_ae h3
  rw [condExp_zero] at h5
  exact h4.symm.trans h5



theorem aux_H_eq (I : ℕ → Ω → Option (Fin d)) (ρ : ℝ) (t : ℕ) (a : Fin K)
    (c : ℕ → Fin d → Fin K → Ω → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ) :
    (fun ω => hTerm ρ I c C t a ω) =
      ∑ i : Fin d, ({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (c t i a ω - C t ω i a)) := by
  funext ω
  rw [Finset.sum_apply]
  refine (aux_match_eq ρ (fun i => c t i a ω) (fun i => C t ω i a) (I t ω)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : I t ω = some i <;> simp [h, Set.indicator]

theorem aux_H_condExp (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) :
    μ[fun ω => hTerm ρ I (cCond μ ℋ C) C t a ω | ℋ (t - 1)] =ᵐ[μ] 0 := by
  rw [aux_H_eq I ρ t a (cCond μ ℋ C) C]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable (({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a))) μ := by
    intro i _
    exact (((integrable_condExp).sub (aux_C_int hEnv ht i a)).const_mul _).indicator
      ((ℋ.le t) _ (aux_I_meas A I t (hPl.1 t ht) {some i}))
  have h1 := condExp_finsetSum hint (ℋ (t - 1))
  have h2 : ∀ i : Fin d, μ[({ω | I t ω = some i}).indicator
        (fun ω => (1 / ρ) * (cCond μ ℋ C t i a ω - C t ω i a)) | ℋ (t - 1)] =ᵐ[μ] 0 :=
    fun i => aux_H_condExp_term hEnv hPl ρ ht a i
  filter_upwards [h1, ae_all_iff.2 h2] with ω e1 e2
  rw [e1, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => e2 i

theorem aux_H_int (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) :
    Integrable (fun ω => hTerm ρ I (cCond μ ℋ C) C t a ω) μ := by
  rw [aux_H_eq I ρ t a (cCond μ ℋ C) C]
  refine integrable_finsetSum' Finset.univ fun i _ => ?_
  exact (((integrable_condExp).sub (aux_C_int hEnv ht i a)).const_mul _).indicator
      ((ℋ.le t) _ (aux_I_meas A I t (hPl.1 t ht) {some i}))

theorem aux_H_sm (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) {t : ℕ} (ht : t ∈ Finset.Icc 1 T)
    (a : Fin K) :
    StronglyMeasurable[ℋ t] (fun ω => hTerm ρ I (cCond μ ℋ C) C t a ω) := by
  rw [aux_H_eq I ρ t a (cCond μ ℋ C) C]
  refine Finset.stronglyMeasurable_sum Finset.univ fun i _ => ?_
  refine StronglyMeasurable.indicator ?_ (aux_I_meas A I t (hPl.1 t ht) {some i})
  refine StronglyMeasurable.const_mul (StronglyMeasurable.sub ?_ ?_) _
  · exact stronglyMeasurable_condExp.mono (ℋ.mono (Nat.sub_le t 1))
  · exact (hEnv.2.2.2.2.2 t ht i a).stronglyMeasurable


theorem aux_z_sm (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) (a : Fin K) :
    ∀ τ, τ ≤ T → StronglyMeasurable[ℋ τ]
      (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I τ a ω) := by
  intro τ
  induction τ with
  | zero =>
    intro _
    have : (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I 0 a ω) = fun _ => 0 := by
      funext ω; simp [zProc]
    rw [this]; exact stronglyMeasurable_const
  | succ n ih =>
    intro hn
    have ht : n + 1 ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc]; omega
    have e : (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (n+1) a ω) =
        fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω +
          ((R (n+1) ω a - rCond μ ℋ R (n+1) a ω) + hTerm ρ I (cCond μ ℋ C) C (n+1) a ω) :=
      funext fun ω => aux_zProc_succ _ _ _ _ _ _ _ _ _
    rw [e]
    have h1 := (ih (by omega)).mono (ℋ.mono (Nat.le_succ n))
    have h2 : StronglyMeasurable[ℋ (n+1)] (fun ω => R (n+1) ω a) :=
      (hEnv.2.2.2.2.1 (n+1) ht a).stronglyMeasurable
    have h3 : StronglyMeasurable[ℋ (n+1)] (rCond μ ℋ R (n+1) a) :=
      stronglyMeasurable_condExp.mono (ℋ.mono (Nat.sub_le (n+1) 1))
    exact h1.add ((h2.sub h3).add (aux_H_sm hEnv hPl ρ ht a))

theorem aux_z_int (hEnv : IsBwKEnvironment ℋ T a₀ R C) (hPl : IsBwKPlayer μ ℋ T R C A I)
    (ρ : ℝ) (a : Fin K) :
    ∀ τ, τ ≤ T → Integrable (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I τ a ω) μ := by
  intro τ
  induction τ with
  | zero =>
    intro _
    have : (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I 0 a ω) = fun _ => 0 := by
      funext ω; simp [zProc]
    rw [this]; exact integrable_zero _ _ _
  | succ n ih =>
    intro hn
    have ht : n + 1 ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc]; omega
    have e : (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (n+1) a ω) =
        fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω +
          ((R (n+1) ω a - rCond μ ℋ R (n+1) a ω) + hTerm ρ I (cCond μ ℋ C) C (n+1) a ω) :=
      funext fun ω => aux_zProc_succ _ _ _ _ _ _ _ _ _
    rw [e]
    exact (ih (by omega)).add (((aux_R_int hEnv ht a).sub integrable_condExp).add
      (aux_H_int hEnv hPl ρ ht a))

theorem aux_inc_condExp (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) (a : Fin K) {n : ℕ} (ht : n + 1 ∈ Finset.Icc 1 T) :
    μ[fun ω => (R (n+1) ω a - rCond μ ℋ R (n+1) a ω) + hTerm ρ I (cCond μ ℋ C) C (n+1) a ω
      | ℋ n] =ᵐ[μ] 0 := by
  have i1 : Integrable (fun ω => R (n+1) ω a - rCond μ ℋ R (n+1) a ω) μ :=
    (aux_R_int hEnv ht a).sub integrable_condExp
  have i2 := aux_H_int hEnv hPl ρ ht a
  have s1 : μ[fun ω => (R (n+1) ω a - rCond μ ℋ R (n+1) a ω) + hTerm ρ I (cCond μ ℋ C) C (n+1) a ω
      | ℋ n] =ᵐ[μ] μ[fun ω => R (n+1) ω a - rCond μ ℋ R (n+1) a ω | ℋ n] +
        μ[fun ω => hTerm ρ I (cCond μ ℋ C) C (n+1) a ω | ℋ n] := condExp_add i1 i2 (ℋ n)
  have s2 : μ[fun ω => R (n+1) ω a - rCond μ ℋ R (n+1) a ω | ℋ n] =ᵐ[μ]
      μ[fun ω => R (n+1) ω a | ℋ n] - μ[rCond μ ℋ R (n+1) a | ℋ n] :=
    condExp_sub (aux_R_int hEnv ht a) integrable_condExp (ℋ n)
  have s3 : μ[rCond μ ℋ R (n+1) a | ℋ n] = rCond μ ℋ R (n+1) a :=
    condExp_of_stronglyMeasurable (ℋ.le n) stronglyMeasurable_condExp integrable_condExp
  have s5 : μ[fun ω => hTerm ρ I (cCond μ ℋ C) C (n+1) a ω | ℋ n] =ᵐ[μ] 0 :=
    aux_H_condExp hEnv hPl ρ ht a
  filter_upwards [s1, s2, s5] with ω e1 e2 e5
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e1 e2 e5 ⊢
  rw [e1, e2, e5]
  have s4 : μ[fun ω => R (n+1) ω a | ℋ n] = rCond μ ℋ R (n+1) a := rfl
  rw [s4, s3]
  simp


theorem aux_martingale_Z (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (ρ : ℝ) (a : Fin K) :
    Martingale (fun τ ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (min τ T) a ω) ℋ μ := by
  refine martingale_nat ?_ ?_ ?_
  · intro n
    exact (aux_z_sm hEnv hPl ρ a (min n T) (min_le_right _ _)).mono (ℋ.mono (min_le_left _ _))
  · intro n
    exact aux_z_int hEnv hPl ρ a (min n T) (min_le_right _ _)
  · intro n
    by_cases hn : n < T
    · have hmin1 : min (n+1) T = n+1 := by omega
      have hmin0 : min n T = n := by omega
      have ht : n + 1 ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc]; omega
      show (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (min n T) a ω) =ᵐ[μ]
        μ[fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (min (n+1) T) a ω | ℋ n]
      rw [hmin1, hmin0]
      have e : (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (n+1) a ω) =
          (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω) +
          (fun ω => (R (n+1) ω a - rCond μ ℋ R (n+1) a ω) +
            hTerm ρ I (cCond μ ℋ C) C (n+1) a ω) :=
        funext fun ω => aux_zProc_succ _ _ _ _ _ _ _ _ _
      rw [e]
      have hz_int := aux_z_int hEnv hPl ρ a n (by omega)
      have hinc_int : Integrable (fun ω => (R (n+1) ω a - rCond μ ℋ R (n+1) a ω) +
            hTerm ρ I (cCond μ ℋ C) C (n+1) a ω) μ :=
        ((aux_R_int hEnv ht a).sub integrable_condExp).add (aux_H_int hEnv hPl ρ ht a)
      have c1 := condExp_add hz_int hinc_int (ℋ n)
      have c2 : μ[fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω | ℋ n] =
          fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω :=
        condExp_of_stronglyMeasurable (ℋ.le n) (aux_z_sm hEnv hPl ρ a n (by omega)) hz_int
      have c3 := aux_inc_condExp hEnv hPl ρ a ht
      filter_upwards [c1, c3] with ω e1 e3
      rw [e1]
      simp only [Pi.add_apply, Pi.zero_apply] at e3 ⊢
      rw [c2, e3]
      simp
    · have hmin1 : min (n+1) T = T := by omega
      have hmin0 : min n T = T := by omega
      show (fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (min n T) a ω) =ᵐ[μ]
        μ[fun ω => zProc ρ R C (rCond μ ℋ R) (cCond μ ℋ C) I (min (n+1) T) a ω | ℋ n]
      rw [hmin1, hmin0]
      rw [condExp_of_stronglyMeasurable (ℋ.le n)
        ((aux_z_sm hEnv hPl ρ a T le_rfl).mono (ℋ.mono (by omega)))
        (aux_z_int hEnv hPl ρ a T le_rfl)]

theorem aux_inc_bound (hEnv : IsBwKEnvironment ℋ T a₀ R C) (ρ : ℝ) (hρ : 0 < ρ)
    (a : Fin K) {t : ℕ} (ht : t ∈ Finset.Icc 1 T) :
    ∀ᵐ ω ∂μ, |(R t ω a - rCond μ ℋ R t a ω) + hTerm ρ I (cCond μ ℋ C) C t a ω| ≤ 1 + 1 / ρ := by
  filter_upwards [aux_rCond_mem hEnv ht a, ae_all_iff.2 fun i => aux_cCond_mem hEnv ht i a]
    with ω hr hc
  have hR := hEnv.1 t ht ω a
  have h1 : |R t ω a - rCond μ ℋ R t a ω| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hR.1, hR.2, hr.1, hr.2]
  have h2 : |hTerm ρ I (cCond μ ℋ C) C t a ω| ≤ 1 / ρ := by
    unfold hTerm
    split
    · simp only [abs_zero]; positivity
    · rename_i i _
      have hC := hEnv.2.1 t ht ω i a
      have hci := hc i
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ρ)]
      have : |cCond μ ℋ C t i a ω - C t ω i a| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hC.1, hC.2, hci.1, hci.2]
      calc 1 / ρ * |cCond μ ℋ C t i a ω - C t ω i a| ≤ 1 / ρ * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 / ρ := mul_one _
  calc _ ≤ |R t ω a - rCond μ ℋ R t a ω| + |hTerm ρ I (cCond μ ℋ C) C t a ω| := abs_add_le _ _
    _ ≤ 1 + 1 / ρ := add_le_add h1 h2

theorem aux_martingale_Z_full (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (hT : 1 ≤ T) (hB : 0 < B) (a : Fin K) :
    Martingale
        (fun τ ω => zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I (min τ T) a ω) ℋ μ ∧
      ∀ τ ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
        |zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I τ a ω -
            zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I (τ - 1) a ω| ≤ 1 + 1 / rho T B := by
  have hρ : 0 < rho T B := div_pos hB (by exact_mod_cast hT)
  refine ⟨aux_martingale_Z hEnv hPl _ a, ?_⟩
  intro τ hτ
  obtain ⟨n, rfl⟩ : ∃ n, τ = n + 1 := ⟨τ - 1, by simp only [Finset.mem_Icc] at hτ; omega⟩
  have := aux_inc_bound (μ := μ) (I := I) hEnv _ hρ a hτ
  filter_upwards [this] with ω h
  have e := aux_zProc_succ (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I n a ω
  simp only [Nat.add_sub_cancel]
  rw [e]
  simpa using h

end Ctx



theorem aux_exp_convex (s c x : ℝ) (hc : 0 < c) (hx : |x| ≤ c) :
    Real.exp (s * x) ≤ Real.cosh (s * c) + (Real.sinh (s * c) / c) * x := by
  rw [abs_le] at hx
  set θ : ℝ := (c + x) / (2 * c) with hθ
  have h1 : 0 ≤ θ := by rw [hθ]; apply div_nonneg <;> linarith
  have h2 : 0 ≤ 1 - θ := by
    rw [hθ, sub_nonneg, div_le_one (by linarith)]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ (s * c)) (Set.mem_univ (-(s * c))) h1 h2 (by ring)
  have e1 : θ • (s * c) + (1 - θ) • (-(s * c)) = s * x := by
    simp only [smul_eq_mul, hθ]; field_simp; ring
  rw [e1] at hconv
  refine hconv.trans (le_of_eq ?_)
  simp only [smul_eq_mul, hθ, Real.cosh_eq, Real.sinh_eq]
  field_simp
  ring_nf


section Gen
variable {Ω : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

theorem aux_cond_hoeffding (hm : m ≤ m0) {D : Ω → ℝ} (hD : Integrable D μ) (c : ℝ)
    (hc : 0 < c) (hb : ∀ᵐ ω ∂μ, |D ω| ≤ c) (h0 : μ[D | m] =ᵐ[μ] 0) (s : ℝ) :
    μ[fun ω => Real.exp (s * D ω) | m] ≤ᵐ[μ] fun _ => Real.exp (s ^ 2 * c ^ 2 / 2) := by
  have hexp_int : Integrable (fun ω => Real.exp (s * D ω)) μ := by
    refine (integrable_const (Real.exp (|s| * c))).mono' ?_ ?_
    · exact (Real.continuous_exp.comp_aestronglyMeasurable
        (hD.aestronglyMeasurable.const_mul s))
    · filter_upwards [hb] with ω h
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      calc s * D ω ≤ |s * D ω| := le_abs_self _
        _ = |s| * |D ω| := abs_mul _ _
        _ ≤ |s| * c := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hlin_int : Integrable (fun ω => Real.cosh (s * c) + (Real.sinh (s * c) / c) * D ω) μ :=
    (integrable_const _).add (hD.const_mul _)
  have pt : (fun ω => Real.exp (s * D ω)) ≤ᵐ[μ]
      (fun ω => Real.cosh (s * c) + (Real.sinh (s * c) / c) * D ω) := by
    filter_upwards [hb] with ω h
    exact aux_exp_convex s c (D ω) hc h
  have c1 := condExp_mono (m := m) hexp_int hlin_int pt
  have c2 : μ[fun ω => Real.cosh (s * c) + (Real.sinh (s * c) / c) * D ω | m] =ᵐ[μ]
      fun _ => Real.cosh (s * c) := by
    have a1 : μ[(fun _ : Ω => Real.cosh (s * c)) + ((Real.sinh (s * c) / c) • D) | m]
        =ᵐ[μ] μ[(fun _ : Ω => Real.cosh (s * c)) | m] + μ[(Real.sinh (s * c) / c) • D | m] :=
      condExp_add (integrable_const _) (hD.smul _) m
    have a2 := condExp_smul (μ := μ) (Real.sinh (s * c) / c) D m
    have a3 : μ[(fun _ : Ω => Real.cosh (s * c)) | m] = fun _ => Real.cosh (s * c) :=
      condExp_const hm _
    filter_upwards [a1, a2, h0] with ω e1 e2 e3
    have e1' : μ[fun ω => Real.cosh (s * c) + (Real.sinh (s * c) / c) * D ω | m] ω =
        μ[(fun _ : Ω => Real.cosh (s * c)) + ((Real.sinh (s * c) / c) • D) | m] ω := by
      congr 1
    rw [e1', e1, Pi.add_apply, a3, e2]
    simp only [Pi.smul_apply, e3, Pi.zero_apply, smul_zero, add_zero]
  filter_upwards [c1, c2] with ω e1 e2
  refine e1.trans ?_
  rw [e2]
  refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)
  congr 1; ring


theorem aux_martingale_bound {ℱ : Filtration ℕ m0} {f : ℕ → Ω → ℝ} (c : ℝ) (N : ℕ)
    (hb : ∀ n < N, ∀ᵐ ω ∂μ, |f (n+1) ω - f n ω| ≤ c) :
    ∀ n ≤ N, ∀ᵐ ω ∂μ, |f n ω - f 0 ω| ≤ n * c := by
  intro n
  induction n with
  | zero => intro _; exact Filter.Eventually.of_forall fun ω => by simp
  | succ n ih =>
    intro hn
    filter_upwards [ih (by omega), hb n (by omega)] with ω h1 h2
    have : f (n+1) ω - f 0 ω = (f (n+1) ω - f n ω) + (f n ω - f 0 ω) := by ring
    rw [this]
    calc _ ≤ |f (n+1) ω - f n ω| + |f n ω - f 0 ω| := abs_add_le _ _
      _ ≤ c + n * c := add_le_add h2 h1
      _ = ((n+1 : ℕ) : ℝ) * c := by push_cast; ring

theorem aux_azuma_mgf {ℱ : Filtration ℕ m0} {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ) (c : ℝ)
    (hc : 0 < c) (N : ℕ) (hb : ∀ n < N, ∀ᵐ ω ∂μ, |f (n+1) ω - f n ω| ≤ c) (t : ℝ) :
    ∀ n ≤ N, Integrable (fun ω => Real.exp (t * (f 0 ω - f n ω))) μ ∧
      ∫ ω, Real.exp (t * (f 0 ω - f n ω)) ∂μ ≤ Real.exp (n * (t ^ 2 * c ^ 2 / 2)) := by
  have hint : ∀ n ≤ N, Integrable (fun ω => Real.exp (t * (f 0 ω - f n ω))) μ := by
    intro n hn
    refine (integrable_const (Real.exp (|t| * (n * c)))).mono' ?_ ?_
    · have h0 : AEStronglyMeasurable (f 0) μ := ((hf.1 0).mono (ℱ.le 0)).aestronglyMeasurable
      have h1 : AEStronglyMeasurable (f n) μ := ((hf.1 n).mono (ℱ.le n)).aestronglyMeasurable
      exact Real.continuous_exp.comp_aestronglyMeasurable ((h0.sub h1).const_mul t)
    · filter_upwards [aux_martingale_bound (ℱ := ℱ) c N hb n hn] with ω h
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      calc t * (f 0 ω - f n ω) ≤ |t * (f 0 ω - f n ω)| := le_abs_self _
        _ = |t| * |f n ω - f 0 ω| := by rw [abs_mul, abs_sub_comm]
        _ ≤ |t| * (n * c) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨hint 0 (by omega), ?_⟩
    simp
  | succ n ih =>
    intro hn
    obtain ⟨ihi, ihv⟩ := ih (by omega)
    refine ⟨hint (n+1) hn, ?_⟩
    set g : Ω → ℝ := fun ω => Real.exp (t * (f 0 ω - f n ω)) with hg
    set h : Ω → ℝ := fun ω => Real.exp ((-t) * (f (n+1) ω - f n ω)) with hh
    have hfac : (fun ω => Real.exp (t * (f 0 ω - f (n+1) ω))) = g * h := by
      funext ω
      simp only [hg, hh, Pi.mul_apply, ← Real.exp_add]
      congr 1; ring
    have hI1 : Integrable (g * h) μ := by rw [← hfac]; exact hint (n+1) hn
    have hD : Integrable (fun ω => f (n+1) ω - f n ω) μ := (hf.integrable (n+1)).sub (hf.integrable n)
    have hDb := hb n (by omega)
    have hDc : μ[fun ω => f (n+1) ω - f n ω | ℱ n] =ᵐ[μ] 0 := by
      have a1 : μ[fun ω => f (n+1) ω - f n ω | ℱ n] =ᵐ[μ]
          μ[f (n+1) | ℱ n] - μ[f n | ℱ n] := condExp_sub (hf.integrable (n+1)) (hf.integrable n) _
      have a2 := hf.2 n (n+1) (Nat.le_succ n)
      have a3 : μ[f n | ℱ n] = f n := condExp_of_stronglyMeasurable (ℱ.le n) (hf.1 n) (hf.integrable n)
      filter_upwards [a1, a2] with ω e1 e2
      rw [e1, Pi.sub_apply, a3, e2]; simp
    have hHoef := aux_cond_hoeffding (ℱ.le n) hD c hc hDb hDc (-t)
    have hh_int : Integrable h μ := by
      refine (integrable_const (Real.exp (|t| * c))).mono' ?_ ?_
      · exact Real.continuous_exp.comp_aestronglyMeasurable (hD.aestronglyMeasurable.const_mul (-t))
      · filter_upwards [hDb] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.2
        calc (-t) * (f (n+1) ω - f n ω) ≤ |(-t) * (f (n+1) ω - f n ω)| := le_abs_self _
          _ = |t| * |f (n+1) ω - f n ω| := by rw [abs_mul, abs_neg]
          _ ≤ |t| * c := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
    have hg_sm : StronglyMeasurable[ℱ n] g := by
      have h0 : StronglyMeasurable[ℱ n] (f 0) := (hf.1 0).mono (ℱ.mono (Nat.zero_le n))
      exact Real.continuous_exp.comp_stronglyMeasurable ((h0.sub (hf.1 n)).const_mul t)
    have hmul := condExp_mul_of_stronglyMeasurable_left hg_sm hI1 hh_int
    have hK : (fun _ : Ω => Real.exp ((-t) ^ 2 * c ^ 2 / 2)) = fun _ => Real.exp (t ^ 2 * c ^ 2 / 2) := by
      funext ω; congr 1; ring
    rw [hK] at hHoef
    have hgK : Integrable (fun ω => g ω * Real.exp (t ^ 2 * c ^ 2 / 2)) μ := ihi.mul_const _
    calc ∫ ω, Real.exp (t * (f 0 ω - f (n+1) ω)) ∂μ
        = ∫ ω, (μ[g * h | ℱ n]) ω ∂μ := by
          rw [integral_condExp (ℱ.le n), hfac]
      _ ≤ ∫ ω, g ω * Real.exp (t ^ 2 * c ^ 2 / 2) ∂μ := by
          refine integral_mono_ae integrable_condExp hgK ?_
          filter_upwards [hmul, hHoef] with ω e1 e2
          rw [e1, Pi.mul_apply]
          exact mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
      _ = (∫ ω, g ω ∂μ) * Real.exp (t ^ 2 * c ^ 2 / 2) := integral_mul_const _ _
      _ ≤ Real.exp (n * (t ^ 2 * c ^ 2 / 2)) * Real.exp (t ^ 2 * c ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ihv (Real.exp_pos _).le
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * (t ^ 2 * c ^ 2 / 2)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

theorem aux_azuma {ℱ : Filtration ℕ m0} {f : ℕ → Ω → ℝ} (hf : Martingale f ℱ μ) (c : ℝ)
    (hc : 0 < c) (N : ℕ) (hN : 0 < N) (hb : ∀ n < N, ∀ᵐ ω ∂μ, |f (n+1) ω - f n ω| ≤ c)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | f N ω - f 0 ω ≤ -ε} ≤ Real.exp (-ε ^ 2 / (2 * N * c ^ 2)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set t : ℝ := ε / (N * c ^ 2) with ht
  have ht0 : 0 ≤ t := by positivity
  obtain ⟨hI, hV⟩ := aux_azuma_mgf hf c hc N hb t N le_rfl
  have hset : {ω | f N ω - f 0 ω ≤ -ε} = {ω | ε ≤ (fun ω => f 0 ω - f N ω) ω} := by
    ext ω; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  have := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω => f 0 ω - f N ω)
    ε ht0 hI
  refine this.trans ?_
  have hm : ProbabilityTheory.mgf (fun ω => f 0 ω - f N ω) μ t ≤
      Real.exp (N * (t ^ 2 * c ^ 2 / 2)) := hV
  calc Real.exp (-t * ε) * ProbabilityTheory.mgf (fun ω => f 0 ω - f N ω) μ t
      ≤ Real.exp (-t * ε) * Real.exp (N * (t ^ 2 * c ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = Real.exp (-ε ^ 2 / (2 * N * c ^ 2)) := by
        rw [← Real.exp_add]; congr 1
        rw [ht]; field_simp; ring

end Gen


section Ctx2
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℋ : Filtration ℕ m0} {d K : ℕ} {T : ℕ} {B : ℝ} {a₀ : Fin K}
  {R : ℕ → Ω → Fin K → ℝ} {C : ℕ → Ω → Fin d → Fin K → ℝ}
  {A : ℕ → Ω → Fin K} {I : ℕ → Ω → Option (Fin d)}

theorem aux_azuma_Z (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (hT : 1 ≤ T) (hB : 0 < B) :
    ∀ δ : ℝ, 0 < δ → ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ T' ∈ Finset.Icc 1 T, ∀ a : Fin K,
        -azumaTerm T K (rho T B) δ ≤
          zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I T' a ω -
            zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I 0 a ω := by
  intro δ hδ
  have hρ : 0 < rho T B := div_pos hB (by exact_mod_cast hT)
  have hK : 0 < K := Fin.pos a₀
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hc : 0 < 1 + 1 / rho T B := by positivity
  by_cases hL : Real.log (T * K / δ) < 0
  · refine ⟨∅, MeasurableSet.empty, ?_, by simp⟩
    have hx : 0 < (T : ℝ) * K / δ := by positivity
    have := (Real.log_neg_iff hx).1 hL
    rw [div_lt_one hδ] at this
    have h1 : (1 : ℝ) ≤ T * K := by nlinarith
    simp
    linarith
  push_neg at hL
  set c : ℝ := 1 + 1 / rho T B with hcdef
  set L : ℝ := Real.log (T * K / δ) with hLdef
  set ε : ℝ := azumaTerm T K (rho T B) δ with hε
  have hε0 : 0 ≤ ε := by
    rw [hε, azumaTerm]; positivity
  have hε2 : ε ^ 2 = c ^ 2 * (2 * T * L) := by
    rw [hε, azumaTerm, mul_pow, Real.sq_sqrt (by positivity)]
  -- bad sets
  let S : ℕ → Fin K → Set Ω := fun T' a =>
    {ω | zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I T' a ω -
            zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I 0 a ω ≤ -ε}
  have hSmeas : ∀ T' ∈ Finset.Icc 1 T, ∀ a, MeasurableSet (S T' a) := by
    intro T' hT' a
    have hT'T : T' ≤ T := (Finset.mem_Icc.1 hT').2
    have h1 : Measurable (fun ω => zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I T' a ω) :=
      ((aux_z_sm hEnv hPl _ a T' hT'T).mono (ℋ.le T')).measurable
    have h2 : Measurable (fun ω => zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I 0 a ω) :=
      ((aux_z_sm hEnv hPl _ a 0 (Nat.zero_le _)).mono (ℋ.le 0)).measurable
    exact measurableSet_le (h1.sub h2) measurable_const
  have hSbound : ∀ T' ∈ Finset.Icc 1 T, ∀ a, μ.real (S T' a) ≤ δ / (T * K) := by
    intro T' hT' a
    have hT'1 : 1 ≤ T' := (Finset.mem_Icc.1 hT').1
    have hT'T : T' ≤ T := (Finset.mem_Icc.1 hT').2
    have hmart := aux_martingale_Z_full hEnv hPl hT hB a
    have hb : ∀ n < T', ∀ᵐ ω ∂μ,
        |(fun τ ω => zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I (min τ T) a ω) (n+1) ω -
          (fun τ ω => zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I (min τ T) a ω) n ω| ≤ c := by
      intro n hn
      have h1 := hmart.2 (n+1) (by simp only [Finset.mem_Icc]; omega)
      filter_upwards [h1] with ω h
      have e1 : min (n+1) T = n+1 := by omega
      have e2 : min n T = n := by omega
      simp only [e1, e2]
      rw [hcdef]
      simpa using h
    have hA := aux_azuma hmart.1 c hc T' (by omega) hb hε0
    have hSeq : S T' a = {ω | (fun τ ω => zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I
        (min τ T) a ω) T' ω - (fun τ ω => zProc (rho T B) R C (rCond μ ℋ R) (cCond μ ℋ C) I
        (min τ T) a ω) 0 ω ≤ -ε} := by
      ext ω
      simp [S, min_eq_left hT'T]
    rw [hSeq]
    refine hA.trans ?_
    have hT'r : (0 : ℝ) < T' := by exact_mod_cast hT'1
    have hT'Tr : (T' : ℝ) ≤ T := by exact_mod_cast hT'T
    have h3 : L ≤ ε ^ 2 / (2 * T' * c ^ 2) := by
      rw [hε2, le_div_iff₀ (by positivity)]
      have : L * (2 * T' * c ^ 2) ≤ L * (2 * T * c ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hL
        have : (0 : ℝ) ≤ c ^ 2 := by positivity
        nlinarith
      nlinarith
    have h4 : Real.exp (-ε ^ 2 / (2 * T' * c ^ 2)) ≤ Real.exp (-L) := by
      apply Real.exp_le_exp.2
      rw [neg_div]; linarith
    refine h4.trans (le_of_eq ?_)
    rw [Real.exp_neg, hLdef, Real.exp_log (by positivity)]
    field_simp
  -- assemble
  let Bad : Set Ω := ⋃ p ∈ (Finset.Icc 1 T) ×ˢ (Finset.univ : Finset (Fin K)), S p.1 p.2
  have hBadm : MeasurableSet Bad := by
    refine Finset.measurableSet_biUnion _ fun p hp => ?_
    rw [Finset.mem_product] at hp
    exact hSmeas p.1 hp.1 p.2
  have hBadb : μ.real Bad ≤ δ := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ p ∈ (Finset.Icc 1 T) ×ˢ (Finset.univ : Finset (Fin K)), μ.real (S p.1 p.2)
        ≤ ∑ p ∈ (Finset.Icc 1 T) ×ˢ (Finset.univ : Finset (Fin K)), δ / (T * K) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mem_product] at hp
          exact hSbound p.1 hp.1 p.2
      _ = δ := by
          rw [Finset.sum_const, Finset.card_product, Nat.card_Icc, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, Nat.add_sub_cancel]
          push_cast
          field_simp
  refine ⟨Badᶜ, hBadm.compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub hBadm]; linarith
  · intro ω hω T' hT' a
    have : ω ∉ S T' a := by
      intro h
      apply hω
      simp only [Bad, Set.mem_iUnion]
      exact ⟨(T', a), by simp [hT'], h⟩
    simp only [S, Set.mem_setOf_eq, not_le] at this
    linarith

end Ctx2


section Det

/-- expected Lagrangian penalty term -/
noncomputable def qTerm {Ω : Type*} {d K : ℕ} (ρ : ℝ) (I : ℕ → Ω → Option (Fin d))
    (c : ℕ → Fin d → Fin K → Ω → ℝ) (t : ℕ) (a : Fin K) (ω : Ω) : ℝ :=
  match I t ω with
  | none => 0
  | some i => (1 / ρ) * (ρ - c t i a ω)

theorem aux_lagr_term {Ω : Type*} {d K : ℕ} (ρ : ℝ) (R : ℕ → Ω → Fin K → ℝ)
    (C : ℕ → Ω → Fin d → Fin K → ℝ) (r : ℕ → Fin K → Ω → ℝ) (c : ℕ → Fin d → Fin K → Ω → ℝ)
    (I : ℕ → Ω → Option (Fin d)) (t : ℕ) (ω : Ω) (a : Fin K) :
    lagr ρ R C t ω a (I t ω) = r t a ω + qTerm ρ I c t a ω +
      ((R t ω a - r t a ω) + hTerm ρ I c C t a ω) := by
  unfold lagr hTerm qTerm
  cases h : I t ω with
  | none => simp [penalty]
  | some i => simp only [penalty]; ring

theorem aux_lagr_sum {Ω : Type*} {d K : ℕ} (ρ : ℝ) (R : ℕ → Ω → Fin K → ℝ)
    (C : ℕ → Ω → Fin d → Fin K → ℝ) (r : ℕ → Fin K → Ω → ℝ) (c : ℕ → Fin d → Fin K → Ω → ℝ)
    (I : ℕ → Ω → Option (Fin d)) (ω : Ω) (a : Fin K) (T' : ℕ) :
    ∑ t ∈ Finset.Icc 1 T', lagr ρ R C t ω a (I t ω) =
      ∑ t ∈ Finset.Icc 1 T', r t a ω +
      ∑ t ∈ Finset.Icc 1 T', qTerm ρ I c t a ω +
      zProc ρ R C r c I T' a ω := by
  have : zProc ρ R C r c I T' a ω =
      ∑ t ∈ Finset.Icc 1 T', ((R t ω a - r t a ω) + hTerm ρ I c C t a ω) := by
    unfold zProc hTerm
    rw [Finset.sum_add_distrib]
    rfl
  rw [this, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => aux_lagr_term ρ R C r c I t ω a

theorem aux_zProc_zero {Ω : Type*} {d K : ℕ} (ρ : ℝ) (R : ℕ → Ω → Fin K → ℝ)
    (C : ℕ → Ω → Fin d → Fin K → ℝ) (r : ℕ → Fin K → Ω → ℝ) (c : ℕ → Fin d → Fin K → Ω → ℝ)
    (I : ℕ → Ω → Option (Fin d)) (ω : Ω) (a : Fin K) :
    zProc ρ R C r c I 0 a ω = 0 := by simp [zProc]

theorem aux_stop_le {Ω : Type*} {d K : ℕ} (T : ℕ) (B : ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ)
    (A : ℕ → Ω → Fin K) (ω : Ω) : stopTime T B C A ω ≤ T := by
  unfold stopTime
  exact Finset.sup_le fun b hb => (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).2

theorem aux_stop_next {Ω : Type*} {d K : ℕ} (T : ℕ) (B : ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ)
    (A : ℕ → Ω → Fin K) (ω : Ω) (h : stopTime T B C A ω < T) :
    ∃ i : Fin d, B < ∑ τ ∈ Finset.Icc 1 (stopTime T B C A ω + 1), C τ ω i (A τ ω) := by
  by_contra hcon
  push_neg at hcon
  have hmem : stopTime T B C A ω + 1 ∈ (Finset.Icc 1 T).filter
      (fun t => ∀ i : Fin d, ∑ τ ∈ Finset.Icc 1 t, C τ ω i (A τ ω) ≤ B) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hcon⟩
  have hle : stopTime T B C A ω + 1 ≤ stopTime T B C A ω := Finset.le_sup (f := id) hmem
  omega

theorem aux_tail_sum (f : ℕ → ℝ) (T T' : ℕ) (hT' : T' ≤ T) (hf : ∀ t ∈ Finset.Icc 1 T, f t ≤ 1) :
    ∑ t ∈ Finset.Icc 1 T, f t ≤ ∑ t ∈ Finset.Icc 1 T', f t + ((T : ℝ) - T') := by
  induction T, hT' using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 := ih (fun t ht => hf t (by
      simp only [Finset.mem_Icc] at ht ⊢; omega))
    have h2 := hf (n+1) (by simp only [Finset.mem_Icc]; omega)
    push_cast
    linarith

theorem aux_lemma51_det {Ω : Type*} {d K : ℕ} (T : ℕ) (B : ℝ) (hT : 1 ≤ T) (hB : 0 < B)
    (hBT : B ≤ T)
    (R : ℕ → Ω → Fin K → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ) (A : ℕ → Ω → Fin K)
    (I : ℕ → Ω → Option (Fin d)) (ω : Ω)
    (r : ℕ → Fin K → Ω → ℝ) (c : ℕ → Fin d → Fin K → Ω → ℝ) (Regmax Regmin ε : ℝ)
    (hR1 : ∀ t ∈ Finset.Icc 1 T, ∀ a, R t ω a ≤ 1)
    (hr1 : ∀ t ∈ Finset.Icc 1 T, ∀ a, r t a ω ≤ 1)
    (h1 : ∀ T' ≤ T, (⨆ a : Fin K, ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω a (I t ω)) -
        ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω (A t ω) (I t ω) ≤ Regmax)
    (h2 : ∀ T' ≤ T, ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω (A t ω) (I t ω) -
        (⨅ j : Option (Fin d), ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω (A t ω) j) ≤ Regmin)
    (h3 : ∀ T' ∈ Finset.Icc 1 T, ∀ a : Fin K,
        -ε ≤ zProc (rho T B) R C r c I T' a ω - zProc (rho T B) R C r c I 0 a ω)
    (p : Fin K → ℝ) (hp : p ∈ stdSimplex ℝ (Fin K))
    (hpc : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d, expect p (fun a => c t i a ω) ≤ rho T B) :
    ∑ t ∈ Finset.Icc 1 T, expect p (fun a => r t a ω) -
      (Regmax + Regmin + ε + 1 / rho T B) ≤ rew T B R C A ω := by
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hρ : 0 < rho T B := div_pos hB (by linarith)
  have hρ1 : rho T B ≤ 1 := by
    unfold rho; rw [div_le_one (by linarith)]; exact hBT
  have hρ1' : 1 ≤ 1 / rho T B := by
    rw [le_div_iff₀ hρ]; linarith
  have hρB : (1 / rho T B) * B = T := by
    unfold rho; field_simp
  -- Step 1: choose T' and j
  obtain ⟨T', hT'1, hT'T, j, hj⟩ : ∃ T', 1 ≤ T' ∧ T' ≤ T ∧ ∃ j : Option (Fin d),
      ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω (A t ω) j ≤
        rew T B R C A ω + 1 - ((T : ℝ) - T') := by
    have hTA := aux_stop_le T B C A ω
    rcases hTA.eq_or_lt with hEq | hLt
    · refine ⟨T, hT, le_rfl, none, ?_⟩
      have e : rew T B R C A ω = ∑ t ∈ Finset.Icc 1 T, R t ω (A t ω) := by
        unfold rew; rw [hEq]
      have e2 : ∑ t ∈ Finset.Icc 1 T, lagr (rho T B) R C t ω (A t ω) none =
          ∑ t ∈ Finset.Icc 1 T, R t ω (A t ω) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [lagr, penalty]
      rw [e2, e]; linarith
    · obtain ⟨i, hi⟩ := aux_stop_next T B C A ω hLt
      set TA := stopTime T B C A ω with hTAdef
      refine ⟨TA + 1, by omega, by omega, some i, ?_⟩
      have e1 : ∑ t ∈ Finset.Icc 1 (TA + 1), lagr (rho T B) R C t ω (A t ω) (some i) =
          ∑ t ∈ Finset.Icc 1 (TA + 1), R t ω (A t ω) +
            ∑ t ∈ Finset.Icc 1 (TA + 1), (1 - (1 / rho T B) * C t ω i (A t ω)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [lagr, penalty]
        field_simp
      have e2 : ∑ t ∈ Finset.Icc 1 (TA + 1), (1 - (1 / rho T B) * C t ω i (A t ω)) =
          ((TA + 1 : ℕ) : ℝ) - (1 / rho T B) * ∑ t ∈ Finset.Icc 1 (TA + 1), C t ω i (A t ω) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp
      have e3 : ∑ t ∈ Finset.Icc 1 (TA + 1), R t ω (A t ω) ≤ rew T B R C A ω + 1 := by
        rw [Finset.sum_Icc_succ_top (by omega)]
        have : R (TA + 1) ω (A (TA + 1) ω) ≤ 1 :=
          hR1 (TA + 1) (by simp only [Finset.mem_Icc]; omega) _
        unfold rew
        linarith
      have e4 : (T : ℝ) < (1 / rho T B) * ∑ t ∈ Finset.Icc 1 (TA + 1), C t ω i (A t ω) := by
        rw [← hρB]
        exact mul_lt_mul_of_pos_left hi (by positivity)
      rw [e1, e2]
      linarith
  -- Step 2
  have hq : ∀ t ∈ Finset.Icc 1 T, 0 ≤ ∑ a, p a * qTerm (rho T B) I c t a ω := by
    intro t ht
    unfold qTerm
    cases h : I t ω with
    | none => simp
    | some i =>
      have hpi := hpc t ht i
      have hsum : ∑ a, p a * ((1 / rho T B) * (rho T B - c t i a ω)) =
          (1 / rho T B) * (rho T B - ∑ a, p a * c t i a ω) := by
        have e : ∀ a, p a * ((1 / rho T B) * (rho T B - c t i a ω)) =
            (1 / rho T B) * rho T B * p a - (1 / rho T B) * (p a * c t i a ω) := fun a => by ring
        simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2]
        field_simp
      show 0 ≤ ∑ a, p a * ((1 / rho T B) * (rho T B - c t i a ω))
      rw [hsum]
      apply mul_nonneg (by positivity)
      unfold expect at hpi
      linarith
  have hQ : 0 ≤ ∑ a, p a * ∑ t ∈ Finset.Icc 1 T', qTerm (rho T B) I c t a ω := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_nonneg fun t ht => hq t (by
      simp only [Finset.mem_Icc] at ht ⊢; omega)
  have key : ∀ a, ∑ t ∈ Finset.Icc 1 T', r t a ω + ∑ t ∈ Finset.Icc 1 T', qTerm (rho T B) I c t a ω
      - ε ≤ ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω a (I t ω) := by
    intro a
    rw [aux_lagr_sum (rho T B) R C r c I ω a T']
    have := h3 T' (Finset.mem_Icc.2 ⟨hT'1, hT'T⟩) a
    rw [aux_zProc_zero] at this
    linarith
  have hS : ∑ t ∈ Finset.Icc 1 T', expect p (fun a => r t a ω) - ε ≤
      ∑ a, p a * ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω a (I t ω) := by
    have e1 : ∑ t ∈ Finset.Icc 1 T', expect p (fun a => r t a ω) =
        ∑ a, p a * ∑ t ∈ Finset.Icc 1 T', r t a ω := by
      unfold expect
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    have e2 : ∑ a, p a * (∑ t ∈ Finset.Icc 1 T', r t a ω +
        ∑ t ∈ Finset.Icc 1 T', qTerm (rho T B) I c t a ω - ε) =
        ∑ a, p a * ∑ t ∈ Finset.Icc 1 T', r t a ω +
        ∑ a, p a * ∑ t ∈ Finset.Icc 1 T', qTerm (rho T B) I c t a ω - ε := by
      have : ∀ a, p a * (∑ t ∈ Finset.Icc 1 T', r t a ω +
          ∑ t ∈ Finset.Icc 1 T', qTerm (rho T B) I c t a ω - ε) =
          p a * ∑ t ∈ Finset.Icc 1 T', r t a ω +
          p a * ∑ t ∈ Finset.Icc 1 T', qTerm (rho T B) I c t a ω - p a * ε := fun a => by ring
      simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2,
        one_mul]
    have e3 : ∑ a, p a * (∑ t ∈ Finset.Icc 1 T', r t a ω +
        ∑ t ∈ Finset.Icc 1 T', qTerm (rho T B) I c t a ω - ε) ≤
        ∑ a, p a * ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω a (I t ω) :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (key a) (hp.1 a)
    linarith
  have hmax : ∑ a, p a * ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω a (I t ω) ≤
      ⨆ a : Fin K, ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω a (I t ω) := by
    calc _ ≤ ∑ a, p a * (⨆ a : Fin K, ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω a (I t ω)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (le_ciSup (Set.finite_range _).bddAbove a) (hp.1 a)
      _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]
  have hmin : (⨅ j : Option (Fin d), ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω (A t ω) j) ≤
      ∑ t ∈ Finset.Icc 1 T', lagr (rho T B) R C t ω (A t ω) j :=
    ciInf_le (Set.finite_range _).bddBelow j
  have htail := aux_tail_sum (fun t => expect p (fun a => r t a ω)) T T' hT'T (by
    intro t ht
    unfold expect
    calc ∑ a, p a * r t a ω ≤ ∑ a, p a * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hr1 t ht a) (hp.1 a)
      _ = 1 := by rw [← Finset.sum_mul, hp.2, one_mul])
  have hh1 := h1 T' hT'T
  have hh2 := h2 T' hT'T
  linarith

end Det


section Lem51
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem aux_ae_set {P : Ω → Prop} (h : ∀ᵐ ω ∂μ, P ω) :
    ∃ F : Set Ω, MeasurableSet F ∧ μ.real F = 1 ∧ ∀ ω ∈ F, P ω := by
  have h0 : μ {ω | ¬ P ω} = 0 := ae_iff.1 h
  refine ⟨(toMeasurable μ {ω | ¬ P ω})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _)]
    simp [measureReal_def, measure_toMeasurable, h0]
  · intro ω hω
    by_contra hP
    exact hω (subset_toMeasurable μ {ω | ¬ P ω} hP)

theorem aux_real_inter {s t : Set Ω} (ht : MeasurableSet t) :
    μ.real s + μ.real t - 1 ≤ μ.real (s ∩ t) := by
  have h := measureReal_union_add_inter (μ := μ) (s := s) ht
  have h2 : μ.real (s ∪ t) ≤ 1 := by
    have := measureReal_mono (μ := μ) (Set.subset_univ (s ∪ t))
    simpa using this
  linarith

section Ctx3
variable {ℋ : Filtration ℕ m0} {d K : ℕ} {T : ℕ} {B : ℝ} {a₀ : Fin K}
  {R : ℕ → Ω → Fin K → ℝ} {C : ℕ → Ω → Fin d → Fin K → ℝ}
  {A : ℕ → Ω → Fin K} {I : ℕ → Ω → Option (Fin d)}

theorem aux_lemma_5_1 (hEnv : IsBwKEnvironment ℋ T a₀ R C)
    (hPl : IsBwKPlayer μ ℋ T R C A I) (hT : 1 ≤ T) (hB : 0 < B) (hBT : B ≤ T)
    (Regmax Regmin : ℝ → ℝ) (h4 : MaxRegretBound μ T B R C A I Regmax)
    (h5 : MinRegretBound μ T B R C A I Regmin) :
    ∀ δ : ℝ, 0 < δ → ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ p ∈ stdSimplex ℝ (Fin K),
        (∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
          expect p (fun a => cCond μ ℋ C t i a ω) ≤ rho T B) →
        ∑ t ∈ Finset.Icc 1 T, expect p (fun a => rCond μ ℋ R t a ω) -
            lagrErr T K (rho T B) Regmax Regmin δ ≤ rew T B R C A ω := by
  intro δ hδ
  obtain ⟨E1, hE1m, hE1, hE1p⟩ := h4 (δ / 3) (by positivity)
  obtain ⟨E2, hE2m, hE2, hE2p⟩ := h5 (δ / 3) (by positivity)
  obtain ⟨E3, hE3m, hE3, hE3p⟩ := aux_azuma_Z hEnv hPl hT hB (δ / 3) (by positivity)
  have hae : ∀ᵐ ω ∂μ, ∀ t, t ∈ Finset.Icc 1 T → ∀ a : Fin K,
      rCond μ ℋ R t a ω ∈ Set.Icc (0:ℝ) 1 := by
    rw [ae_all_iff]
    intro t
    by_cases ht : t ∈ Finset.Icc 1 T
    · filter_upwards [ae_all_iff.2 fun a => aux_rCond_mem (μ := μ) hEnv ht a] with ω h _ a
      exact h a
    · exact Filter.Eventually.of_forall fun ω h => absurd h ht
  obtain ⟨E4, hE4m, hE4, hE4p⟩ := aux_ae_set hae
  refine ⟨E1 ∩ E2 ∩ E3 ∩ E4, ((hE1m.inter hE2m).inter hE3m).inter hE4m, ?_, ?_⟩
  · have a1 := aux_real_inter (μ := μ) (s := E1) hE2m
    have a2 := aux_real_inter (μ := μ) (s := E1 ∩ E2) hE3m
    have a3 := aux_real_inter (μ := μ) (s := E1 ∩ E2 ∩ E3) hE4m
    linarith
  · rintro ω ⟨⟨⟨hω1, hω2⟩, hω3⟩, hω4⟩ p hp hpc
    have := aux_lemma51_det T B hT hB hBT R C A I ω (rCond μ ℋ R) (cCond μ ℋ C)
      (Regmax (δ / 3)) (Regmin (δ / 3)) (azumaTerm T K (rho T B) (δ / 3))
      (fun t ht a => (hEnv.1 t ht ω a).2)
      (fun t ht a => (hE4p ω hω4 t ht a).2)
      (hE1p ω hω1) (hE2p ω hω2) (hE3p ω hω3) p hp hpc
    unfold lagrErr
    exact this

end Ctx3

end Lem51

end StationaryBwK

open StationaryBwK

theorem solution {Ω : Type*} [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℋ : Filtration ℕ m0) {d K : ℕ} (T : ℕ) (B : ℝ) (hT : 1 ≤ T) (hB : 0 < B) (hBT : B ≤ T)
    (a₀ : Fin K) (R : ℕ → Ω → Fin K → ℝ) (C : ℕ → Ω → Fin d → Fin K → ℝ)
    (A : ℕ → Ω → Fin K) (I : ℕ → Ω → Option (Fin d))
    (hEnv : IsBwKEnvironment ℋ T a₀ R C) (hPlayer : IsBwKPlayer μ ℋ T R C A I)
    (Regmax Regmin : ℝ → ℝ) (h4 : MaxRegretBound μ T B R C A I Regmax)
    (h5 : MinRegretBound μ T B R C A I Regmin) :
    ∀ δ : ℝ, 0 < δ → ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ p ∈ stdSimplex ℝ (Fin K),
        (∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
          expect p (fun a => cCond μ ℋ C t i a ω) ≤ rho T B) →
        ∑ t ∈ Finset.Icc 1 T, expect p (fun a => rCond μ ℋ R t a ω) -
            lagrErr T K (rho T B) Regmax Regmin δ ≤ rew T B R C A ω :=
  aux_lemma_5_1 hEnv hPlayer hT hB hBT Regmax Regmin h4 h5
