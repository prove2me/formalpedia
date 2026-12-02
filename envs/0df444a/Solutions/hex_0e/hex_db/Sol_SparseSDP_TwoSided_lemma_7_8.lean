-- Prove2me | solution 1 for SparseSDP.TwoSided.lemma_7_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T14:36:01.76401+00:00
-- url     : https://prove2.me/submissions/78fc82f0-2490-409a-a87f-3589efdcbe0d

import Theorems.hex_2f.hex_63.Thm_BanditAlgorithm_expWeights_psi_regret
import Theorems.hex_fd.hex_6f.Thm_BestBothWorlds_SAO_freedman
import Definitions.hex_6e.hex_21.Def_SparseSDP_TwoSided_Prog

open Matrix
namespace SparseSDP.TwoSided
lemma softmax_simplex {k : ℕ} [NeZero k] (v : Vec k) : softmaxV v ∈ Simplex k 1 := by
  have hsum : 0 < ∑ j, Real.exp (v j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  constructor
  · intro j
    exact div_nonneg (Real.exp_pos _).le hsum.le
  · simp only [softmaxV,← Finset.sum_div]
    exact div_self (ne_of_gt hsum)

lemma sum_shift {α : Type} [AddCommMonoid α] (f : ℕ → α) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, f t = ∑ t ∈ Finset.range T, f (t+1) := by
  have he : Finset.Icc 1 T = Finset.Ico 1 (T+1) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [he,Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

lemma hedge_feedback_regret {m : ℕ} [NeZero m] (chat : ℕ → Vec m) (T : ℕ) (η B : ℝ)
    (hη : 0 < η) (hB : 0 ≤ B) (hηB : η*B ≤ 1)
    (hchat : ∀ t ∈ Finset.Icc 1 T, ∀ j, |chat t j| ≤ B) :
    (∑ t ∈ Finset.Icc 1 T, chat t ⬝ᵥ expWeights η chat t) -
        minOver (fun j => ∑ t ∈ Finset.Icc 1 T, chat t j) ≤
      Real.log (2*m)/η + η * ∑ t ∈ Finset.Icc 1 T,
        ∑ j, expWeights η chat t j * chat t j ^ 2 := by
  classical
  let W := fun t : ℕ => ∑ j : Fin m, Real.exp (-(η*∑ s ∈ Finset.range t,chat (s+1) j))
  let Q := fun t : ℕ => fun j : Fin m => Real.exp (-(η*∑ s ∈ Finset.range t,chat (s+1) j))/W t
  have hQ : ∀ t, Q t = expWeights η chat (t+1) := by
    intro t
    ext j
    simp [Q,W,expWeights,softmaxV,Finset.sum_apply,Finset.sum_Ico_eq_sum_range,
      Nat.add_comm,neg_mul]
  have hQsum : ∀ t, ∑ j, Q t j = 1 := fun t => by
    rw [hQ]
    exact (softmax_simplex _).2
  have hQpos : ∀ t j, 0 ≤ Q t j := fun t j => by
    rw [hQ]
    exact (softmax_simplex _).1 j
  have hcomp : ∀ j, (∑ t ∈ Finset.range T, chat (t+1) ⬝ᵥ Q t) -
      ∑ t ∈ Finset.range T, chat (t+1) j ≤ Real.log m/η +
        η*∑ t ∈ Finset.range T, ∑ a, Q t a * chat (t+1) a ^ 2 := by
    intro j
    have hψ := BanditAlgorithm.expWeights_psi_regret m T (NeZero.one_le) η hη
      (fun s => chat (s+1)) j
    change (∑ t ∈ Finset.range T, ∑ a, Q t a*(chat (t+1) a-chat (t+1) j)) ≤
      Real.log m/η + (1/η)*∑ t ∈ Finset.range T, ∑ a,
        Q t a*(Real.exp (-η*chat (t+1) a)+η*chat (t+1) a-1) at hψ
    have hleft : (∑ t ∈ Finset.range T, ∑ a, Q t a*(chat (t+1) a-chat (t+1) j)) =
        (∑ t ∈ Finset.range T, chat (t+1) ⬝ᵥ Q t)-∑ t ∈ Finset.range T, chat (t+1) j := by
      simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hQsum,one_mul]
      simp [dotProduct,mul_comm]
    rw [hleft] at hψ
    apply hψ.trans
    apply add_le_add le_rfl
    calc
      _ ≤ (1/η)*∑ t ∈ Finset.range T, ∑ a, Q t a*(η^2*chat (t+1) a^2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro t ht
        apply Finset.sum_le_sum
        intro a ha
        apply mul_le_mul_of_nonneg_left _ (hQpos t a)
        have hca := hchat (t+1) (by have := Finset.mem_range.mp ht; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩) a
        have hx : |-η*chat (t+1) a| ≤ 1 := by
          rw [abs_mul,abs_neg,abs_of_pos hη]
          exact (mul_le_mul_of_nonneg_left hca hη.le).trans hηB
        have hh := Real.abs_exp_sub_one_sub_id_le hx
        calc
          _ = Real.exp (-η*chat (t+1) a)-1-(-η*chat (t+1) a) := by ring
          _ ≤ |Real.exp (-η*chat (t+1) a)-1-(-η*chat (t+1) a)| := le_abs_self _
          _ ≤ (-η*chat (t+1) a)^2 := hh
          _ = _ := by ring
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        apply Finset.sum_congr rfl
        intro a ha
        field_simp

  have hlog : Real.log (m:ℝ) ≤ Real.log (2*m) := by
    apply Real.log_le_log (by exact_mod_cast (NeZero.pos m))
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  simp_rw [hQ] at hcomp
  have hfinal : (∑ t ∈ Finset.Icc 1 T, chat t ⬝ᵥ expWeights η chat t) -
      (Real.log (2*m)/η + η*∑ t ∈ Finset.Icc 1 T,
        ∑ a, expWeights η chat t a*chat t a^2) ≤
      minOver (fun j => ∑ t ∈ Finset.Icc 1 T, chat t j) := by
    apply Finset.le_inf' Finset.univ_nonempty
    intro j hj
    have hc := hcomp j
    have hd := div_le_div_of_nonneg_right hlog hη.le
    simp_rw [sum_shift] at *
    linarith
  linarith
end SparseSDP.TwoSided

open Matrix MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
lemma simplex_coord_le_one {m : ℕ} (p : Fin m → ℝ) (hp : p ∈ Simplex m 1) (j : Fin m) :
    p j ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ j)

lemma simplex_weighted_bound {m : ℕ} (p f : Fin m → ℝ) (C : ℝ)
    (hp : p ∈ Simplex m 1) (hf : ∀ j, |f j| ≤ C) : |∑ j, p j*f j| ≤ C := by
  calc
    _ ≤ ∑ j, |p j*f j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, p j*|f j| := by simp only [abs_mul,abs_of_nonneg (hp.1 _)]
    _ ≤ ∑ j, p j*C := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j) (hp.1 j)
    _ = C := by rw [← Finset.sum_mul,hp.2,one_mul]

lemma simplex_weighted_square {m : ℕ} (p f : Fin m → ℝ) (hp : p ∈ Simplex m 1) :
    (∑ j, p j*f j)^2 ≤ ∑ j, p j*f j^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => Real.sqrt (p j)) (fun j => Real.sqrt (p j)*f j)
  have hs : ∀ j, Real.sqrt (p j)^2=p j := fun j => Real.sq_sqrt (hp.1 j)
  simp_rw [mul_pow,hs] at hh
  have he : ∀ j, Real.sqrt (p j)*(Real.sqrt (p j)*f j)=p j*f j := by
    intro j
    rw [← mul_assoc,← pow_two,hs]
  simp_rw [he,hp.2,one_mul] at hh
  exact hh

lemma centered_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : MeasurableSpace Ω) (hG : G ≤ mΩ) (f : Ω → ℝ) (B σ : ℝ)
    (hf : Measurable[mΩ] f) (hbd : ∀ᵐ w ∂μ, |f w| ≤ B)
    (hsecond : ∀ᵐ w ∂μ, μ[fun w' => f w'^2 | G] w ≤ σ^2) :
    Measurable[G] (μ[f | G]) ∧
    Integrable (fun w => f w-μ[f | G] w) μ ∧
    (∀ᵐ w ∂μ, |f w-μ[f | G] w| ≤ 2*B) ∧
    μ[fun w => f w-μ[f | G] w | G] =ᵐ[μ] 0 ∧
    (∀ᵐ w ∂μ, μ[fun w' => (f w'-μ[f | G] w')^2 | G] w ≤ σ^2) := by
  have hfL : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable B
    (by simpa only [Real.norm_eq_abs] using hbd)
  have hfI := hfL.integrable (by norm_num)
  have hμm : StronglyMeasurable[G] (μ[f | G]) := stronglyMeasurable_condExp
  have hμI : Integrable (μ[f | G]) μ := integrable_condExp
  refine ⟨hμm.measurable, hfI.sub hμI, ?_, ?_, ?_⟩
  · have hm := ae_bdd_abs_condExp_of_ae_bdd_abs (m := G) hbd
    filter_upwards [hbd,hm] with w hw hmw
    exact (abs_sub _ _).trans (by linarith)
  · have hh := condExp_sub hfI hμI G
    rw [condExp_of_stronglyMeasurable hG hμm hμI] at hh
    simp only [Pi.sub_def] at hh
    filter_upwards [hh] with w hw
    simpa using hw
  · have hh := condVar_ae_le_condExp_sq hG hfL
    filter_upwards [hh,hsecond] with w hw hsw
    exact hw.trans hsw

lemma condExp_weighted {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : MeasurableSpace Ω) (hG : G ≤ mΩ) {m : ℕ} (p : Ω → Fin m → ℝ)
    (f : Fin m → Ω → ℝ) (C : ℝ) (hp : ∀ w, p w ∈ Simplex m 1)
    (hpmeas : ∀ j, Measurable[G] (fun w => p w j)) (hfmeas : ∀ j, Measurable[mΩ] (f j))
    (hfbd : ∀ j, ∀ᵐ w ∂μ, |f j w| ≤ C) :
    μ[fun w => ∑ j, p w j*f j w | G] =ᵐ[μ] fun w => ∑ j, p w j*μ[f j | G] w := by
  have hfI : ∀ j, Integrable (f j) μ := fun j => Integrable.of_bound
    (hfmeas j).aestronglyMeasurable C (by simpa only [Real.norm_eq_abs] using hfbd j)
  have hprodI : ∀ j, Integrable (fun w => p w j*f j w) μ := by
    intro j
    apply Integrable.of_bound (((hpmeas j).mono hG le_rfl).mul (hfmeas j)).aestronglyMeasurable C
    filter_upwards [hfbd j] with w hw
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg ((hp w).1 j)]
    calc p w j*|f j w| ≤ |f j w| := mul_le_of_le_one_left (abs_nonneg _) (simplex_coord_le_one _ (hp w) j)
         _ ≤ C := hw
  have hsum := condExp_finsetSum (s := Finset.univ) (fun j _ => hprodI j) G
  have hprod : ∀ j, μ[(fun w => p w j)*(f j) | G] =ᵐ[μ]
      (fun w => p w j)*μ[f j | G] := fun j =>
    condExp_mul_of_stronglyMeasurable_left (hpmeas j).stronglyMeasurable (hprodI j) (hfI j)
  have he : (∑ j, fun w => p w j*f j w) = (fun w => ∑ j, p w j*f j w) := by
    funext w
    simp
  rw [he] at hsum
  filter_upwards [hsum,ae_all_iff.mpr hprod] with w hw hwp
  rw [hw]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  exact hwp j
lemma weighted_mds_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (hG : G ≤ mΩ) {m : ℕ}
    (p : Ω → Fin m → ℝ) (f : Fin m → Ω → ℝ) (C σ : ℝ)
    (hp : ∀ w, p w ∈ Simplex m 1) (hpmeas : ∀ j, Measurable[G] (fun w => p w j))
    (hfmeas : ∀ j, Measurable[mΩ] (f j)) (hfbd : ∀ j, ∀ᵐ w ∂μ, |f j w| ≤ C)
    (hfmean : ∀ j, μ[f j | G] =ᵐ[μ] 0)
    (hfvar : ∀ j, ∀ᵐ w ∂μ, μ[fun w' => f j w'^2 | G] w ≤ σ^2) :
    (∀ᵐ w ∂μ, |∑ j, p w j*f j w| ≤ C) ∧
    μ[fun w => ∑ j, p w j*f j w | G] =ᵐ[μ] 0 ∧
    (∀ᵐ w ∂μ, μ[fun w' => (∑ j, p w' j*f j w')^2 | G] w ≤ σ^2) := by
  have hAll : ∀ᵐ w ∂μ, ∀ j, |f j w| ≤ C := ae_all_iff.mpr hfbd
  have hYbd : ∀ᵐ w ∂μ, |∑ j, p w j*f j w| ≤ C := by
    filter_upwards [hAll] with w hw
    exact simplex_weighted_bound _ _ C (hp w) hw
  have hYmeas : Measurable[mΩ] (fun w => ∑ j, p w j*f j w) :=
    Finset.measurable_sum _ (fun j _ => ((hpmeas j).mono hG le_rfl).mul (hfmeas j))
  have hfbd2 : ∀ j, ∀ᵐ w ∂μ, |f j w^2| ≤ C^2 := by
    intro j
    filter_upwards [hfbd j] with w hw
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (f j w),abs_nonneg (f j w)]
  have hYbd2 : ∀ᵐ w ∂μ, |(∑ j, p w j*f j w)^2| ≤ C^2 := by
    filter_upwards [hYbd] with w hw
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (∑ j, p w j*f j w),abs_nonneg (∑ j, p w j*f j w)]
  have hZbd : ∀ᵐ w ∂μ, |∑ j, p w j*f j w^2| ≤ C^2 := by
    filter_upwards [ae_all_iff.mpr hfbd2] with w hw
    exact simplex_weighted_bound _ _ (C^2) (hp w) hw
  have hZmeas : Measurable[mΩ] (fun w => ∑ j, p w j*f j w^2) :=
    Finset.measurable_sum _ (fun j _ => ((hpmeas j).mono hG le_rfl).mul ((hfmeas j).pow_const 2))
  have hY2I : Integrable (fun w => (∑ j, p w j*f j w)^2) μ :=
    Integrable.of_bound (hYmeas.pow_const 2).aestronglyMeasurable (C^2)
      (by simpa only [Real.norm_eq_abs] using hYbd2)
  have hZI : Integrable (fun w => ∑ j, p w j*f j w^2) μ :=
    Integrable.of_bound hZmeas.aestronglyMeasurable (C^2)
      (by simpa only [Real.norm_eq_abs] using hZbd)
  refine ⟨hYbd,?_,?_⟩
  · have hh := condExp_weighted μ G hG p f C hp hpmeas hfmeas hfbd
    filter_upwards [hh,ae_all_iff.mpr hfmean] with w hw hwm
    rw [hw]
    simp only [hwm,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  · have hmono := condExp_mono (m := G) hY2I hZI
      (Filter.Eventually.of_forall (fun w => simplex_weighted_square _ _ (hp w)))
    have hc := condExp_weighted μ G hG p (fun j w => f j w^2) (C^2)
      hp hpmeas (fun j => (hfmeas j).pow_const 2) hfbd2
    filter_upwards [hmono,hc,ae_all_iff.mpr hfvar] with w hw hcw hwv
    calc
      _ ≤ μ[fun w' => ∑ j, p w' j*f j w'^2 | G] w := hw
      _ = ∑ j, p w j*μ[fun w' => f j w'^2 | G] w := hcw
      _ ≤ ∑ j, p w j*σ^2 := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hwv j) ((hp w).1 j)
      _ = σ^2 := by rw [← Finset.sum_mul,(hp w).2,one_mul]

end SparseSDP.TwoSided

open MeasureTheory
namespace SparseSDP.TwoSided
lemma freedman_rate {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (T : ℕ) (hT : 1 ≤ T) (c v x : ℝ) (hc : 0<c) (hv : 0≤v) (hx : 0<x)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, Measurable[F t] (X t))
    (hmds : ∀ t ∈ Finset.Icc 1 T, μ[X t | F (t-1)] =ᵐ[μ] 0)
    (hbd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ w ∂μ, |X t w| ≤ c)
    (hvar : ∀ᵐ w ∂μ, ∑ t ∈ Finset.Icc 1 T, μ[fun w' => X t w'^2 | F (t-1)] w ≤ v) :
    μ {w | ¬ (∑ t ∈ Finset.Icc 1 T, X t w) ≤ Real.sqrt (2*v*x)+2*c*x/3} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  let ε := Real.sqrt (2*v*x)+2*c*x/3
  have hs0 : 0≤Real.sqrt (2*v*x) := Real.sqrt_nonneg _
  have hε : 0<ε := by dsimp [ε]; positivity
  have hf := BestBothWorlds.SAO.freedman μ F X T hT c hc hmeas hmds hbd ε v hε
  have hmono : μ {w | ¬ (∑ t ∈ Finset.Icc 1 T, X t w) ≤ ε} ≤
      μ {w | ε ≤ ∑ t ∈ Finset.Icc 1 T, X t w ∧
        ∑ t ∈ Finset.Icc 1 T, μ[fun w' => X t w'^2 | F (t-1)] w ≤ v} := by
    apply measure_mono_ae
    filter_upwards [hvar] with w hw
    intro hsum
    exact ⟨(lt_of_not_ge hsum).le,hw⟩
  have hreal : μ.real {w | ¬ (∑ t ∈ Finset.Icc 1 T, X t w) ≤ ε} ≤ Real.exp (-x) := by
    apply le_trans (ENNReal.toReal_mono (by finiteness) hmono)
    apply hf.trans
    apply Real.exp_le_exp.mpr
    have hden : 0 < 2*v+2*c*ε/3 := by positivity
    apply (div_le_iff₀ hden).mpr
    have hsq := Real.sq_sqrt (show 0≤2*v*x by positivity)
    have hprod : 0 ≤ c*x*Real.sqrt (2*v*x) := by positivity
    dsimp only [ε] at *
    nlinarith
  rw [← ENNReal.ofReal_toReal (by finiteness :
    μ {w | ¬ (∑ t ∈ Finset.Icc 1 T, X t w) ≤ ε} ≠ ⊤)]
  exact ENNReal.ofReal_le_ofReal hreal
lemma freedman_uniform_variance {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (T : ℕ) (hT : 1 ≤ T) (c σ x : ℝ) (hc : 0<c) (hσ : 0≤σ) (hx : 0<x)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, Measurable[F t] (X t))
    (hmds : ∀ t ∈ Finset.Icc 1 T, μ[X t | F (t-1)] =ᵐ[μ] 0)
    (hbd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ w ∂μ, |X t w| ≤ c)
    (hvar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ w ∂μ,
      μ[fun w' => X t w'^2 | F (t-1)] w ≤ σ^2) :
    μ {w | ¬ (∑ t ∈ Finset.Icc 1 T, X t w) ≤
      2*(σ*Real.sqrt ((T:ℝ)*x)+c*x)} ≤ ENNReal.ofReal (Real.exp (-x)) := by
  have hall : ∀ᵐ w ∂μ, ∀ t, t ∈ Finset.Icc 1 T →
      μ[fun w' => X t w'^2 | F (t-1)] w ≤ σ^2 := by
    apply ae_all_iff.mpr
    intro t
    by_cases ht : t ∈ Finset.Icc 1 T
    · exact (hvar t ht).mono fun w hw _ => hw
    · exact .of_forall fun w ht' => (ht ht').elim
  have hv : ∀ᵐ w ∂μ, ∑ t ∈ Finset.Icc 1 T,
      μ[fun w' => X t w'^2 | F (t-1)] w ≤ (T:ℝ)*σ^2 := by
    filter_upwards [hall] with w hw
    have hh := Finset.sum_le_sum (fun t ht => hw t ht)
    simpa using hh
  have ht : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have hbound : Real.sqrt (2*((T:ℝ)*σ^2)*x)+2*c*x/3 ≤
      2*(σ*Real.sqrt ((T:ℝ)*x)+c*x) := by
    have hs := Real.sq_sqrt (show 0 ≤ 2*((T:ℝ)*σ^2)*x by positivity)
    have ht' := Real.sq_sqrt (show 0 ≤ (T:ℝ)*x by positivity)
    have hs0 := Real.sqrt_nonneg (2*((T:ℝ)*σ^2)*x)
    have ht0 := Real.sqrt_nonneg ((T:ℝ)*x)
    have hp : 0 ≤ σ*Real.sqrt ((T:ℝ)*x) := by positivity
    have hsle : Real.sqrt (2*((T:ℝ)*σ^2)*x) ≤ 2*σ*Real.sqrt ((T:ℝ)*x) := by
      nlinarith [sq_nonneg (σ*Real.sqrt ((T:ℝ)*x))]
    nlinarith
  have hsub : {w | ¬ (∑ t ∈ Finset.Icc 1 T, X t w) ≤
        2*(σ*Real.sqrt ((T:ℝ)*x)+c*x)} ⊆
      {w | ¬ (∑ t ∈ Finset.Icc 1 T, X t w) ≤
        Real.sqrt (2*((T:ℝ)*σ^2)*x)+2*c*x/3} := by
    intro w hw he
    exact hw (he.trans hbound)
  exact (measure_mono hsub).trans
    (freedman_rate μ F X T hT c ((T:ℝ)*σ^2) x hc (by positivity) hx hmeas hmds hbd hv)

lemma freedman_uniform_variance_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (T : ℕ) (hT : 1 ≤ T) (c σ x : ℝ) (hc : 0≤c) (hσ : 0≤σ) (hx : 0<x)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, Measurable[F t] (X t))
    (hmds : ∀ t ∈ Finset.Icc 1 T, μ[X t | F (t-1)] =ᵐ[μ] 0)
    (hbd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ w ∂μ, |X t w| ≤ c)
    (hvar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ w ∂μ,
      μ[fun w' => X t w'^2 | F (t-1)] w ≤ σ^2) :
    μ {w | ¬ (∑ t ∈ Finset.Icc 1 T, X t w) ≤
      2*(σ*Real.sqrt ((T:ℝ)*x)+c*x)} ≤ ENNReal.ofReal (Real.exp (-x)) := by
  by_cases hc0 : c=0
  · subst c
    have hall : ∀ᵐ w ∂μ, ∀ t, t ∈ Finset.Icc 1 T → X t w=0 := by
      apply ae_all_iff.mpr
      intro t
      by_cases ht : t ∈ Finset.Icc 1 T
      · filter_upwards [hbd t ht] with w hw
        intro _
        exact abs_eq_zero.mp (le_antisymm hw (abs_nonneg _))
      · exact .of_forall fun w ht' => (ht ht').elim
    have hgood : ∀ᵐ w ∂μ, (∑ t ∈ Finset.Icc 1 T, X t w) ≤
        2*(σ*Real.sqrt ((T:ℝ)*x)+(0:ℝ)*x) := by
      filter_upwards [hall] with w hw
      rw [Finset.sum_eq_zero (fun t ht => hw t ht)]
      positivity
    have hn : μ {w | ¬ (∑ t ∈ Finset.Icc 1 T, X t w) ≤
        2*(σ*Real.sqrt ((T:ℝ)*x)+(0:ℝ)*x)}=0 := ae_iff.mp hgood
    rw [hn]
    positivity
  · exact freedman_uniform_variance μ F X T hT c σ x
      (lt_of_le_of_ne hc (Ne.symm hc0)) hσ hx hmeas hmds hbd hvar

end SparseSDP.TwoSided

open Matrix MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
lemma expWeights_measurable {Ω : Type*} (G : MeasurableSpace Ω) {m : ℕ}
    (chat : ℕ → Ω → Vec m) (η : ℝ) (t : ℕ)
    (hchat : ∀ τ ∈ Finset.Ico 1 t, ∀ j, Measurable[G] (fun w => chat τ w j)) :
    ∀ j, Measurable[G] (fun w => expWeights η (fun τ => chat τ w) t j) := by
  have hz : ∀ j, Measurable[G] (fun w => ∑ τ ∈ Finset.Ico 1 t, chat τ w j) :=
    fun j => Finset.measurable_sum _ (fun τ hτ => hchat τ hτ j)
  intro j
  simp only [expWeights,softmaxV,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  exact ((measurable_const.mul (hz j)).exp).div
    (Finset.measurable_sum _ (fun a _ => (measurable_const.mul (hz a)).exp))

lemma expWeights_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (F : Filtration ℕ mΩ) {m : ℕ} (chat : ℕ → Ω → Vec m) (η : ℝ) (T : ℕ)
    (hchat : ∀ t ∈ Finset.Icc 1 T, ∀ j, Measurable[F t] (fun w => chat t w j))
    (t : ℕ) (ht : t ∈ Finset.Icc 1 T) :
    ∀ j, Measurable[F (t-1)] (fun w => expWeights η (fun τ => chat τ w) t j) := by
  apply expWeights_measurable
  intro τ hτ j
  have hτ' := Finset.mem_Ico.mp hτ
  have ht' := Finset.mem_Icc.mp ht
  have hτT : τ ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hτ'.1,by omega⟩
  exact (hchat τ hτT j).mono (F.mono (by omega)) le_rfl

noncomputable def centeredFeedback {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (F : Filtration ℕ mΩ) {m : ℕ} (chat : ℕ → Ω → Vec m) (t : ℕ) (w : Ω) (j : Fin m) : ℝ :=
  chat t w j-μ[fun w' => chat t w' j | F (t-1)] w

lemma centered_feedback_props {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) {m : ℕ} (chat : ℕ → Ω → Vec m)
    (B σ : ℝ) (t : ℕ)
    (hmeas : ∀ j, Measurable[F t] (fun w => chat t w j))
    (hbd : ∀ j, ∀ᵐ w ∂μ, |chat t w j| ≤ B)
    (hvar : ∀ j, ∀ᵐ w ∂μ, μ[fun w' => chat t w' j^2 | F (t-1)] w ≤ σ^2) :
    ∀ j, Measurable[F t] (fun w => centeredFeedback μ F chat t w j) ∧
      (∀ᵐ w ∂μ, |centeredFeedback μ F chat t w j| ≤ 2*B) ∧
      μ[fun w => centeredFeedback μ F chat t w j | F (t-1)] =ᵐ[μ] 0 ∧
      (∀ᵐ w ∂μ, μ[fun w' => centeredFeedback μ F chat t w' j^2 | F (t-1)] w ≤ σ^2) := by
  intro j
  have hc := centered_bounds μ (F (t-1)) (F.le _) (fun w => chat t w j) B σ
    ((hmeas j).mono (F.le _) le_rfl) (hbd j) (hvar j)
  exact ⟨(hmeas j).sub (hc.1.mono (F.mono (Nat.sub_le t 1)) le_rfl),
    hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2⟩

noncomputable def feedbackEnergy {Ω : Type*} {m : ℕ} (chat : ℕ → Ω → Vec m)
    (η : ℝ) (t : ℕ) (w : Ω) : ℝ :=
  ∑ j, expWeights η (fun τ => chat τ w) t j*chat t w j^2

lemma feedback_energy_props {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) {m : ℕ} [NeZero m]
    (chat : ℕ → Ω → Vec m) (η B σ : ℝ) (T : ℕ)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, ∀ j, Measurable[F t] (fun w => chat t w j))
    (hbd : ∀ t ∈ Finset.Icc 1 T, ∀ j, ∀ᵐ w ∂μ, |chat t w j| ≤ B)
    (hvar : ∀ t ∈ Finset.Icc 1 T, ∀ j, ∀ᵐ w ∂μ,
      μ[fun w' => chat t w' j^2 | F (t-1)] w ≤ σ^2) :
    ∀ t ∈ Finset.Icc 1 T,
      Measurable[F t] (feedbackEnergy chat η t) ∧
      (∀ᵐ w ∂μ, 0 ≤ feedbackEnergy chat η t w ∧ feedbackEnergy chat η t w ≤ B^2) ∧
      (∀ᵐ w ∂μ, μ[feedbackEnergy chat η t | F (t-1)] w ≤ σ^2) := by
  intro t ht
  let p := fun w => expWeights η (fun τ => chat τ w) t
  have hp : ∀ w, p w ∈ Simplex m 1 := fun w => softmax_simplex _
  have hpm := expWeights_predictable F chat η T hmeas t ht
  have hfsqbd : ∀ j, ∀ᵐ w ∂μ, |chat t w j^2| ≤ B^2 := by
    intro j
    filter_upwards [hbd t ht j] with w hw
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (chat t w j),abs_nonneg (chat t w j)]
  refine ⟨?_,?_,?_⟩
  · exact Finset.measurable_sum _ (fun j _ =>
      ((hpm j).mono (F.mono (Nat.sub_le t 1)) le_rfl).mul ((hmeas t ht j).pow_const 2))
  · filter_upwards [ae_all_iff.mpr hfsqbd] with w hw
    constructor
    · exact Finset.sum_nonneg (fun j _ => mul_nonneg ((hp w).1 j) (sq_nonneg _))
    · exact (le_abs_self _).trans (simplex_weighted_bound _ _ (B^2) (hp w) hw)
  · have hc := condExp_weighted μ (F (t-1)) (F.le _) p (fun j w => chat t w j^2)
      (B^2) hp hpm (fun j => ((hmeas t ht j).mono (F.le _) le_rfl).pow_const 2) hfsqbd
    filter_upwards [hc,ae_all_iff.mpr (hvar t ht)] with w hw hwv
    calc
      _ = ∑ j, p w j*μ[fun w' => chat t w' j^2 | F (t-1)] w := hw
      _ ≤ ∑ j, p w j*σ^2 := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hwv j) ((hp w).1 j))
      _ = σ^2 := by rw [← Finset.sum_mul,(hp w).2,one_mul]
noncomputable def weightedNoise {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (F : Filtration ℕ mΩ) {m : ℕ} (chat : ℕ → Ω → Vec m) (η : ℝ) (t : ℕ) (w : Ω) : ℝ :=
  -(∑ j, expWeights η (fun τ => chat τ w) t j*centeredFeedback μ F chat t w j)

lemma weighted_noise_props {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) {m : ℕ} [NeZero m]
    (chat : ℕ → Ω → Vec m) (η B σ : ℝ) (T : ℕ)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, ∀ j, Measurable[F t] (fun w => chat t w j))
    (hbd : ∀ t ∈ Finset.Icc 1 T, ∀ j, ∀ᵐ w ∂μ, |chat t w j| ≤ B)
    (hvar : ∀ t ∈ Finset.Icc 1 T, ∀ j, ∀ᵐ w ∂μ,
      μ[fun w' => chat t w' j^2 | F (t-1)] w ≤ σ^2) :
    ∀ t ∈ Finset.Icc 1 T,
      Measurable[F t] (weightedNoise μ F chat η t) ∧
      (∀ᵐ w ∂μ, |weightedNoise μ F chat η t w| ≤ 2*B) ∧
      μ[weightedNoise μ F chat η t | F (t-1)] =ᵐ[μ] 0 ∧
      (∀ᵐ w ∂μ, μ[fun w' => weightedNoise μ F chat η t w'^2 | F (t-1)] w ≤ σ^2) := by
  intro t ht
  let p := fun w => expWeights η (fun τ => chat τ w) t
  let f := fun j w => centeredFeedback μ F chat t w j
  have hp : ∀ w, p w ∈ Simplex m 1 := fun w => softmax_simplex _
  have hpm := expWeights_predictable F chat η T hmeas t ht
  have hξ := centered_feedback_props μ F chat B σ t (hmeas t ht) (hbd t ht) (hvar t ht)
  have hw := weighted_mds_bounds μ (F (t-1)) (F.le _) p f (2*B) σ hp hpm
    (fun j => (hξ j).1.mono (F.le _) le_rfl)
    (fun j => (hξ j).2.1) (fun j => (hξ j).2.2.1) (fun j => (hξ j).2.2.2)
  refine ⟨?_,?_,?_,?_⟩
  · exact (Finset.measurable_sum _ (fun j _ =>
      ((hpm j).mono (F.mono (Nat.sub_le t 1)) le_rfl).mul (hξ j).1)).neg
  · simpa only [weightedNoise,abs_neg] using hw.1
  · have hn := condExp_neg (μ := μ) (fun w => ∑ j, p w j*f j w) (F (t-1))
    simp only [Pi.neg_def] at hn
    filter_upwards [hn,hw.2.1] with w hnw hmw
    change μ[fun w => -(∑ j, p w j*f j w) | F (t-1)] w = 0
    rw [hnw]
    change -(μ[fun w => ∑ j, p w j*f j w | F (t-1)] w)=0
    simpa only [Pi.zero_apply,neg_zero] using congrArg Neg.neg hmw
  · simpa only [weightedNoise,neg_sq] using hw.2.2

end SparseSDP.TwoSided

open MeasureTheory ProbabilityTheory
namespace SparseSDP.TwoSided
lemma nonnegative_centered_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (hG : G ≤ mΩ) (f : Ω → ℝ) (L M : ℝ)
    (hL : 0 ≤ L) (hf : Measurable[mΩ] f)
    (hbd : ∀ᵐ w ∂μ, 0 ≤ f w ∧ f w ≤ L) (hmean : ∀ᵐ w ∂μ, μ[f | G] w ≤ M) :
    (∀ᵐ w ∂μ, |f w-μ[f | G] w| ≤ L) ∧
    μ[fun w => f w-μ[f | G] w | G] =ᵐ[μ] 0 ∧
    (∀ᵐ w ∂μ, μ[fun w' => (f w'-μ[f | G] w')^2 | G] w ≤ L*M) := by
  have habs : ∀ᵐ w ∂μ, |f w| ≤ L := hbd.mono fun w hw => by rw [abs_of_nonneg hw.1]; exact hw.2
  have hfsq : ∀ᵐ w ∂μ, ‖f w^2‖ ≤ L^2 := by
    filter_upwards [hbd] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hfL : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable L
    (by simpa only [Real.norm_eq_abs] using habs)
  have hfI := hfL.integrable (by norm_num)
  have hf2I : Integrable (fun w => f w^2) μ := Integrable.of_bound
    (hf.pow_const 2).aestronglyMeasurable (L^2) hfsq
  have hμI : Integrable (μ[f | G]) μ := integrable_condExp
  have hμm : StronglyMeasurable[G] (μ[f | G]) := stronglyMeasurable_condExp
  refine ⟨?_,?_,?_⟩
  · have hμlo := condExp_nonneg (m := G) (hbd.mono fun w hw => hw.1)
    have hμhi := ae_bdd_abs_condExp_of_ae_bdd_abs (m := G) habs
    filter_upwards [hbd,hμlo,hμhi] with w hw hl hh
    change 0 ≤ μ[f | G] w at hl
    apply abs_le.mpr
    constructor <;> linarith [hw.1,hw.2,le_abs_self (μ[f | G] w)]
  · have hh := condExp_sub hfI hμI G
    rw [condExp_of_stronglyMeasurable hG hμm hμI] at hh
    simp only [Pi.sub_def] at hh
    filter_upwards [hh] with w hw
    simpa using hw
  · have hvar := condVar_ae_le_condExp_sq hG hfL
    have hm := condExp_mono (m := G) hf2I (hfI.const_mul L)
      (hbd.mono fun w hw => by dsimp; nlinarith)
    have hp := condExp_smul (μ := μ) L f G
    simp only [Pi.smul_def,smul_eq_mul] at hp
    filter_upwards [hvar,hm,hp,hmean] with w hw hmw hpw hmeanw
    calc
      _ ≤ μ[fun w' => f w'^2 | G] w := hw
      _ ≤ μ[fun w' => L*f w' | G] w := hmw
      _ = L*μ[f | G] w := hpw
      _ ≤ L*M := mul_le_mul_of_nonneg_left hmeanw hL
lemma nonnegative_feedback_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (Y : ℕ → Ω → ℝ)
    (T : ℕ) (hT : 1 ≤ T) (B σ x : ℝ) (hB : 0≤B) (hσ : 0≤σ) (hx : 0<x)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, Measurable[F t] (Y t))
    (hbd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ w ∂μ, 0 ≤ Y t w ∧ Y t w ≤ B^2)
    (hmean : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ w ∂μ, μ[Y t | F (t-1)] w ≤ σ^2) :
    μ {w | ¬ (∑ t ∈ Finset.Icc 1 T, Y t w) ≤
      σ^2*(T:ℝ)+2*(B*σ*Real.sqrt ((T:ℝ)*x)+B^2*x)} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  let X := fun t w => Y t w-μ[Y t | F (t-1)] w
  have hcent := fun t ht => nonnegative_centered_bounds μ (F (t-1)) (F.le _) (Y t)
    (B^2) (σ^2) (sq_nonneg _) ((hmeas t ht).mono (F.le _) le_rfl) (hbd t ht) (hmean t ht)
  have hXmeas : ∀ t ∈ Finset.Icc 1 T, Measurable[F t] (X t) := by
    intro t ht
    exact (hmeas t ht).sub ((stronglyMeasurable_condExp.measurable).mono
      (F.mono (Nat.sub_le t 1)) le_rfl)
  have hXvar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ w ∂μ,
      μ[fun w' => X t w'^2 | F (t-1)] w ≤ (B*σ)^2 := by
    intro t ht
    simpa only [X,mul_pow] using (hcent t ht).2.2
  have htail := freedman_uniform_variance_nonneg μ F X T hT (B^2) (B*σ) x
    (sq_nonneg B) (mul_nonneg hB hσ) hx hXmeas
    (fun t ht => (hcent t ht).2.1) (fun t ht => (hcent t ht).1) hXvar
  have hall : ∀ᵐ w ∂μ, ∀ t, t ∈ Finset.Icc 1 T → μ[Y t | F (t-1)] w ≤ σ^2 := by
    apply ae_all_iff.mpr
    intro t
    by_cases ht : t ∈ Finset.Icc 1 T
    · exact (hmean t ht).mono fun w hw _ => hw
    · exact .of_forall fun w ht' => (ht ht').elim
  apply le_trans _ htail
  apply measure_mono_ae
  filter_upwards [hall] with w hw
  intro hfail hgood
  apply hfail
  have hm := Finset.sum_le_sum (fun t ht => hw t ht)
  have hm' : (∑ t ∈ Finset.Icc 1 T, μ[Y t | F (t-1)] w) ≤ (T:ℝ)*σ^2 := by
    simpa using hm
  have he : (∑ t ∈ Finset.Icc 1 T, Y t w) =
      (∑ t ∈ Finset.Icc 1 T, X t w)+(∑ t ∈ Finset.Icc 1 T, μ[Y t | F (t-1)] w) := by
    simp only [X,Finset.sum_sub_distrib]
    ring
  linarith

end SparseSDP.TwoSided

open Matrix
namespace SparseSDP.TwoSided
lemma regret_transfer {m : ℕ} [NeZero m] (c chat ξ bias p : ℕ → Vec m)
    (T : ℕ) (b A N : ℝ)
    (hp : ∀ t ∈ Finset.Icc 1 T, p t ∈ Simplex m 1)
    (hc : ∀ t ∈ Finset.Icc 1 T, c t = chat t-ξ t-bias t)
    (hb : ∀ t ∈ Finset.Icc 1 T, ∀ j, |bias t j| ≤ b)
    (hchat : (∑ t ∈ Finset.Icc 1 T, chat t ⬝ᵥ p t)-
      minOver (fun j => ∑ t ∈ Finset.Icc 1 T, chat t j) ≤ A)
    (hweighted : -(∑ t ∈ Finset.Icc 1 T, ξ t ⬝ᵥ p t) ≤ N)
    (hcoord : ∀ j, (∑ t ∈ Finset.Icc 1 T, ξ t j) ≤ N) :
    (∑ t ∈ Finset.Icc 1 T, c t ⬝ᵥ p t)-
      minOver (fun j => ∑ t ∈ Finset.Icc 1 T, c t j) ≤ A+2*N+2*b*(T:ℝ) := by
  have hbW : -(∑ t ∈ Finset.Icc 1 T, bias t ⬝ᵥ p t) ≤ b*(T:ℝ) := by
    have hh : ∑ t ∈ Finset.Icc 1 T, -(bias t ⬝ᵥ p t) ≤ ∑ _ ∈ Finset.Icc 1 T, b := by
      apply Finset.sum_le_sum
      intro t ht
      have hx := simplex_weighted_bound (p t) (bias t) b (hp t ht) (hb t ht)
      have hx' : |bias t ⬝ᵥ p t| ≤ b := by simpa [dotProduct,mul_comm] using hx
      exact (neg_le_abs _).trans hx'
    simpa [Finset.sum_neg_distrib,mul_comm] using hh
  have hbC : ∀ j, (∑ t ∈ Finset.Icc 1 T, bias t j) ≤ b*(T:ℝ) := by
    intro j
    have hh := Finset.sum_le_sum (fun t ht => (le_abs_self (bias t j)).trans (hb t ht j))
    simpa [mul_comm] using hh
  have hcomp : ∀ j, (∑ t ∈ Finset.Icc 1 T, c t ⬝ᵥ p t)-
      (∑ t ∈ Finset.Icc 1 T, c t j) ≤ A+2*N+2*b*(T:ℝ) := by
    intro j
    have hmin : minOver (fun j => ∑ t ∈ Finset.Icc 1 T, chat t j) ≤
        ∑ t ∈ Finset.Icc 1 T, chat t j := Finset.inf'_le _ (Finset.mem_univ j)
    have hobs : (∑ t ∈ Finset.Icc 1 T, chat t ⬝ᵥ p t)-
        (∑ t ∈ Finset.Icc 1 T, chat t j) ≤ A := by linarith
    have he : (∑ t ∈ Finset.Icc 1 T, c t ⬝ᵥ p t)-
        (∑ t ∈ Finset.Icc 1 T, c t j) =
        ((∑ t ∈ Finset.Icc 1 T, chat t ⬝ᵥ p t)-(∑ t ∈ Finset.Icc 1 T, chat t j)) +
        (-(∑ t ∈ Finset.Icc 1 T, ξ t ⬝ᵥ p t)+(∑ t ∈ Finset.Icc 1 T, ξ t j)) +
        (-(∑ t ∈ Finset.Icc 1 T, bias t ⬝ᵥ p t)+(∑ t ∈ Finset.Icc 1 T, bias t j)) := by
      have hew : (∑ t ∈ Finset.Icc 1 T, c t ⬝ᵥ p t) =
          ∑ t ∈ Finset.Icc 1 T, (chat t ⬝ᵥ p t-ξ t ⬝ᵥ p t-bias t ⬝ᵥ p t) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [hc t ht,sub_dotProduct,sub_dotProduct]
      have hej : (∑ t ∈ Finset.Icc 1 T, c t j) =
          ∑ t ∈ Finset.Icc 1 T, (chat t j-ξ t j-bias t j) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [hc t ht]
        rfl
      rw [hew,hej]
      simp only [Finset.sum_sub_distrib]
      ring
    rw [he]
    linarith [hcoord j,hbC j]
  have hh : (∑ t ∈ Finset.Icc 1 T, c t ⬝ᵥ p t)-(A+2*N+2*b*(T:ℝ)) ≤
      minOver (fun j => ∑ t ∈ Finset.Icc 1 T, c t j) := by
    apply Finset.le_inf' Finset.univ_nonempty
    intro j hj
    linarith [hcomp j]
  linarith
end SparseSDP.TwoSided

open Matrix MeasureTheory
namespace SparseSDP.TwoSided
lemma hedge_collect_constants (H η B σ b t L s : ℝ)
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hL : 0 ≤ L) (hs : 0 ≤ s) (hηB : η*B ≤ 1) :
    H+η*(σ^2*t+2*(B*σ*s+B^2*L))+4*(σ*s+2*B*L)+2*b*t  ≤ 
      12*(H+η*σ^2*t+σ*s+B*L+b*t) := by
  have h1 := mul_le_mul_of_nonneg_right hηB (mul_nonneg hσ hs)
  have h2 := mul_le_mul_of_nonneg_right hηB (mul_nonneg hB hL)
  have h3 : 0 ≤ η*σ^2*t := by positivity
  have h4 : 0 ≤ b*t := by positivity
  have h5 : 0 ≤ σ*s := by positivity
  have h6 : 0 ≤ B*L := by positivity
  nlinarith

lemma stochastic_hedge {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (T m : ℕ) [NeZero m] (c chat : ℕ → Ω → Vec m)
    (B σ b η δ : ℝ) (hB : 0 ≤ B) (hσ : 0 ≤ σ) (hb : 0 ≤ b) (hη : 0 < η)
    (hηB : η*B ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmeas : ∀ t ∈ Finset.Icc 1 T, ∀ j, Measurable[F t] (fun w => chat t w j))
    (hcmeas : ∀ t ∈ Finset.Icc 1 T, ∀ j, Measurable[F (t-1)] (fun w => c t w j))
    (hbd : ∀ t ∈ Finset.Icc 1 T, ∀ j, ∀ᵐ w ∂μ, |chat t w j| ≤ B)
    (hvar : ∀ t ∈ Finset.Icc 1 T, ∀ j, ∀ᵐ w ∂μ,
      μ[fun w' => chat t w' j^2 | F (t-1)] w ≤ σ^2)
    (hbias : ∀ t ∈ Finset.Icc 1 T, ∀ j, ∀ᵐ w ∂μ,
      |μ[fun w' => chat t w' j | F (t-1)] w-c t w j| ≤ b) :
    μ {w | ¬ (∑ t ∈ Finset.Icc 1 T, c t w ⬝ᵥ expWeights η (fun τ => chat τ w) t)-
      minOver (fun j => ∑ t ∈ Finset.Icc 1 T, c t w j)  ≤ 
      12*(Real.log (2*m)/η+η*σ^2*T+σ*√(T*Real.log (4*(m+1)/δ))+
        B*Real.log (4*(m+1)/δ)+b*T)}  ≤  ENNReal.ofReal δ := by
  classical
  let L := Real.log (4*((m:ℝ)+1)/δ)
  let H := Real.log (2*(m:ℝ))/η
  have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (NeZero.one_le (n := m))
  have hL : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr (by nlinarith))
  have hH : 0 ≤ H := div_nonneg (Real.log_nonneg (by nlinarith)) hη.le
  change μ {w | ¬ (∑ t ∈ Finset.Icc 1 T, c t w ⬝ᵥ expWeights η (fun τ => chat τ w) t)-
    minOver (fun j => ∑ t ∈ Finset.Icc 1 T, c t w j)  ≤ 
    12*(H+η*σ^2*T+σ*√((T:ℝ)*L)+B*L+b*T)}  ≤  ENNReal.ofReal δ
  by_cases hT0 : T=0
  · subst T
    have h0 : 0 ≤ 12*(H+B*L) := by positivity
    simpa [minOver,h0]
  have hT : 1 ≤ T := by omega
  let p := fun t w => expWeights η (fun τ => chat τ w) t
  let ξ := centeredFeedback μ F chat
  let bias := fun t w j => μ[fun w' => chat t w' j | F (t-1)] w-c t w j
  let N := 2*(σ*√((T:ℝ)*L)+2*B*L)
  let V := σ^2*(T:ℝ)+2*(B*σ*√((T:ℝ)*L)+B^2*L)
  let E : Set Ω := {w | ¬ (∑ t ∈ Finset.Icc 1 T, feedbackEnergy chat η t w) ≤ V}
  let W : Set Ω := {w | ¬ (∑ t ∈ Finset.Icc 1 T, weightedNoise μ F chat η t w) ≤ N}
  let C := fun j : Fin m => {w | ¬ (∑ t ∈ Finset.Icc 1 T, ξ t w j) ≤ N}
  let α := ENNReal.ofReal (Real.exp (-L))
  have hEP := feedback_energy_props μ F chat η B σ T hmeas hbd hvar
  have hWP := weighted_noise_props μ F chat η B σ T hmeas hbd hvar
  have hξP := fun t ht => centered_feedback_props μ F chat B σ t (hmeas t ht) (hbd t ht) (hvar t ht)
  have hE : μ E ≤ α := nonnegative_feedback_sum μ F (feedbackEnergy chat η) T hT B σ L
    hB hσ hL (fun t ht => (hEP t ht).1) (fun t ht => (hEP t ht).2.1) (fun t ht => (hEP t ht).2.2)
  have hW : μ W ≤ α := freedman_uniform_variance_nonneg μ F (weightedNoise μ F chat η) T hT
    (2*B) σ L (by positivity) hσ hL (fun t ht => (hWP t ht).1)
    (fun t ht => (hWP t ht).2.2.1) (fun t ht => (hWP t ht).2.1) (fun t ht => (hWP t ht).2.2.2)
  have hC : ∀ j, μ (C j) ≤ α := by
    intro j
    exact freedman_uniform_variance_nonneg μ F (fun t w => ξ t w j) T hT (2*B) σ L
      (by positivity) hσ hL (fun t ht => (hξP t ht j).1)
      (fun t ht => (hξP t ht j).2.2.1) (fun t ht => (hξP t ht j).2.1)
      (fun t ht => (hξP t ht j).2.2.2)
  have hchatAll : ∀ᵐ w ∂μ, ∀ t, t∈Finset.Icc 1 T → ∀ j, |chat t w j| ≤ B := by
    apply ae_all_iff.mpr
    intro t
    by_cases ht : t∈Finset.Icc 1 T
    · exact (ae_all_iff.mpr (hbd t ht)).mono fun w hw _ => hw
    · exact .of_forall fun w ht' => (ht ht').elim
  have hbiasAll : ∀ᵐ w ∂μ, ∀ t, t∈Finset.Icc 1 T → ∀ j, |bias t w j| ≤ b := by
    apply ae_all_iff.mpr
    intro t
    by_cases ht : t∈Finset.Icc 1 T
    · exact (ae_all_iff.mpr (hbias t ht)).mono fun w hw _ => hw
    · exact .of_forall fun w ht' => (ht ht').elim
  have hconst := hedge_collect_constants H η B σ b (T:ℝ) L (√((T:ℝ)*L))
    hH hη.le hB hσ hb (Nat.cast_nonneg _) hL.le (Real.sqrt_nonneg _) hηB
  have hsub : ∀ᵐ w ∂μ, w ∈ {w | ¬ (∑ t ∈ Finset.Icc 1 T, c t w ⬝ᵥ p t w)-
      minOver (fun j => ∑ t ∈ Finset.Icc 1 T, c t w j)  ≤ 
        12*(H+η*σ^2*T+σ*√((T:ℝ)*L)+B*L+b*T)} → w ∈ E∪W∪⋃ j, C j := by
    filter_upwards [hchatAll,hbiasAll] with w hchatw hbiasw
    intro hfail
    by_cases hEg : (∑ t ∈ Finset.Icc 1 T, feedbackEnergy chat η t w) ≤ V
    · by_cases hWg : (∑ t ∈ Finset.Icc 1 T, weightedNoise μ F chat η t w) ≤ N
      · by_cases hCg : ∀ j, (∑ t ∈ Finset.Icc 1 T, ξ t w j) ≤ N
        · exfalso
          apply hfail
          have hobs := hedge_feedback_regret (fun t => chat t w) T η B hη hB hηB
            (fun t ht => hchatw t ht)
          have hweighted : -(∑ t ∈ Finset.Icc 1 T, ξ t w ⬝ᵥ p t w) ≤ N := by
            simpa only [weightedNoise,Finset.sum_neg_distrib,dotProduct,mul_comm] using hWg
          have hreg := regret_transfer (fun t => c t w) (fun t => chat t w) (fun t => ξ t w)
            (fun t => bias t w) (fun t => p t w) T b
            (H+η*∑ t ∈ Finset.Icc 1 T, feedbackEnergy chat η t w) N
            (fun t ht => softmax_simplex _)
            (fun t ht => by ext j; dsimp [ξ,bias,centeredFeedback]; ring)
            (fun t ht => hbiasw t ht) hobs hweighted hCg
          have hA := mul_le_mul_of_nonneg_left hEg hη.le
          dsimp only [V,N] at *
          linarith
        · obtain ⟨j,hj⟩ := not_forall.mp hCg
          exact Or.inr (Set.mem_iUnion.mpr ⟨j,hj⟩)
      · exact Or.inl (Or.inr hWg)
    · exact Or.inl (Or.inl hEg)
  have hexp : Real.exp (-L)=δ/(4*((m:ℝ)+1)) := by
    dsimp [L]
    rw [Real.exp_neg,Real.exp_log (by positivity)]
    field_simp
  have hcount : ((m+2:ℕ):ℝ)*Real.exp (-L) ≤ δ := by
    rw [hexp,←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 4*((m:ℝ)+1))).mpr
    push_cast
    nlinarith
  calc
    _  ≤  μ (E∪W∪⋃ j, C j) := measure_mono_ae hsub
    _  ≤  μ (E∪W)+μ (⋃ j, C j) := measure_union_le _ _
    _  ≤  (μ E+μ W)+∑ j, μ (C j) := add_le_add (measure_union_le _ _)
      (by simpa only [tsum_fintype] using measure_iUnion_le C)
    _  ≤  (α+α)+∑ _j : Fin m, α := add_le_add (add_le_add hE hW)
      (Finset.sum_le_sum (fun j _ => hC j))
    _ = ((m+2:ℕ):ENNReal)*α := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring
    _ = ENNReal.ofReal (((m+2:ℕ):ℝ)*Real.exp (-L)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      simp only [ENNReal.ofReal_natCast,α]
    _  ≤  _ := ENNReal.ofReal_le_ofReal hcount
end SparseSDP.TwoSided

open SparseSDP.TwoSided in
theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
      (𝒢 : Filtration ℕ mΩ) (T m : ℕ) [NeZero m] (c chat : ℕ → Ω → Vec m)
      (B σ b ηy δF : ℝ), 0 ≤ B → 0 ≤ σ → 0 ≤ b → 0 < ηy → ηy * B ≤ 1 → 0 < δF → δF < 1 →
      (∀ t ∈ Finset.Icc 1 T, ∀ j, Measurable[𝒢 t] fun w => chat t w j) →
      (∀ t ∈ Finset.Icc 1 T, ∀ j, Measurable[𝒢 (t - 1)] fun w => c t w j) →
      (∀ t ∈ Finset.Icc 1 T, ∀ j, ∀ᵐ w ∂μ, |chat t w j| ≤ B) →
      (∀ t ∈ Finset.Icc 1 T, ∀ j, ∀ᵐ w ∂μ,
        (μ[fun w' => chat t w' j ^ 2 | 𝒢 (t - 1)]) w ≤ σ ^ 2) →
      (∀ t ∈ Finset.Icc 1 T, ∀ j, ∀ᵐ w ∂μ,
        |(μ[fun w' => chat t w' j | 𝒢 (t - 1)]) w - c t w j| ≤ b) →
      μ {w | ¬ ∑ t ∈ Finset.Icc 1 T, (c t w ⬝ᵥ expWeights ηy (fun τ => chat τ w) t) -
            minOver (fun j => ∑ t ∈ Finset.Icc 1 T, c t w j) ≤
          C * (Real.log (2 * m) / ηy + ηy * σ ^ 2 * T +
            σ * √(T * Real.log (4 * (m + 1) / δF)) +
            B * Real.log (4 * (m + 1) / δF) + b * T)} ≤ ENNReal.ofReal δF  := by
  refine ⟨12,by norm_num,?_⟩
  exact stochastic_hedge

