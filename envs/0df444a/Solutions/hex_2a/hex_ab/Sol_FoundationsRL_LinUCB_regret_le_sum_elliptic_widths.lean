-- Prove2me | solution 1 for FoundationsRL.LinUCB.regret_le_sum_elliptic_widths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:22:08.062369+00:00
-- url     : https://prove2.me/submissions/61d23915-8dbc-499e-a8f5-5a1a3c2537a4

import Mathlib
import Definitions.hex_cc.hex_0b.Def_FoundationsRL_LinUCB_regret
import Definitions.hex_f8.hex_c7.Def_FoundationsRL_LinUCB_IsLinUCB
import Definitions.hex_82.hex_89.Def_FoundationsRL_LinUCB_LinearSetting

open MeasureTheory ProbabilityTheory Matrix FoundationsRL.LinUCB

theorem X10RW.quad_formula {d : ℕ} (s : Finset ℕ) (a : ℕ → Fin d → ℝ) (x y : Fin d → ℝ) :
    x ⬝ᵥ ((∑ i ∈ s, vecMulVec (a i) (a i) + 1) *ᵥ y) =
      ∑ i ∈ s, (x ⬝ᵥ a i) * (a i ⬝ᵥ y) + x ⬝ᵥ y := by
  rw [add_mulVec, one_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]; ring

theorem X10RW.dot_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem X10RW.sym_of {d : ℕ} (s : Finset ℕ) (a : ℕ → Fin d → ℝ) (x y : Fin d → ℝ) :
    x ⬝ᵥ ((∑ i ∈ s, vecMulVec (a i) (a i) + 1) *ᵥ y) =
      y ⬝ᵥ ((∑ i ∈ s, vecMulVec (a i) (a i) + 1) *ᵥ x) := by
  rw [X10RW.quad_formula, X10RW.quad_formula, dotProduct_comm x y]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm x (a i), dotProduct_comm (a i) y]; ring

theorem X10RW.coer_of {d : ℕ} (s : Finset ℕ) (a : ℕ → Fin d → ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ x ≤ x ⬝ᵥ ((∑ i ∈ s, vecMulVec (a i) (a i) + 1) *ᵥ x) := by
  rw [X10RW.quad_formula]
  have : 0 ≤ ∑ i ∈ s, (x ⬝ᵥ a i) * (a i ⬝ᵥ x) :=
    Finset.sum_nonneg fun i _ => by rw [dotProduct_comm (a i) x]; exact mul_self_nonneg _
  linarith

theorem X10RW.det_ne {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hcoer : ∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ (S *ᵥ x)) : IsUnit S.det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h
  have h1 := hcoer v
  rw [hv, dotProduct_zero] at h1
  have h2 : v ⬝ᵥ v = 0 := le_antisymm h1 (X10RW.dot_self_nonneg v)
  exact hv0 (dotProduct_self_eq_zero.1 h2)

theorem X10RW.inv_quad {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hcoer : ∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ (S *ᵥ x)) (v : Fin d → ℝ) :
    S *ᵥ (S⁻¹ *ᵥ v) = v ∧
      ellipNormSq S⁻¹ v = (S⁻¹ *ᵥ v) ⬝ᵥ (S *ᵥ (S⁻¹ *ᵥ v)) := by
  have hdet := X10RW.det_ne S hcoer
  have hSu : S *ᵥ (S⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  refine ⟨hSu, ?_⟩
  unfold ellipNormSq
  rw [hSu, dotProduct_comm]

theorem X10RW.einv_nonneg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hcoer : ∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ (S *ᵥ x)) (v : Fin d → ℝ) : 0 ≤ ellipNormSq S⁻¹ v := by
  rw [(X10RW.inv_quad S hcoer v).2]
  exact le_trans (X10RW.dot_self_nonneg _) (hcoer _)

theorem X10RW.discr (a b c : ℝ) (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 ≤ a - 2 * t * b + t ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  rcases hc.eq_or_lt with hc0 | hcpos
  · have hb : b = 0 := by
      by_contra hb
      have := h ((a + 1) / (2 * b))
      rw [← hc0] at this
      have e : a - 2 * ((a + 1) / (2 * b)) * b + ((a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp; ring
      linarith
    rw [hb, ← hc0]; simp
  · have := h (b / c)
    have e : a - 2 * (b / c) * b + (b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp; ring
    rw [e] at this
    have : b ^ 2 / c ≤ a := by linarith
    rwa [div_le_iff₀ hcpos] at this

theorem X10RW.cs {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hsym : ∀ x y, x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x))
    (hcoer : ∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ (S *ᵥ x)) (w v : Fin d → ℝ) :
    (w ⬝ᵥ v) ^ 2 ≤ ellipNormSq S w * ellipNormSq S⁻¹ v := by
  obtain ⟨hSu, h2⟩ := X10RW.inv_quad S hcoer v
  set u := S⁻¹ *ᵥ v
  have h1 : w ⬝ᵥ v = w ⬝ᵥ (S *ᵥ u) := by rw [hSu]
  rw [h1, h2]
  unfold ellipNormSq
  apply X10RW.discr
  · exact le_trans (X10RW.dot_self_nonneg _) (hcoer _)
  · intro t
    have hq := le_trans (X10RW.dot_self_nonneg _) (hcoer (w - t • u))
    have hexp : (w - t • u) ⬝ᵥ (S *ᵥ (w - t • u)) =
        w ⬝ᵥ (S *ᵥ w) - 2 * t * (w ⬝ᵥ (S *ᵥ u)) + t ^ 2 * (u ⬝ᵥ (S *ᵥ u)) := by
      simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]
      rw [hsym u w]; ring
    linarith

theorem X10RW.lin_le {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hsym : ∀ x y, x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x))
    (hcoer : ∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ (S *ᵥ x)) (θhat θ v : Fin d → ℝ) (ρsq : ℝ)
    (hθ : ellipNormSq S (θ - θhat) ≤ ρsq) :
    θ ⬝ᵥ v ≤ θhat ⬝ᵥ v + Real.sqrt ρsq * Real.sqrt (ellipNormSq S⁻¹ v) := by
  have hcs := X10RW.cs S hsym hcoer (θ - θhat) v
  have he := X10RW.einv_nonneg S hcoer v
  have hle : (θ - θhat) ⬝ᵥ v ≤
      Real.sqrt (ellipNormSq S (θ - θhat)) * Real.sqrt (ellipNormSq S⁻¹ v) := by
    rw [← Real.sqrt_mul' _ he]
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)
  have h3 : Real.sqrt (ellipNormSq S (θ - θhat)) * Real.sqrt (ellipNormSq S⁻¹ v) ≤
      Real.sqrt ρsq * Real.sqrt (ellipNormSq S⁻¹ v) :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hθ) (Real.sqrt_nonneg _)
  rw [sub_dotProduct] at hle
  linarith

theorem X10RW.ucb_le {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hsym : ∀ x y, x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x))
    (hcoer : ∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ (S *ᵥ x)) (θhat v : Fin d → ℝ) (ρsq : ℝ) (hρ : 0 ≤ ρsq) :
    ucbValue S θhat ρsq v ≤ θhat ⬝ᵥ v + Real.sqrt ρsq * Real.sqrt (ellipNormSq S⁻¹ v) := by
  unfold ucbValue
  apply csSup_le
  · exact ⟨θhat ⬝ᵥ v, θhat, by simp [ellipNormSq]; exact hρ, rfl⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact X10RW.lin_le S hsym hcoer θhat θ v ρsq hθ

theorem X10RW.le_ucb {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hsym : ∀ x y, x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x))
    (hcoer : ∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ (S *ᵥ x)) (θhat θ v : Fin d → ℝ) (ρsq : ℝ)
    (hθ : ellipNormSq S (θ - θhat) ≤ ρsq) :
    θ ⬝ᵥ v ≤ ucbValue S θhat ρsq v := by
  unfold ucbValue
  refine le_csSup ⟨θhat ⬝ᵥ v + Real.sqrt ρsq * Real.sqrt (ellipNormSq S⁻¹ v), ?_⟩ ⟨θ, hθ, rfl⟩
  rintro _ ⟨θ', h', rfl⟩
  exact X10RW.lin_le S hsym hcoer θhat θ' v ρsq h'

theorem X10RW.ellip_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) :
    ellipNormSq S (a - b) = ellipNormSq S (b - a) := by
  unfold ellipNormSq
  rw [← neg_sub b a, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

theorem X10RW.sum_sqrt_le (T : ℕ) (e : ℕ → ℝ) (he : ∀ t, 0 ≤ e t) :
    ∑ t ∈ Finset.range T, Real.sqrt (e t) ≤ Real.sqrt (T * ∑ t ∈ Finset.range T, e t) := by
  apply Real.le_sqrt_of_sq_le
  have := sq_sum_le_card_mul_sum_sq (s := Finset.range T) (f := fun t => Real.sqrt (e t))
  simp only [Finset.card_range] at this
  have h2 : ∑ t ∈ Finset.range T, Real.sqrt (e t) ^ 2 = ∑ t ∈ Finset.range T, e t :=
    Finset.sum_congr rfl fun t _ => Real.sq_sqrt (he t)
  rw [h2] at this
  exact this

theorem solution {Ω X Act : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] [MeasurableSpace Act] (P : Measure Ω) [IsProbabilityMeasure P]
    (Mstar : Kernel (X × Act) ℝ) [IsMarkovKernel Mstar] {d : ℕ}
    (Θ : Set (Fin d → ℝ)) (ϕ : X → Act → Fin d → ℝ) (θstar : Fin d → ℝ)
    (hset : LinearSetting Mstar Θ ϕ θstar)
    (β : ℝ) (hβ : 0 ≤ β) (T : ℕ) (R : ContextualBanditRun P Mstar)
    (thetaHat : ℕ → Ω → Fin d → ℝ) (hrun : IsLinUCB Θ ϕ β T R thetaHat) (ω : Ω)
    (hconf : ∀ t < T,
      ellipNormSq (designMatrix ϕ R t ω) (θstar - thetaHat t ω) ≤ 16 * β + 4) :
    regret R T ω ≤
        2 * Real.sqrt (16 * β + 4) * ∑ t ∈ Finset.range T,
          Real.sqrt (ellipNormSq (designMatrix ϕ R t ω)⁻¹ (ϕ (R.x t ω) (R.act t ω))) ∧
      2 * Real.sqrt (16 * β + 4) * ∑ t ∈ Finset.range T,
          Real.sqrt (ellipNormSq (designMatrix ϕ R t ω)⁻¹ (ϕ (R.x t ω) (R.act t ω))) ≤
        2 * Real.sqrt ((16 * β + 4) * T * ∑ t ∈ Finset.range T,
          ellipNormSq (designMatrix ϕ R t ω)⁻¹ (ϕ (R.x t ω) (R.act t ω))) := by
  have hρ : 0 ≤ 16 * β + 4 := by linarith
  have hsymS : ∀ t, ∀ x y, x ⬝ᵥ (designMatrix ϕ R t ω *ᵥ y) =
      y ⬝ᵥ (designMatrix ϕ R t ω *ᵥ x) := fun t x y => by
    unfold designMatrix; exact X10RW.sym_of _ _ x y
  have hcoerS : ∀ t, ∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ (designMatrix ϕ R t ω *ᵥ x) := fun t x => by
    unfold designMatrix; exact X10RW.coer_of _ _ x
  have hmr : ∀ x a, meanReward Mstar x a = θstar ⬝ᵥ ϕ x a := hset.realizable
  constructor
  · unfold regret
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht' : t < T := Finset.mem_range.1 ht
    set S := designMatrix ϕ R t ω
    set x := R.x t ω
    set θh := thetaHat t ω
    set e := ellipNormSq S⁻¹ (ϕ x (R.act t ω))
    have hint : ∫ a, meanReward Mstar x a ∂(R.p t ω) = θstar ⬝ᵥ ϕ x (R.act t ω) := by
      rw [hrun.dirac t ht' ω, integral_dirac', hmr]
      have hϕx : Measurable fun a => ϕ x a :=
        hset.measurable_feature.comp (measurable_prodMk_left (m := inferInstance))
      have : Measurable fun a => meanReward Mstar x a := by
        have heq : (fun a => meanReward Mstar x a) = fun a => ∑ i, θstar i * ϕ x a i := by
          funext a; rw [hmr]; rfl
        rw [heq]
        exact Finset.measurable_sum _ fun i _ =>
          measurable_const.mul ((measurable_pi_apply i).comp hϕx)
      exact this.stronglyMeasurable
    rw [hint]
    have : Nonempty Act := ⟨R.act t ω⟩
    have hsup : (⨆ a : Act, meanReward Mstar x a) ≤
        θh ⬝ᵥ ϕ x (R.act t ω) + Real.sqrt (16 * β + 4) * Real.sqrt e := by
      apply ciSup_le
      intro a
      rw [hmr]
      calc θstar ⬝ᵥ ϕ x a ≤ ucbValue S θh (16 * β + 4) (ϕ x a) :=
            X10RW.le_ucb S (hsymS t) (hcoerS t) θh θstar _ _ (hconf t ht')
        _ ≤ ucbValue S θh (16 * β + 4) (ϕ x (R.act t ω)) := hrun.act_max t ht' ω a
        _ ≤ _ := X10RW.ucb_le S (hsymS t) (hcoerS t) θh _ _ hρ
    have h2 : θh ⬝ᵥ ϕ x (R.act t ω) ≤
        θstar ⬝ᵥ ϕ x (R.act t ω) + Real.sqrt (16 * β + 4) * Real.sqrt e := by
      apply X10RW.lin_le S (hsymS t) (hcoerS t) θstar θh _ _
      rw [X10RW.ellip_neg]; exact hconf t ht'
    linarith
  · have he : ∀ t, 0 ≤ ellipNormSq (designMatrix ϕ R t ω)⁻¹ (ϕ (R.x t ω) (R.act t ω)) :=
      fun t => X10RW.einv_nonneg _ (hcoerS t) _
    have hs := X10RW.sum_sqrt_le T _ he
    rw [mul_assoc (16 * β + 4), Real.sqrt_mul hρ, mul_assoc 2]
    gcongr
