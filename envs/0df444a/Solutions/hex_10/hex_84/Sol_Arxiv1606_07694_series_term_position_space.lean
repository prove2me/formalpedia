-- Prove2me | solution 1 for Arxiv1606_07694.series_term_position_space
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T20:30:51.467379+00:00
-- url     : https://prove2.me/submissions/d58aea73-399a-47dc-a56b-c2c606b9d782

import Mathlib
import Definitions.hex_d9.hex_26.Def_Arxiv1606_07694_Basic

open MeasureTheory Complex
open scoped FourierTransform LineDeriv
open Arxiv1606_07694

private noncomputable def toComplex (h : SchwartzMap Vec2 ℝ) : SchwartzMap Vec2 ℂ :=
  h.postcompCLM Complex.ofRealCLM

private noncomputable def eVec (μ : Fin 2) : Vec2 :=
  EuclideanSpace.single μ (1 : ℝ)

private noncomputable def FT (f : SchwartzMap Vec2 ℂ) (k : Vec2) : ℂ :=
  ∫ x : Vec2, Complex.exp (-(I * (inner ℝ k x : ℂ))) * f x

private lemma FT_toComplex (h : SchwartzMap Vec2 ℝ) (k : Vec2) :
    FT (toComplex h) k = heightFT h k := rfl

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_ofReal (r : ℝ) : ‖Complex.exp (-(I * (r : ℂ)))‖ = 1 := by
  have h : -(I * (r : ℂ)) = ((-r : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma FT_eq_fourier (f : SchwartzMap Vec2 ℂ) (k : Vec2) :
    FT f k = (𝓕 f) ((2 * Real.pi)⁻¹ • k) := by
  change ∫ x : Vec2, Complex.exp (-(I * (inner ℝ k x : ℂ))) * f x =
    𝓕 (f : Vec2 → ℂ) ((2 * Real.pi)⁻¹ • k)
  rw [Real.fourier_eq]
  congr 1; ext x
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hexp : ↑(2 * Real.pi * -inner ℝ x ((2 * Real.pi)⁻¹ • k)) * I =
      -(I * (inner ℝ k x : ℂ)) := by
    rw [inner_smul_right, real_inner_comm]
    have h1 : 2 * Real.pi * -((2 * Real.pi)⁻¹ * inner ℝ k x) = -inner ℝ k x := by
      field_simp [hpi]
    rw [h1]
    push_cast
    ring
  rw [hexp]

private lemma continuous_FT (f : SchwartzMap Vec2 ℂ) : Continuous (FT f) := by
  have h : FT f = fun k => (𝓕 f) ((2 * Real.pi)⁻¹ • k) := funext (FT_eq_fourier f)
  rw [h]
  exact (𝓕 f).continuous.comp (continuous_const_smul _)

private lemma integrable_FT (f : SchwartzMap Vec2 ℂ) : Integrable (FT f) := by
  have h : FT f = fun k => (𝓕 f) ((2 * Real.pi)⁻¹ • k) := funext (FT_eq_fourier f)
  rw [h]
  exact (𝓕 f).integrable.comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ 0)

private lemma norm_FT_le (f : SchwartzMap Vec2 ℂ) (k : Vec2) :
    ‖FT f k‖ ≤ ∫ x : Vec2, ‖f x‖ := by
  unfold FT
  calc ‖∫ x : Vec2, Complex.exp (-(I * (inner ℝ k x : ℂ))) * f x‖
      ≤ ∫ x : Vec2, ‖Complex.exp (-(I * (inner ℝ k x : ℂ))) * f x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : Vec2, ‖f x‖ := by
        congr 1; ext x
        rw [norm_mul, norm_exp_neg_I_ofReal, one_mul]

private lemma fourier_inversion_FT (f : SchwartzMap Vec2 ℂ) (x : Vec2) :
    f x = (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹ *
      ∫ k : Vec2, Complex.exp (I * (inner ℝ k x : ℂ)) * FT f k := by
  have hinv : 𝓕⁻ (𝓕 (f : Vec2 → ℂ)) x = f x :=
    congr_fun (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) x
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have hpi_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_ne
  let G : Vec2 → ℂ := fun w => Real.fourierChar (inner ℝ x w) • (𝓕 f) w
  have hfun : (fun k : Vec2 => Complex.exp (I * (inner ℝ k x : ℂ)) * FT f k) =
      fun k : Vec2 => G ((2 * Real.pi)⁻¹ • k) := by
    ext k
    dsimp only [G]
    rw [FT_eq_fourier, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have hexp : ↑(2 * Real.pi * inner ℝ x ((2 * Real.pi)⁻¹ • k)) * I =
        I * (inner ℝ k x : ℂ) := by
      rw [inner_smul_right, real_inner_comm]
      have h1 : 2 * Real.pi * ((2 * Real.pi)⁻¹ * inner ℝ k x) = inner ℝ k x := by
        field_simp [hpi_ne]
      rw [h1]
      ring
    rw [hexp]
  have hch : ∫ k : Vec2, Complex.exp (I * (inner ℝ k x : ℂ)) * FT f k =
      ((2 * Real.pi : ℝ) ^ 2 : ℝ) • 𝓕⁻ (𝓕 (f : Vec2 → ℂ)) x := by
    rw [hfun, Measure.integral_comp_smul (μ := volume) (f := G) (R := (2 * Real.pi)⁻¹), Real.fourierInv_eq]
    have hfin : Module.finrank ℝ Vec2 = 2 := by
      simp [Vec2]
    rw [hfin]
    have hscale : |((2 * Real.pi)⁻¹ ^ 2)⁻¹| = (2 * Real.pi) ^ 2 := by
      rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
    rw [hscale]
    congr 1; congr 1; ext v
    simp [G, real_inner_comm]
    rfl
  rw [hch, hinv, Complex.real_smul]
  push_cast
  field_simp [hpi_c]

private lemma FT_lineDeriv (f : SchwartzMap Vec2 ℂ) (μ : Fin 2) (k : Vec2) :
    FT (∂_{eVec μ} f) k = I * (k μ : ℂ) * FT f k := by
  rw [FT_eq_fourier, FT_eq_fourier]
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have htemp : Function.HasTemperateGrowth (fun x : Vec2 => inner ℝ x (eVec μ)) := by fun_prop
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp]
  have hinner : inner ℝ ((2 * Real.pi)⁻¹ • k) (eVec μ) = (2 * Real.pi)⁻¹ * k μ := by
    rw [inner_smul_left]
    simp [eVec, EuclideanSpace.inner_single_right]
  rw [hinner, smul_eq_mul, Complex.real_smul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  field_simp [hpi]

private lemma lineDeriv_toComplex (h : SchwartzMap Vec2 ℝ) (μ : Fin 2) (x : Vec2) :
    (∂_{eVec μ} (toComplex h)) x = (heightPartial h μ x : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : HasFDerivAt (fun y : Vec2 => (toComplex h) y)
      (Complex.ofRealCLM.comp (fderiv ℝ (h : Vec2 → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (h.hasFDerivAt x)
  rw [hf.fderiv]
  rfl

private lemma position_eq_momentum_integral (m : ℕ) (f : Fin (m + 1) → SchwartzMap Vec2 ℂ)
    (k k0 : Vec2) :
    ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * (∏ r : Fin (m + 1), f r x) =
    (((2 * Real.pi : ℝ) : ℂ) ^ (2 * m))⁻¹ *
      ∫ κ : Fin m → Vec2, (∏ r : Fin m, FT (f (Fin.castSucc r)) (κ r)) *
        FT (f (Fin.last m)) (k - k0 - ∑ r, κ r) := by
  have hstep1 : ∀ x : Vec2,
      Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * (∏ r : Fin (m + 1), f r x) =
      (((2 * Real.pi : ℝ) : ℂ) ^ (2 * m))⁻¹ *
        ∫ κ : Fin m → Vec2,
          (Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * f (Fin.last m) x) *
            ∏ r : Fin m, (Complex.exp (I * (inner ℝ (κ r) x : ℂ)) * FT (f r.castSucc) (κ r)) := by
    intro x
    rw [Fin.prod_univ_castSucc]
    have hinv : ∏ r : Fin m, f r.castSucc x =
        (((2 * Real.pi : ℝ) : ℂ) ^ (2 * m))⁻¹ *
          ∏ r : Fin m, ∫ u : Vec2, Complex.exp (I * (inner ℝ u x : ℂ)) * FT (f r.castSucc) u := by
      conv_lhs =>
        arg 2; ext r
        rw [fourier_inversion_FT (f r.castSucc) x]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← inv_pow, ← pow_mul, inv_pow]
    rw [hinv, ← integral_fin_nat_prod_volume_eq_prod]
    calc Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
          ((((2 * Real.pi : ℝ) : ℂ) ^ (2 * m))⁻¹ *
            (∫ κ : Fin m → Vec2,
              ∏ r : Fin m, (Complex.exp (I * (inner ℝ (κ r) x : ℂ)) * FT (f r.castSucc) (κ r))) *
            f (Fin.last m) x)
        = (((2 * Real.pi : ℝ) : ℂ) ^ (2 * m))⁻¹ *
          ((Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * f (Fin.last m) x) *
            ∫ κ : Fin m → Vec2,
              ∏ r : Fin m, (Complex.exp (I * (inner ℝ (κ r) x : ℂ)) * FT (f r.castSucc) (κ r))) := by
          ring
      _ = _ := by rw [← integral_const_mul]
  simp_rw [hstep1]
  rw [integral_const_mul]
  congr 1
  have hint_joint : Integrable (Function.uncurry fun (x : Vec2) (κ : Fin m → Vec2) =>
      (Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * f (Fin.last m) x) *
        ∏ r : Fin m, (Complex.exp (I * (inner ℝ (κ r) x : ℂ)) * FT (f r.castSucc) (κ r))) := by
    have hbound : Integrable (fun p : Vec2 × (Fin m → Vec2) =>
        ‖f (Fin.last m) p.1‖ * ∏ r : Fin m, ‖FT (f r.castSucc) (p.2 r)‖) :=
      Integrable.mul_prod (f (Fin.last m)).integrable.norm
        (Integrable.fin_nat_prod (fun r => (integrable_FT (f r.castSucc)).norm))
    refine hbound.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hcont : Continuous (fun p : Vec2 × (Fin m → Vec2) =>
          (Complex.exp (I * (inner ℝ (k0 - k) p.1 : ℂ)) * f (Fin.last m) p.1) *
            ∏ r : Fin m, (Complex.exp (I * (inner ℝ (p.2 r) p.1 : ℂ)) * FT (f r.castSucc) (p.2 r))) := by
        refine Continuous.mul ?_ ?_
        · refine Continuous.mul ?_ ((f (Fin.last m)).continuous.comp continuous_fst)
          exact Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_fst)))
        · refine continuous_finsetProd _ fun r _ => Continuous.mul ?_ ?_
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (((continuous_apply r).comp continuous_snd).inner continuous_fst)))
          · exact (continuous_FT (f r.castSucc)).comp ((continuous_apply r).comp continuous_snd)
      exact hcont.aestronglyMeasurable
    · dsimp only [Function.uncurry]
      simp only [norm_mul, norm_exp_I_ofReal, one_mul, norm_prod]
      exact le_rfl
  rw [integral_integral_swap hint_joint]
  congr 1; ext κ
  have hinner_eq : ∀ x : Vec2,
      (Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * f (Fin.last m) x) *
        ∏ r : Fin m, (Complex.exp (I * (inner ℝ (κ r) x : ℂ)) * FT (f r.castSucc) (κ r)) =
      (∏ r : Fin m, FT (f r.castSucc) (κ r)) *
        (Complex.exp (-(I * (inner ℝ (k - k0 - ∑ r, κ r) x : ℂ))) * f (Fin.last m) x) := by
    intro x
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hexp : Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
        Complex.exp (∑ r : Fin m, I * (inner ℝ (κ r) x : ℂ)) =
        Complex.exp (-(I * (inner ℝ (k - k0 - ∑ r, κ r) x : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← sum_inner, inner_sub_left, inner_sub_left,
        inner_sub_left]
      push_cast
      ring
    calc (Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * f (Fin.last m) x) *
          (Complex.exp (∑ r : Fin m, I * (inner ℝ (κ r) x : ℂ)) *
            ∏ r : Fin m, FT (f r.castSucc) (κ r))
        = (∏ r : Fin m, FT (f r.castSucc) (κ r)) *
          ((Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
            Complex.exp (∑ r : Fin m, I * (inner ℝ (κ r) x : ℂ))) * f (Fin.last m) x) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hinner_eq]
  rw [integral_const_mul]
  rfl

private lemma integrable_momentum_prod (m : ℕ) (f : Fin (m + 1) → SchwartzMap Vec2 ℂ) (k k0 : Vec2) :
    Integrable (fun κ : Fin m → Vec2 =>
      (∏ r : Fin m, FT (f r.castSucc) (κ r)) * FT (f (Fin.last m)) (k - k0 - ∑ r, κ r)) := by
  let C : ℝ := ∫ x : Vec2, ‖f (Fin.last m) x‖
  have hbound : Integrable (fun κ : Fin m → Vec2 =>
      C * ∏ r : Fin m, ‖FT (f r.castSucc) (κ r)‖) :=
    (Integrable.fin_nat_prod (fun r => (integrable_FT (f r.castSucc)).norm)).const_mul C
  refine hbound.mono' ?_ (Filter.Eventually.of_forall fun κ => ?_)
  · have hcont : Continuous (fun κ : Fin m → Vec2 =>
        (∏ r : Fin m, FT (f r.castSucc) (κ r)) * FT (f (Fin.last m)) (k - k0 - ∑ r, κ r)) := by
      refine Continuous.mul ?_ ?_
      · exact continuous_finsetProd _ fun r _ => (continuous_FT _).comp (continuous_apply r)
      · exact (continuous_FT _).comp (continuous_const.sub (continuous_finsetSum _ fun r _ =>
          continuous_apply r))
    exact hcont.aestronglyMeasurable
  · rw [norm_mul, norm_prod, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_FT_le _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

private lemma sum_card_Ioi_complex (n : ℕ) :
    (∑ i : Fin n, ((Finset.Ioi i).card : ℂ)) = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (n + 1))).card = n := by
      have : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.erase 0 := by
        ext x; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hsucc : ∀ i : Fin n, (Finset.Ioi i.succ).card = (Finset.Ioi i).card := by
      intro i
      have hmap : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb n) := by
        ext x
        cases x using Fin.cases with
        | zero => simp
        | succ j => simp [Fin.succ_lt_succ_iff]
      rw [hmap, Finset.card_map]
    simp_rw [hsucc]
    rw [h0, ih]
    push_cast
    ring

theorem solution (h : SchwartzMap Vec2 ℝ) (k k0 : Vec2) (a : ℂ)
    (Dm : Matrix (Fin 2) (Fin 2) ℂ) :
    seriesTerm h k k0 0 (truncPoly a Dm) = a * heightFT h (k - k0) ∧
    ∀ m : ℕ, seriesTerm h k k0 (m + 1) (truncPoly a Dm) =
      ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
        (a * (h x : ℂ) ^ (m + 2) / ((m + 2).factorial : ℂ) +
          (h x : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
            ∑ μ, ∑ ν, Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) := by
  constructor
  · unfold seriesTerm truncPoly crossSum
    have hvol : (volume : Measure (Fin 0 → Vec2)).real Set.univ = 1 := by
      rw [measureReal_def]
      change (Measure.pi (fun _ : Fin 0 => (volume : Measure Vec2)) Set.univ).toReal = 1
      rw [Measure.pi_empty_univ]
      simp
    simp [hvol, mul_comm]
  · intro m
    let hC : SchwartzMap Vec2 ℂ := toComplex h
    let dhC : Fin 2 → SchwartzMap Vec2 ℂ := fun μ => ∂_{eVec μ} hC
    -- Master formula for h^(m+2)
    have htermA : (((2 * Real.pi : ℝ) : ℂ) ^ (2 * (m + 1)))⁻¹ *
        ∫ κ : Fin (m + 1) → Vec2,
          (∏ r : Fin (m + 1), heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) =
        ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * (h x : ℂ) ^ (m + 2) := by
      have hpos := position_eq_momentum_integral (m + 1) (fun _ => hC) k k0
      simp_rw [hC, FT_toComplex] at hpos
      rw [← hpos]
      congr 1; ext x
      simp [toComplex, Finset.prod_const]
    -- Master formula for each pair i < j and μ, ν
    have htermD : ∀ (i j : Fin (m + 2)), i < j → ∀ (μ ν : Fin 2),
        (((2 * Real.pi : ℝ) : ℂ) ^ (2 * (m + 1)))⁻¹ *
          ∫ κ : Fin (m + 1) → Vec2,
            (∏ r : Fin (m + 1), heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) *
              ((Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) i μ : ℂ) *
                (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) j ν : ℂ)) =
        -(∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
            ((h x : ℂ) ^ m * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) := by
      intro i j hij μ ν
      have hij_ne : i ≠ j := hij.ne
      let f : Fin (m + 2) → SchwartzMap Vec2 ℂ := fun r =>
        if r = i then dhC μ else if r = j then dhC ν else hC
      have hpos := position_eq_momentum_integral (m + 1) f k k0
      -- Simplify LHS of hpos
      have hlhs : ∀ x : Vec2, ∏ r : Fin (m + 2), f r x =
          (h x : ℂ) ^ m * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ) := by
        intro x
        rw [← Finset.mul_prod_erase Finset.univ (fun r => f r x) (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun r => f r x) hj_mem]
        have hrest : ∏ r ∈ (Finset.univ.erase i).erase j, f r x = (h x : ℂ) ^ m := by
          have hconst : ∀ r ∈ (Finset.univ.erase i).erase j, f r x = (h x : ℂ) := by
            intro r hr
            have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
            have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            simp [f, hri, hrj, hC, toComplex]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const]
          have hcard : ((Finset.univ.erase i).erase j).card = m := by
            rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
            omega
          rw [hcard]
        rw [hrest]
        have hfi : f i x = (heightPartial h μ x : ℂ) := by
          simp [f, dhC, hC, lineDeriv_toComplex]
        have hfj : f j x = (heightPartial h ν x : ℂ) := by
          simp [f, hij_ne.symm, dhC, hC, lineDeriv_toComplex]
        rw [hfi, hfj]
        ring
      -- Simplify RHS of hpos
      have hrhs : ∀ κ : Fin (m + 1) → Vec2,
          (∏ r : Fin (m + 1), FT (f r.castSucc) (κ r)) *
            FT (f (Fin.last (m + 1))) (k - k0 - ∑ r, κ r) =
          -((∏ r : Fin (m + 1), heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) *
            ((Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) i μ : ℂ) *
              (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) j ν : ℂ))) := by
        intro κ
        let κfull : Fin (m + 2) → Vec2 := Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r)
        have hprod1 : (∏ r : Fin (m + 1), FT (f r.castSucc) (κ r)) *
            FT (f (Fin.last (m + 1))) (k - k0 - ∑ r, κ r) =
            ∏ r : Fin (m + 2), FT (f r) (κfull r) := by
          symm
          rw [Fin.prod_univ_castSucc]
          simp [κfull]
        have hprod2 : (∏ r : Fin (m + 1), heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) =
            ∏ r : Fin (m + 2), heightFT h (κfull r) := by
          symm
          rw [Fin.prod_univ_castSucc]
          simp [κfull]
        rw [hprod1, hprod2]
        rw [← Finset.mul_prod_erase Finset.univ (fun r => FT (f r) (κfull r)) (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun r => FT (f r) (κfull r)) hj_mem]
        rw [← Finset.mul_prod_erase Finset.univ (fun r => heightFT h (κfull r)) (Finset.mem_univ i)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun r => heightFT h (κfull r)) hj_mem]
        have hrest : ∏ r ∈ (Finset.univ.erase i).erase j, FT (f r) (κfull r) =
            ∏ r ∈ (Finset.univ.erase i).erase j, heightFT h (κfull r) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
          have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [f, hri, hrj, hC, FT_toComplex]
        have hfi : FT (f i) (κfull i) = I * (κfull i μ : ℂ) * heightFT h (κfull i) := by
          simp [f, dhC, FT_lineDeriv, FT_toComplex, hC]
        have hfj : FT (f j) (κfull j) = I * (κfull j ν : ℂ) * heightFT h (κfull j) := by
          simp [f, hij_ne.symm, dhC, FT_lineDeriv, FT_toComplex, hC]
        rw [hrest, hfi, hfj]
        have hI2 : I * I = -1 := Complex.I_mul_I
        linear_combination (heightFT h (κfull i) * heightFT h (κfull j) *
          (∏ x ∈ (Finset.univ.erase i).erase j, heightFT h (κfull x)) *
          (κfull i μ : ℂ) * (κfull j ν : ℂ)) * hI2
      simp_rw [hlhs] at hpos
      simp_rw [hrhs] at hpos
      rw [integral_neg, mul_neg] at hpos
      exact neg_eq_iff_eq_neg.mp hpos.symm
    -- Integrability of momentum terms
    have hint_A : Integrable (fun κ : Fin (m + 1) → Vec2 =>
        (∏ r : Fin (m + 1), heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) * a) := by
      simpa [FT_toComplex, hC] using (integrable_momentum_prod (m + 1) (fun _ => hC) k k0).mul_const a
    have hint_D_term : ∀ (i j : Fin (m + 2)), i < j → ∀ (μ ν : Fin 2),
        Integrable (fun κ : Fin (m + 1) → Vec2 =>
          (∏ r : Fin (m + 1), heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) *
            (Dm μ ν * (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) i μ : ℂ) *
              (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) j ν : ℂ))) := by
      intro i j hij μ ν
      have hij_ne : i ≠ j := hij.ne
      let f : Fin (m + 2) → SchwartzMap Vec2 ℂ := fun r =>
        if r = i then dhC μ else if r = j then dhC ν else hC
      have hbase := (integrable_momentum_prod (m + 1) f k k0).const_mul (-Dm μ ν)
      refine hbase.congr (Filter.Eventually.of_forall fun κ => ?_)
      dsimp only
      let κfull : Fin (m + 2) → Vec2 := Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r)
      have hprod1 : (∏ r : Fin (m + 1), FT (f r.castSucc) (κ r)) *
          FT (f (Fin.last (m + 1))) (k - k0 - ∑ r, κ r) =
          ∏ r : Fin (m + 2), FT (f r) (κfull r) := by
        symm; rw [Fin.prod_univ_castSucc]; simp [κfull]
      have hprod2 : (∏ r : Fin (m + 1), heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) =
          ∏ r : Fin (m + 2), heightFT h (κfull r) := by
        symm; rw [Fin.prod_univ_castSucc]; simp [κfull]
      rw [hprod1, hprod2]
      rw [← Finset.mul_prod_erase Finset.univ (fun r => FT (f r) (κfull r)) (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun r => FT (f r) (κfull r)) hj_mem]
      rw [← Finset.mul_prod_erase Finset.univ (fun r => heightFT h (κfull r)) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun r => heightFT h (κfull r)) hj_mem]
      have hrest : ∏ r ∈ (Finset.univ.erase i).erase j, FT (f r) (κfull r) =
          ∏ r ∈ (Finset.univ.erase i).erase j, heightFT h (κfull r) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [f, hri, hrj, hC, FT_toComplex]
      have hfi : FT (f i) (κfull i) = I * (κfull i μ : ℂ) * heightFT h (κfull i) := by
        simp [f, dhC, FT_lineDeriv, FT_toComplex, hC]
      have hfj : FT (f j) (κfull j) = I * (κfull j ν : ℂ) * heightFT h (κfull j) := by
        simp [f, hij_ne.symm, dhC, FT_lineDeriv, FT_toComplex, hC]
      rw [hrest, hfi, hfj]
      have hI2 : I * I = -1 := Complex.I_mul_I
      linear_combination -(Dm μ ν * heightFT h (κfull i) * heightFT h (κfull j) *
        (∏ x ∈ (Finset.univ.erase i).erase j, heightFT h (κfull x)) *
        (κfull i μ : ℂ) * (κfull j ν : ℂ)) * hI2
    -- Expand seriesTerm
    unfold seriesTerm truncPoly crossSum
    have hexpand : ∀ κ : Fin (m + 1) → Vec2,
        (∏ i, heightFT h (κ i)) * heightFT h (k - k0 - ∑ i, κ i) *
          (a - ∑ i, ∑ j ∈ Finset.Ioi i, ∑ μ, ∑ ν,
            Dm μ ν * (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) i μ : ℂ) *
              (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) j ν : ℂ)) =
        (∏ i, heightFT h (κ i)) * heightFT h (k - k0 - ∑ i, κ i) * a -
          ∑ i, ∑ j ∈ Finset.Ioi i, ∑ μ, ∑ ν,
            (∏ r, heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) *
              (Dm μ ν * (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) i μ : ℂ) *
                (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) j ν : ℂ)) := by
      intro κ
      rw [mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexpand]
    have hint_D_sum : Integrable (fun κ : Fin (m + 1) → Vec2 =>
        ∑ i, ∑ j ∈ Finset.Ioi i, ∑ μ, ∑ ν,
          (∏ r, heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) *
            (Dm μ ν * (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) i μ : ℂ) *
              (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) j ν : ℂ))) := by
      refine integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j hj =>
        integrable_finsetSum _ fun μ _ =>
        integrable_finsetSum _ fun ν _ =>
        hint_D_term i j (Finset.mem_Ioi.mp hj) μ ν
    rw [integral_sub hint_A hint_D_sum]
    rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j hj =>
      integrable_finsetSum _ fun μ _ =>
      integrable_finsetSum _ fun ν _ =>
      hint_D_term i j (Finset.mem_Ioi.mp hj) μ ν]
    have hD_eval :
        (((2 * Real.pi : ℝ) : ℂ) ^ (2 * (m + 1)))⁻¹ *
          ∑ i : Fin (m + 2), ∫ κ : Fin (m + 1) → Vec2,
            ∑ j ∈ Finset.Ioi i, ∑ μ, ∑ ν,
              (∏ r, heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) *
                (Dm μ ν * (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) i μ : ℂ) *
                  (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) j ν : ℂ)) =
        -((((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) / 2) *
          ∑ μ, ∑ ν, Dm μ ν *
            ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
              ((h x : ℂ) ^ m * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin (m + 2),
          (((2 * Real.pi : ℝ) : ℂ) ^ (2 * (m + 1)))⁻¹ *
            ∫ κ : Fin (m + 1) → Vec2,
              ∑ j ∈ Finset.Ioi i, ∑ μ, ∑ ν,
                (∏ r, heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) *
                  (Dm μ ν * (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) i μ : ℂ) *
                    (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) j ν : ℂ)) =
          -((Finset.Ioi i).card : ℂ) *
            ∑ μ, ∑ ν, Dm μ ν *
              ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
                ((h x : ℂ) ^ m * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) := by
        intro i
        rw [integral_finsetSum _ fun j hj =>
          integrable_finsetSum _ fun μ _ =>
          integrable_finsetSum _ fun ν _ =>
          hint_D_term i j (Finset.mem_Ioi.mp hj) μ ν]
        rw [Finset.mul_sum]
        have hjterm : ∀ j ∈ Finset.Ioi i,
            (((2 * Real.pi : ℝ) : ℂ) ^ (2 * (m + 1)))⁻¹ *
              ∫ κ : Fin (m + 1) → Vec2,
                ∑ μ, ∑ ν,
                  (∏ r, heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) *
                    (Dm μ ν * (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) i μ : ℂ) *
                      (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) j ν : ℂ)) =
            -(∑ μ, ∑ ν, Dm μ ν *
                ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
                  ((h x : ℂ) ^ m * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) := by
          intro j hj
          rw [integral_finsetSum _ fun μ _ =>
            integrable_finsetSum _ fun ν _ =>
            hint_D_term i j (Finset.mem_Ioi.mp hj) μ ν]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [integral_finsetSum _ fun ν _ => hint_D_term i j (Finset.mem_Ioi.mp hj) μ ν]
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ν _ => ?_
          have hpull : (fun κ : Fin (m + 1) → Vec2 =>
              (∏ r, heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) *
                (Dm μ ν * (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) i μ : ℂ) *
                  (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) j ν : ℂ))) =
            fun κ => Dm μ ν * ((∏ r, heightFT h (κ r)) * heightFT h (k - k0 - ∑ r, κ r) *
              ((Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) i μ : ℂ) *
                (Fin.snoc (α := fun _ => Vec2) κ (k - k0 - ∑ r, κ r) j ν : ℂ))) := by
            ext κ; ring
          rw [hpull, integral_const_mul, mul_left_comm, htermD i j (Finset.mem_Ioi.mp hj) μ ν]
          ring
        rw [Finset.sum_congr rfl hjterm, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul]
      have hsum_card : (∑ i : Fin (m + 2), -((Finset.Ioi i).card : ℂ)) =
          -(((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) / 2) := by
        rw [Finset.sum_neg_distrib, sum_card_Ioi_complex (m + 2)]
        push_cast
        ring
      rw [hsum_card]
      ring
    -- Combine A term and D term
    rw [mul_assoc, mul_sub]
    have hA_eval : (((2 * Real.pi : ℝ) : ℂ) ^ (2 * (m + 1)))⁻¹ *
        ∫ κ : Fin (m + 1) → Vec2,
          (∏ i, heightFT h (κ i)) * heightFT h (k - k0 - ∑ i, κ i) * a =
        a * ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * (h x : ℂ) ^ (m + 2) := by
      rw [integral_mul_const, mul_comm _ a, mul_left_comm, htermA]
    rw [hA_eval, hD_eval, sub_neg_eq_add, mul_add]
    -- Combinatorial coefficient identity: ((m+2)*(m+1)/2) / (m+2)! = 1 / (2 * m!)
    have hcoeff : (((m + 2).factorial : ℂ))⁻¹ *
        (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) / 2) = (2 * (m.factorial : ℂ))⁻¹ := by
      have hfac : ((m + 2).factorial : ℂ) =
          ((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm2_ne : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hfac]
      field_simp [hm_ne, hm1_ne, hm2_ne]
    change (((m + 2).factorial : ℂ))⁻¹ *
        (a * ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * (h x : ℂ) ^ (m + 2)) +
      (((m + 2).factorial : ℂ))⁻¹ *
        ((((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) / 2) *
          ∑ μ, ∑ ν, Dm μ ν *
            ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
              ((h x : ℂ) ^ m * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) = _
    rw [← mul_assoc (((m + 2).factorial : ℂ))⁻¹ (((m + 2 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) / 2), hcoeff]
    -- Position-space integrability to merge integrals back together
    have hint_pos_A : Integrable (fun x : Vec2 =>
        Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
          (a * (h x : ℂ) ^ (m + 2) / ((m + 2).factorial : ℂ))) := by
      let C : ℝ := ‖h.toBoundedContinuousFunction‖
      have hC : ∀ x : Vec2, ‖h x‖ ≤ C := fun x =>
        h.toBoundedContinuousFunction.norm_coe_le_norm x
      have hdom : Integrable (fun x : Vec2 =>
          (‖a‖ / ((m + 2).factorial : ℝ) * C ^ (m + 1)) * ‖h x‖) :=
        h.integrable.norm.const_mul _
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hcont : Continuous (fun x : Vec2 =>
            Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
              (a * (h x : ℂ) ^ (m + 2) / ((m + 2).factorial : ℂ))) := by
          refine Continuous.mul ?_ ?_
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id)))
          · exact (continuous_const.mul ((Complex.continuous_ofReal.comp h.continuous).pow _)).div_const _
        exact hcont.aestronglyMeasurable
      · rw [norm_mul, norm_exp_I_ofReal, one_mul, norm_div, norm_mul, norm_pow,
          Complex.norm_natCast, pow_succ, Complex.norm_real]
        have h2 : ‖a‖ * (‖h x‖ ^ (m + 1) * ‖h x‖) / ((m + 2).factorial : ℝ) ≤
            ‖a‖ * (C ^ (m + 1) * ‖h x‖) / ((m + 2).factorial : ℝ) := by
          gcongr
          exact hC x
        calc ‖a‖ * (‖h x‖ ^ (m + 1) * ‖h x‖) / ((m + 2).factorial : ℝ)
            ≤ ‖a‖ * (C ^ (m + 1) * ‖h x‖) / ((m + 2).factorial : ℝ) := h2
          _ = ‖a‖ / ((m + 2).factorial : ℝ) * C ^ (m + 1) * ‖h x‖ := by ring
    have hint_pos_D_term : ∀ μ ν : Fin 2, Integrable (fun x : Vec2 =>
        Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
          ((h x : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
            (Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)))) := by
      intro μ ν
      let M1 : ℝ := ‖h.toBoundedContinuousFunction‖
      let M2 : ℝ := ‖(dhC ν).toBoundedContinuousFunction‖
      have hdom : Integrable (fun x : Vec2 =>
          (M1 ^ m / (2 * (m.factorial : ℝ)) * ‖Dm μ ν‖ * M2) * ‖(dhC μ) x‖) :=
        (dhC μ).integrable.norm.const_mul _
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have hcont : Continuous (fun x : Vec2 =>
            Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
              ((h x : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
                (Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)))) := by
          have hdμ : Continuous (fun x : Vec2 => (heightPartial h μ x : ℂ)) := by
            simpa only [← lineDeriv_toComplex] using (dhC μ).continuous
          have hdν : Continuous (fun x : Vec2 => (heightPartial h ν x : ℂ)) := by
            simpa only [← lineDeriv_toComplex] using (dhC ν).continuous
          refine Continuous.mul ?_ (Continuous.mul ?_ ?_)
          · exact Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id)))
          · exact ((Complex.continuous_ofReal.comp h.continuous).pow _).div_const _
          · exact (continuous_const.mul hdμ).mul hdν
        exact hcont.aestronglyMeasurable
      · rw [norm_mul, norm_exp_I_ofReal, one_mul, norm_mul, norm_div, norm_pow, norm_mul,
          norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat, Complex.norm_natCast]
        have hhx : ‖h x‖ ≤ M1 := h.toBoundedContinuousFunction.norm_coe_le_norm x
        have hνx : ‖(heightPartial h ν x : ℂ)‖ ≤ M2 := by
          rw [← lineDeriv_toComplex]; exact (dhC ν).toBoundedContinuousFunction.norm_coe_le_norm x
        have hμx : ‖(heightPartial h μ x : ℂ)‖ = ‖(dhC μ) x‖ := by
          rw [← lineDeriv_toComplex]
        rw [hμx]
        calc ‖h x‖ ^ m / (2 * (m.factorial : ℝ)) *
              (‖Dm μ ν‖ * ‖(dhC μ) x‖ * ‖(heightPartial h ν x : ℂ)‖)
            ≤ M1 ^ m / (2 * (m.factorial : ℝ)) * (‖Dm μ ν‖ * ‖(dhC μ) x‖ * M2) := by
              gcongr
          _ = M1 ^ m / (2 * (m.factorial : ℝ)) * ‖Dm μ ν‖ * M2 * ‖(dhC μ) x‖ := by ring
    -- Push constants inside position-space integrals and combine
    have hmergeA : (((m + 2).factorial : ℂ))⁻¹ *
        (a * ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) * (h x : ℂ) ^ (m + 2)) =
        ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
          (a * (h x : ℂ) ^ (m + 2) / ((m + 2).factorial : ℂ)) := by
      rw [← mul_assoc, ← integral_const_mul]
      congr 1; ext x; ring
    have hmergeD : (2 * (m.factorial : ℂ))⁻¹ *
        (∑ μ, ∑ ν, Dm μ ν *
          ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
            ((h x : ℂ) ^ m * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) =
        ∫ x : Vec2, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
          ((h x : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
            ∑ μ, ∑ ν, Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) := by
      have hpush : ∀ x : Vec2,
          Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
            ((h x : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
              ∑ μ, ∑ ν, Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ)) =
          ∑ μ, ∑ ν, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
            ((h x : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
              (Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) := by
        intro x
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hpush]
      rw [integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => hint_pos_D_term μ ν]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [integral_finsetSum _ fun ν _ => hint_pos_D_term μ ν]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← mul_assoc, ← integral_const_mul]
      congr 1; ext x; ring
    rw [hmergeA, hmergeD]
    have hint_pos_D : Integrable (fun x : Vec2 =>
        Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
          ((h x : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
            ∑ μ, ∑ ν, Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) := by
      have hpush : (fun x : Vec2 =>
          Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
            ((h x : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
              ∑ μ, ∑ ν, Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) =
        fun x => ∑ μ, ∑ ν, Complex.exp (I * (inner ℝ (k0 - k) x : ℂ)) *
          ((h x : ℂ) ^ m / (2 * (m.factorial : ℂ)) *
            (Dm μ ν * (heightPartial h μ x : ℂ) * (heightPartial h ν x : ℂ))) := by
        ext x
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hpush]
      exact integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => hint_pos_D_term μ ν
    rw [← integral_add hint_pos_A hint_pos_D]
    congr 1; ext x; ring
