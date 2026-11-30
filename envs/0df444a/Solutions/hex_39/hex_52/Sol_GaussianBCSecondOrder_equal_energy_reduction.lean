-- Prove2me | solution 1 for GaussianBCSecondOrder.equal_energy_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Glitzy
-- created : 2026-11-27T15:44:23.62996+00:00
-- url     : https://prove2.me/submissions/044c807e-8d14-4216-a03d-ff3a7c4b6d81

import Mathlib
import Definitions.hex_8d.hex_2b.Def_GaussianBCSecondOrder_Codes

open MeasureTheory ProbabilityTheory Filter Topology

namespace GaussianBCSecondOrder

namespace EqualEnergy

variable {n : ℕ}

/-- Forget the last coordinate of a vector of length `n + 1`. -/
def dropLast (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => y (Fin.castSucc i)

theorem measurable_dropLast : Measurable (dropLast (n := n)) := by
  unfold dropLast
  fun_prop

/-- Append one coordinate `t` to a vector of length `n` (the map of eq. (70)). -/
def extend (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => x i) t)

theorem norm_sq_extend (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖extend x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [extend]

theorem dropLast_extend_add (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    dropLast (extend x t + y) = x + dropLast y := by
  ext i
  simp [dropLast, extend]

/-- Forget the last noise pair. -/
def initNoise (z : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) : Fin n → EuclideanSpace ℝ (Fin 2) :=
  fun i => z (Fin.castSucc i)

theorem dropLast_noiseVec (j : Fin 2) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) :
    dropLast (noiseVec j z) = noiseVec j (initNoise z) := rfl

/-- The first `n` of `n + 1` independent noise pairs have the law of `n` independent pairs. -/
theorem measurePreserving_initNoise (S₁ S₂ ρ : ℝ) :
    MeasurePreserving (initNoise (n := n)) (noiseLaw S₁ S₂ ρ (n + 1)) (noiseLaw S₁ S₂ ρ n) := by
  have h1 := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (noiseCov S₁ S₂ ρ))
    (Fin.last n)
  have h2 : MeasurePreserving
      (Prod.snd : EuclideanSpace ℝ (Fin 2) × (Fin n → EuclideanSpace ℝ (Fin 2)) → _)
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (noiseCov S₁ S₂ ρ)).prod
        (Measure.pi fun _ : Fin n =>
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (noiseCov S₁ S₂ ρ)))
      (Measure.pi fun _ : Fin n =>
          multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (noiseCov S₁ S₂ ρ)) :=
    measurePreserving_snd
  have h3 := h2.comp h1
  have hfun : (Prod.snd ∘ ⇑(MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (n + 1) => EuclideanSpace ℝ (Fin 2)) (Fin.last n))) = initNoise (n := n) := by
    funext z i
    simp [initNoise, MeasurableEquiv.piFinSuccAbove]
    rfl
  rw [hfun] at h3
  exact h3

theorem measurable_noiseVec (j : Fin 2) : Measurable (noiseVec (n := n) j) := by
  unfold noiseVec
  fun_prop

/-- The joint error event of a code is measurable. -/
theorem measurableSet_errorEvent {M₁ M₂ : ℕ} (c : Code n M₁ M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    MeasurableSet {z : Fin n → EuclideanSpace ℝ (Fin 2) |
      ¬ (c.decoder₁ (c.encoder m₁ m₂ + noiseVec 0 z) = m₁ ∧
         c.decoder₂ (c.encoder m₁ m₂ + noiseVec 1 z) = m₂)} := by
  have h1 : Measurable fun z : Fin n → EuclideanSpace ℝ (Fin 2) =>
      c.decoder₁ (c.encoder m₁ m₂ + noiseVec 0 z) :=
    c.measurable_decoder₁.comp ((measurable_noiseVec 0).const_add _)
  have h2 : Measurable fun z : Fin n → EuclideanSpace ℝ (Fin 2) =>
      c.decoder₂ (c.encoder m₁ m₂ + noiseVec 1 z) :=
    c.measurable_decoder₂.comp ((measurable_noiseVec 1).const_add _)
  exact ((h1 (measurableSet_singleton m₁)).inter (h2 (measurableSet_singleton m₂))).compl

/-- The length-`(n+1)` code of Lemma 7: every codeword receives one extra coordinate that
raises its energy to exactly `n + 1`, and both decoders ignore the extra channel output. -/
noncomputable def lift {M₁ M₂ : ℕ} (c : Code n M₁ M₂) : Code (n + 1) M₁ M₂ where
  encoder m₁ m₂ :=
    extend (c.encoder m₁ m₂) (Real.sqrt (((n + 1 : ℕ) : ℝ) - ‖c.encoder m₁ m₂‖ ^ 2))
  decoder₁ y := c.decoder₁ (dropLast y)
  decoder₂ y := c.decoder₂ (dropLast y)
  measurable_decoder₁ := c.measurable_decoder₁.comp measurable_dropLast
  measurable_decoder₂ := c.measurable_decoder₂.comp measurable_dropLast
  power_le m₁ m₂ := by
    have h := c.power_le m₁ m₂
    rw [norm_sq_extend, Real.sq_sqrt (by push_cast; linarith)]
    linarith

theorem lift_energy {M₁ M₂ : ℕ} (c : Code n M₁ M₂) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    ‖(lift c).encoder m₁ m₂‖ ^ 2 = ((n + 1 : ℕ) : ℝ) := by
  have h := c.power_le m₁ m₂
  change ‖extend (c.encoder m₁ m₂) _‖ ^ 2 = _
  rw [norm_sq_extend, Real.sq_sqrt (by push_cast; linarith)]
  ring

theorem lift_condError {M₁ M₂ : ℕ} (c : Code n M₁ M₂) (S₁ S₂ ρ : ℝ) (m₁ : Fin M₁) (m₂ : Fin M₂) :
    (lift c).condError S₁ S₂ ρ m₁ m₂ = c.condError S₁ S₂ ρ m₁ m₂ := by
  unfold Code.condError
  rw [← (measurePreserving_initNoise S₁ S₂ ρ).measureReal_preimage
    (measurableSet_errorEvent c m₁ m₂).nullMeasurableSet]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  change ¬ (c.decoder₁ (dropLast (extend _ _ + noiseVec 0 z)) = m₁ ∧
      c.decoder₂ (dropLast (extend _ _ + noiseVec 1 z)) = m₂) ↔ _
  rw [dropLast_extend_add, dropLast_extend_add, dropLast_noiseVec, dropLast_noiseVec]

/-- If `b = a * c + d` eventually, with `c → 1` and `d → 0`, then the lower limit of `a` is at
most that of `b` in the extended reals. -/
theorem liminf_le_liminf_of_perturb (a b c d : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1))
    (hd : Tendsto d atTop (𝓝 0)) (hb : ∀ᶠ k in atTop, b k = a k * c k + d k) :
    liminf (fun k => ((a k : ℝ) : EReal)) atTop ≤ liminf (fun k => ((b k : ℝ) : EReal)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun y hy => ?_
  obtain ⟨x, hyx, hx⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  obtain ⟨x', hyx', hx'⟩ := EReal.lt_iff_exists_real_btwn.1 hyx
  have hx'x : x' < x := by exact_mod_cast hx'
  have hev : ∀ᶠ k in atTop, ((x : ℝ) : EReal) < ((a k : ℝ) : EReal) :=
    eventually_lt_of_lt_liminf hx
  have hlim : Tendsto (fun k => x * c k + d k) atTop (𝓝 x) := by
    have := (hc.const_mul x).add hd
    simpa using this
  have hev2 : ∀ᶠ k in atTop, x' < x * c k + d k := hlim.eventually (lt_mem_nhds hx'x)
  have hcpos : ∀ᶠ k in atTop, 0 < c k := hc.eventually (lt_mem_nhds one_pos)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hev, hev2, hcpos, hb] with k h1 h2 h3 h4
  have h1' : x < a k := by exact_mod_cast h1
  have : x' ≤ b k := by
    rw [h4]
    nlinarith [mul_lt_mul_of_pos_right h1' h3]
  exact hyx'.le.trans (by exact_mod_cast this)

theorem tendsto_sqrt_ratio :
    Tendsto (fun k : ℕ => Real.sqrt k / Real.sqrt ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) / (k + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have h2 := (Real.continuous_sqrt.tendsto 1).comp h
  rw [Real.sqrt_one] at h2
  refine h2.congr fun k => ?_
  simp

theorem tendsto_sqrt_ratio' :
    Tendsto (fun k : ℕ => Real.sqrt ((k + 1 : ℕ) : ℝ) / Real.sqrt k) atTop (𝓝 1) := by
  have h := tendsto_sqrt_ratio.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr fun k => ?_
  simp

theorem tendsto_const_div_sqrt (R : ℝ) :
    Tendsto (fun k : ℕ => R / Real.sqrt k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_const_div_sqrt_succ (R : ℝ) :
    Tendsto (fun k : ℕ => R / Real.sqrt ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
  (tendsto_const_div_sqrt R).comp (tendsto_add_atTop_nat 1)

/-- Passing from blocklength `n` to `n + 1` does not change the second-order rate. -/
theorem liminf_shift (M : ℕ → ℕ) (R : ℝ) :
    liminf (fun n : ℕ =>
        (((Real.log (M n) - ((n + 1 : ℕ) : ℝ) * R) / Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : EReal))
        atTop =
      liminf (secondOrderRate M R) atTop := by
  have hpos : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_ge_atTop 1
  apply le_antisymm
  · -- `a = b * (√(n+1)/√n) + R/√n`
    refine liminf_le_liminf_of_perturb _ _ (fun k : ℕ => Real.sqrt ((k + 1 : ℕ) : ℝ) / Real.sqrt k)
      (fun k : ℕ => R / Real.sqrt k) tendsto_sqrt_ratio' (tendsto_const_div_sqrt R) ?_
    filter_upwards [hpos] with k hk
    have h1 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
    have h2 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    push_cast
    field_simp
    ring
  · -- `b = a * (√n/√(n+1)) - R/√(n+1)`
    refine liminf_le_liminf_of_perturb _ _ (fun k : ℕ => Real.sqrt k / Real.sqrt ((k + 1 : ℕ) : ℝ))
      (fun k : ℕ => (-R) / Real.sqrt ((k + 1 : ℕ) : ℝ)) tendsto_sqrt_ratio
      (tendsto_const_div_sqrt_succ (-R)) ?_
    filter_upwards [hpos] with k hk
    have h1 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
    have h2 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    push_cast
    field_simp
    ring

end EqualEnergy

end GaussianBCSecondOrder

open GaussianBCSecondOrder GaussianBCSecondOrder.EqualEnergy

theorem solution (S₁ S₂ ρ : ℝ) (_hS₂ : 0 < S₂) (_hS : S₂ < S₁)
    (_hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ (n M₁ M₂ : ℕ) (code : Code n M₁ M₂),
      ∃ code' : Code (n + 1) M₁ M₂,
        (∀ m₁ m₂, code'.condError S₁ S₂ ρ m₁ m₂ = code.condError S₁ S₂ ρ m₁ m₂) ∧
        (∀ m₁ m₂, ‖code'.encoder m₁ m₂‖ ^ 2 = ((n + 1 : ℕ) : ℝ))) ∧
    (∀ (M : ℕ → ℕ) (R : ℝ),
      liminf (fun n : ℕ =>
          (((Real.log (M n) - ((n + 1 : ℕ) : ℝ) * R) / Real.sqrt ((n + 1 : ℕ) : ℝ) : ℝ) : EReal))
          atTop =
        liminf (secondOrderRate M R) atTop) :=
  ⟨fun _ _ _ code => ⟨lift code, lift_condError code S₁ S₂ ρ, lift_energy code⟩, liminf_shift⟩
