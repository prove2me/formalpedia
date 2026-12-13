-- Prove2me | Definitions.hex_90.hex_9a.Def_VSubmissionRecordOneNinthHeavyReturn
-- name    : VSubmissionRecordOneNinthHeavyReturn
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:46:10.836597+00:00
-- url     : https://prove2.me/theorems/909a25c4-5295-50f6-a595-1b7fa1d48377
-- title:
--   Van der Waerden module Submission.Record.OneNinthHeavyReturn
-- statement:
--   Module `Submission.Record.OneNinthHeavyReturn` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_c6.hex_66.Def_VSubmissionRecordOneNinthOuterChoice
import Definitions.hex_da.hex_dd.Def_VSubmissionOAICombinatoricsProgressionColoringHeavyLabelReturn
import Definitions.hex_c6.hex_ae.Def_VSubmissionOAICombinatoricsProgressionColoringLabelFiber
import Definitions.hex_fe.hex_70.Def_VSubmissionOAICombinatoricsProgressionColoringShortPeriodPath
import Definitions.hex_ca.hex_be.Def_VSubmissionRecordRunGeometry
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open scoped Classical

noncomputable section

/-- Once `log k ≥ 2`, the local run-code cutoff dominates four times the
ambient digit dimension. This is the linear denominator threshold needed by
the prospective weakened long-period regularity estimate. -/
theorem oneNinth_four_dimension_le_fixedScale
    {k : ℕ} (s : OneNinthPrimeScale k)
    (hlog : (2 : ℝ) ≤ Real.log (k : ℝ)) :
    4 * s.D ≤ fixedScale k := by
  have hceil : 2 ≤ (⌈Real.log (k : ℝ)⌉₊ : ℕ) := by
    exact_mod_cast (le_trans hlog (Nat.le_ceil (Real.log (k : ℝ))))
  have hsq : 4 ≤ (⌈Real.log (k : ℝ)⌉₊ : ℕ) ^ 2 := by nlinarith
  have hscale : fixedScale k = s.D *
      (⌈Real.log (k : ℝ)⌉₊ : ℕ) ^ 2 := by
    simp [fixedScale, s.hD]
  rw [hscale]
  nlinarith

/-- The linear cutoff needed for the weakened long-period condition holds
uniformly for every prime-scale witness once `k` is sufficiently large. -/
theorem eventually_oneNinth_four_dimension_cutoff :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k,
      4 * s.D ≤ fixedScale k := by
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Filter.Tendsto (fun k : ℕ => (k : ℝ))
      Filter.atTop Filter.atTop)).eventually
      (Filter.eventually_ge_atTop (2 : ℝ))
  filter_upwards [hlog] with k hk
  intro s
  exact oneNinth_four_dimension_le_fixedScale s (by simpa using hk)

/-- The natural-index fiber of an actual one-ninth full-label progression. -/
def oneNinthLabelFiber {k : ℕ} (s : OneNinthPrimeScale k)
    (a d : CyclicGroup s.q s.D)
    (beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label) : Finset ℕ :=
  fullLabelFiber s.mesh s.q s.D (oneNinthSourceDilation k)
    (oneNinthSourceUniformCount s) (by
      exact Nat.mul_pos (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower) 2)
        (dilation_pos (fixedScale k) k)) k a d beta

/-- Fiber cardinality agrees with the `Fin k` multiplicity used by the
outer-word dichotomy. -/
theorem card_oneNinthLabelFiber {k : ℕ} (s : OneNinthPrimeScale k)
    (a d : CyclicGroup s.q s.D)
    (beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label) :
    (oneNinthLabelFiber s a d beta).card =
      (Finset.univ.filter (fun j : Fin k =>
        oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
          (oneNinthSourceUniformCount s)
          (by
            exact Nat.mul_pos
              (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower) 2)
              (dilation_pos (fixedScale k) k)) a d j = beta)).card := by
  unfold oneNinthLabelFiber fullLabelFiber
  refine (card_labelFiber k
    (fun i => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s)
      (by
        exact Nat.mul_pos
          (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower) 2)
          (dilation_pos (fixedScale k) k)) (a + i • d)) beta).trans ?_
  apply congrArg (Finset.card : Finset (Fin k) → ℕ)
  apply Finset.ext
  intro j
  constructor
  · intro hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [oneNinthFullLabelWord, nsmul_eq_mul] using
      ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp hj).2
  · intro hj
    apply (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [oneNinthFullLabelWord, nsmul_eq_mul] using (Finset.mem_filter.mp hj).2

/-- The heavy alternative of the outer coloring already satisfies every
scalar hypothesis of the closest-return lemma on the new dimension and mesh. -/
theorem OneNinthOuterChoice.heavyLabel_has_return {k : ℕ}
    (s : OneNinthPrimeScale k)
    (a d : CyclicGroup s.q s.D)
    (beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label)
    (hheavy : k < (k / 2) * (oneNinthLabelFiber s a d beta).card) :
    ∃ j h, IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2)
      (by
        exact Nat.mul_pos (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower) 2)
          (dilation_pos (fixedScale k) k)) a d beta j h := by
  have hk : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
  have hlam : 0 < oneNinthSourceDilation k := dilation_pos (fixedScale k) k
  have hU : 0 < oneNinthSourceUniformCount s := Nat.mul_pos (pow_pos hk 2) hlam
  have hk3 : 3 ≤ k := s.k_lower
  have hM : 0 < k / 2 := by omega
  have hscale : 2 * (k / 2) ≤ k := by omega
  have hUcast : (oneNinthSourceUniformCount s : ℝ) =
      (k : ℝ) ^ 2 * (oneNinthSourceDilation k : ℝ) := by
    simp [oneNinthSourceUniformCount, Nat.cast_mul, Nat.cast_pow]
  have hH : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hlamR : (0 : ℝ) < oneNinthSourceDilation k := by exact_mod_cast hlam
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hwidth : 1 / (oneNinthSourceUniformCount s : ℝ) ≤ 2 * s.mesh.H := by
    rw [hUcast, hH]
    have hlarge : (1 : ℝ) ≤ oneNinthSourceDilation k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hlam.ne')
    have hden : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * oneNinthSourceDilation k :=
      le_mul_of_one_le_right (sq_nonneg _) hlarge
    calc
      1 / ((k : ℝ) ^ 2 * oneNinthSourceDilation k) ≤ 1 / (k : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hkR) hden
      _ ≤ 2 * (1 / (k : ℝ) ^ 2) := by
        have hx : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
        nlinarith
  have hdilation : (oneNinthSourceDilation k : ℝ) *
      (1 / (oneNinthSourceUniformCount s : ℝ)) = s.mesh.H := by
    rw [hUcast, hH]
    field_simp
  have hsmall : 2 * (k : ℝ) * s.mesh.H < 1 := by
    rw [hH]
    exact ConstructionModel.affine_box_small s.k_lower
  have hfloorCast : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by
    have hnat := Nat.div_mul_le_self k 2
    exact_mod_cast (by simpa [Nat.mul_comm] using hnat)
  have hdriftsmall : 6 * ((k / 2 : ℕ) : ℝ) * s.mesh.H / (k : ℝ) < 1 := by
    rw [hH]
    have hMle : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by nlinarith
    calc
      6 * ((k / 2 : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ)
          ≤ 6 * ((k : ℝ) / 2) * (1 / (k : ℝ) ^ 2) / (k : ℝ) := by
            gcongr
      _ = 3 / (k : ℝ) ^ 2 := by field_simp; ring
      _ < 1 := by
        have hkSq : (3 : ℝ) < (k : ℝ) ^ 2 := by
          have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast s.k_lower
          nlinarith
        exact (div_lt_one (sq_pos_of_pos hkR)).2 hkSq
  exact exists_heavy_label_return
    (mesh := s.mesh) (q := s.q) (D := s.D)
    (lam := oneNinthSourceDilation k) (Ucount := oneNinthSourceUniformCount s)
    (k := k) (M := k / 2) (hU := hU)
    (hq := by have hq := s.two_le; omega) (hM := hM) (hscale := hscale)
    a d beta hheavy hwidth hdilation hsmall hdriftsmall

/-- A label whose actual fiber is dense at the run-code scale has a fully
quantified closest-return witness at that same scale. -/
theorem oneNinth_heavy_label_has_return_at_scale {k : ℕ}
    (s : OneNinthPrimeScale k)
    (a d : CyclicGroup s.q s.D)
    (beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label)
    (M : ℕ) (hM : 0 < M) (hscale : 2 * M ≤ k)
    (hheavy : k < M * (oneNinthLabelFiber s a d beta).card) :
    ∃ j h, IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M
      (by
        exact Nat.mul_pos (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower) 2)
          (dilation_pos (fixedScale k) k)) a d beta j h := by
  have hk : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
  have hlam : 0 < oneNinthSourceDilation k := dilation_pos (fixedScale k) k
  have hU : 0 < oneNinthSourceUniformCount s := Nat.mul_pos (pow_pos hk 2) hlam
  have hUcast : (oneNinthSourceUniformCount s : ℝ) =
      (k : ℝ) ^ 2 * (oneNinthSourceDilation k : ℝ) := by
    simp [oneNinthSourceUniformCount, Nat.cast_mul, Nat.cast_pow]
  have hH : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hwidth : 1 / (oneNinthSourceUniformCount s : ℝ) ≤ 2 * s.mesh.H := by
    rw [hUcast, hH]
    have hlarge : (1 : ℝ) ≤ oneNinthSourceDilation k := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hlam.ne')
    have hden : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * oneNinthSourceDilation k :=
      le_mul_of_one_le_right (sq_nonneg _) hlarge
    calc
      1 / ((k : ℝ) ^ 2 * oneNinthSourceDilation k) ≤ 1 / (k : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hkR) hden
      _ ≤ 2 * (1 / (k : ℝ) ^ 2) := by
        have hnonneg : 0 ≤ 1 / (k : ℝ) ^ 2 := by positivity
        nlinarith
  have hdilation : (oneNinthSourceDilation k : ℝ) *
      (1 / (oneNinthSourceUniformCount s : ℝ)) = s.mesh.H := by
    rw [hUcast, hH]
    field_simp
  have hsmall : 2 * (k : ℝ) * s.mesh.H < 1 := by
    rw [hH]
    exact ConstructionModel.affine_box_small s.k_lower
  have hMle : (M : ℝ) ≤ (k : ℝ) / 2 := by
    have hnat : 2 * M ≤ k := hscale
    have hcast : 2 * (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hdriftsmall : 6 * (M : ℝ) * s.mesh.H / (k : ℝ) < 1 := by
    rw [hH]
    calc
      6 * (M : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ) ≤
          6 * ((k : ℝ) / 2) * (1 / (k : ℝ) ^ 2) / (k : ℝ) := by gcongr
      _ = 3 / (k : ℝ) ^ 2 := by field_simp; ring
      _ < 1 := by
        have hkSq : (3 : ℝ) < (k : ℝ) ^ 2 := by
          have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast s.k_lower
          nlinarith
        exact (div_lt_one (sq_pos_of_pos hkR)).2 hkSq
  exact exists_heavy_label_return
    (mesh := s.mesh) (q := s.q) (D := s.D)
    (lam := oneNinthSourceDilation k) (Ucount := oneNinthSourceUniformCount s)
    (k := k) (M := M) (hU := hU)
    (hq := by have hq := s.two_le; omega) (hM := hM) (hscale := hscale)
    a d beta hheavy hwidth hdilation hsmall hdriftsmall

/-- The outer choice yields either a genuinely rich progression or a closest
heavy-label return, with all return parameters discharged. -/
theorem OneNinthOuterChoice.rich_or_return {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (a d : CyclicGroup s.q s.D) :
    (∀ b : Bool, k ≤ 100 * (Finset.univ.filter fun j : Fin k =>
      o.color (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s)
        (by
          exact Nat.mul_pos (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower) 2)
            (dilation_pos (fixedScale k) k)) a d j) = b).card) ∨
    ∃ beta j h,
      IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) k (k / 2)
        (by
          exact Nat.mul_pos (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) s.k_lower) 2)
            (dilation_pos (fixedScale k) k)) a d beta j h := by
  rcases OneNinthOuterChoice.rich_or_heavyLabel s o a d with hrich | ⟨beta, hheavy⟩
  · exact Or.inl hrich
  · have hh : k < (k / 2) * (oneNinthLabelFiber s a d beta).card := by
      simpa only [card_oneNinthLabelFiber] using hheavy
    obtain ⟨j, h, hreturn⟩ := OneNinthOuterChoice.heavyLabel_has_return s a d beta hh
    exact Or.inr ⟨beta, j, h, hreturn⟩

/-- Every actual one-ninth heavy return, including the long non-dividing
case, admits the low-entropy colored run description on the actual label word.
The description records the outer color on each heavy label, without requiring
the return gap to divide the dilation. -/
theorem OneNinthOuterChoice.heavyReturn_runCode {k : ℕ}
    (s : OneNinthPrimeScale k) {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (color : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label → Bool)
    (hk : 64 ≤ k) :
    ∃ code : ColoredRunDescriptions h k (fixedScale k),
      ∀ i b, HasRunColor code i b ↔
        k < fixedScale k *
          (Finset.univ.filter (fun z : Fin k =>
            literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
              (oneNinthSourceUniformCount s) hU (a + z.val • d) =
                literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
                  (oneNinthSourceUniformCount s) hU (a + i.val • d))).card ∧
          color (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
            (oneNinthSourceUniformCount s) hU (a + i.val • d)) = b := by
  have hkpos : 0 < k := by omega
  have hlam : 0 < oneNinthSourceDilation k := dilation_pos (fixedScale k) k
  have hUcast : (oneNinthSourceUniformCount s : ℝ) =
      (k : ℝ) ^ 2 * (oneNinthSourceDilation k : ℝ) := by
    simp [oneNinthSourceUniformCount, Nat.cast_mul, Nat.cast_pow]
  have hH : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hUlower : (1 : ℝ) ≤ oneNinthSourceDilation k := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hlam.ne')
  have hwidth : 1 / (oneNinthSourceUniformCount s : ℝ) ≤ s.mesh.H := by
    rw [hUcast, hH]
    apply one_div_le_one_div_of_le (sq_pos_of_pos (by positivity))
    nlinarith [sq_nonneg (k : ℝ), hUlower]
  have hUhalf : 1 / (oneNinthSourceUniformCount s : ℝ) ≤ 1 / 2 := by
    have hNat : 2 ≤ k ^ 2 * oneNinthSourceDilation k := by
      have hpow : 2 ≤ k ^ 2 := by nlinarith
      have hmul : k ^ 2 * 1 ≤ k ^ 2 * oneNinthSourceDilation k :=
        Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr hlam.ne')
      simpa using hpow.trans (by simpa using hmul)
    have hcount : 2 ≤ oneNinthSourceUniformCount s := by
      simpa [oneNinthSourceUniformCount] using hNat
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hcount)
  have hsmall : 8 * (k / 2 : ℕ) * s.mesh.H < 1 := by
    rw [hH]
    have hM : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
      have hn : 2 * (k / 2) ≤ k := by omega
      have hnR : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
      linarith
    have hkR : (4 : ℝ) < k := by exact_mod_cast (by omega : 4 < k)
    have hpos : (0 : ℝ) < k := by positivity
    have hpos2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hpos
    have hbound : 8 * ((k / 2 : ℕ) : ℝ) < (k : ℝ) ^ 2 := by nlinarith [hM, hkR]
    have := (div_lt_one hpos2).2 hbound
    field_simp
    nlinarith [hbound]
  have hbox : 2 * s.mesh.H * ((k : ℝ) + 1) < 1 := by
    rw [hH]
    have hkR : (5 : ℝ) ≤ k := by exact_mod_cast (by omega : 5 ≤ k)
    have hpos : (0 : ℝ) < k := by positivity
    have hpos2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hpos
    have hineq : 2 * ((k : ℝ) + 1) < (k : ℝ) ^ 2 := by nlinarith [hkR]
    have := (div_lt_one hpos2).2 hineq
    field_simp
    nlinarith [hineq]
  exact R.shortPeriod_heavyColorCode (by have hq := s.two_le; omega)
    hwidth hUhalf hsmall hbox color (fixedScale k)

/-- The heavy return itself gives an affine lift along its repeated-return
subprogression, even when the return gap does not divide the dilation. The
small lifted step is the dilated first-coordinate displacement; its integer
congruence follows from the primitive rational return path. -/
theorem OneNinthOuterChoice.heavyReturn_returnClass_affine {k : ℕ}
    (s : OneNinthPrimeScale k) {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) :
    ∃ w : Fin s.D → ℝ, ∀ z, z < k →
      yRep s.q s.D (oneNinthSourceDilation k)
        ((a + j • d) + z • (h • d)) =
        fun i => yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i +
          (z : ℝ) * w i := by
  let lam := oneNinthSourceDilation k
  let n₀ := a + j • d
  let d₀ := h • d
  let u : Fin s.D → ℝ := fun i =>
    xRep s.q s.D (a + (j + h) • d) i - xRep s.q s.D (a + j • d) i
  let w : Fin s.D → ℝ := fun i => (lam : ℝ) * u i
  have hq : 0 < s.q := by have hq := s.two_le; omega
  have hk5 : 5 ≤ k := by omega
  have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk5
  have hkpos : (0 : ℝ) < k := by linarith
  have hH : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hindices : a + (j + h) • d = n₀ + d₀ := by
    rw [add_nsmul]
    simp [n₀, d₀, add_assoc]
  obtain ⟨t, _, _, _, hyPath⟩ := R.primitive_return_path hq
  have hstep : ∀ i, ∃ z : ℤ,
      yRep s.q s.D lam d₀ i - w i = (z : ℝ) := by
    intro i
    obtain ⟨zpathHi, hpathHi⟩ := hyPath (j + h) i
    obtain ⟨zpathLo, hpathLo⟩ := hyPath j i
    obtain ⟨zap, hap⟩ := yRep_ap_congr hq lam n₀ d₀ 1 i
    have hhi : yRep s.q s.D lam (a + (j + h) • d) i -
        yRep s.q s.D lam a i - ((j + h : ℕ) : ℝ) / h *
          ((lam : ℝ) * ((t i : ℝ) + u i)) = (zpathHi : ℝ) := by
      simpa [lam, u] using hpathHi
    have hlo : yRep s.q s.D lam (a + j • d) i -
        yRep s.q s.D lam a i - (j : ℝ) / h *
          ((lam : ℝ) * ((t i : ℝ) + u i)) = (zpathLo : ℝ) := by
      simpa [lam, u] using hpathLo
    have hratio : ((j + h : ℕ) : ℝ) / h - (j : ℝ) / h = 1 := by
      have hhR : (0 : ℝ) < h := by exact_mod_cast R.gap_pos
      rw [Nat.cast_add]
      field_simp
      ring
    have hpath' : yRep s.q s.D lam (n₀ + d₀) i -
        yRep s.q s.D lam n₀ i -
          (lam : ℝ) * ((t i : ℝ) + u i) =
            ((zpathHi - zpathLo : ℤ) : ℝ) := by
      rw [← hindices]
      push_cast at hhi hlo ⊢
      have hprod := congrArg (fun r : ℝ => r * ((lam : ℝ) * ((t i : ℝ) + u i))) hratio
      nlinarith [hhi, hlo, hratio, hprod]
    have hap' : yRep s.q s.D lam (n₀ + d₀) i -
        yRep s.q s.D lam n₀ i - yRep s.q s.D lam d₀ i = (zap : ℝ) := by
      simpa [n₀, d₀] using hap
    refine ⟨zpathHi - zpathLo - zap + (lam : ℤ) * t i, ?_⟩
    push_cast at hpath' hap'
    push_cast
    linear_combination hpath' - hap'
  have halpha : s.mesh.alpha ≤ 1 / (s.q : ℝ) ^ s.D := by
    simp only [OneNinthPrimeScale.mesh]
    apply one_div_le_one_div_of_le (by positivity)
    have hqR : (1 : ℝ) ≤ s.q := by exact_mod_cast (show 1 ≤ s.q by omega)
    exact pow_le_pow_right₀ hqR (by omega)
  have hmotion : ∀ i, (k : ℝ) * |w i| < 1 / 2 := by
    intro i
    have hrate := R.y_rate i
    rw [hH] at hrate
    rw [hindices] at hrate
    have hrate' : |yRep s.q s.D lam (n₀ + d₀) i - yRep s.q s.D lam n₀ i| ≤
        4 * ((k / 2 : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ) := by
      simpa [n₀] using hrate
    have hveq : w i =
        yRep s.q s.D lam (n₀ + d₀) i - yRep s.q s.D lam n₀ i := by
      dsimp [w, u, n₀, d₀, lam]
      rw [← hindices]
      exact (R.dilation_eq i).symm
    have hw : |w i| ≤ 2 / (k : ℝ) ^ 2 := by
      rw [hveq]
      have hM : (k / 2 : ℕ) ≤ (k : ℝ) / 2 := by
        have hm : 2 * (k / 2) ≤ k := by omega
        have hmR : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
        linarith
      have hfactor : 4 * ((k / 2 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by nlinarith [hM]
      have hnonneg : 0 ≤ 1 / (k : ℝ) ^ 3 := by positivity
      have hcalc : 4 * ((k / 2 : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ) ≤
          2 / (k : ℝ) ^ 2 := by
        calc
          _ = (4 * ((k / 2 : ℕ) : ℝ)) * (1 / (k : ℝ) ^ 3) := by ring
          _ ≤ (2 * (k : ℝ)) * (1 / (k : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hfactor hnonneg
          _ = 2 / (k : ℝ) ^ 2 := by field_simp
      exact hrate'.trans hcalc
    have hkbound : (k : ℝ) * (2 / (k : ℝ) ^ 2) < 1 / 2 := by
      have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hkpos
      field_simp
      nlinarith [hkR, hk2]
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_lt hkbound
  have hsmall : 2 * s.mesh.H * ((k : ℝ) + 1) < 1 := by
    rw [hH]
    have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hkpos
    field_simp
    nlinarith [hkR, hk2]
  have hsame : ∀ i,
      s.mesh.meshLabel (yRep s.q s.D lam (n₀ + 0 • d₀) i) =
        s.mesh.meshLabel (yRep s.q s.D lam (n₀ + 1 • d₀) i) := by
    intro i
    have hs := congrFun (congrArg Prod.snd R.start_label) i
    have he := congrFun (congrArg Prod.snd R.end_label) i
    have hlabels :
        s.mesh.meshLabel (yRep s.q s.D lam (a + j • d) i) =
          s.mesh.meshLabel (yRep s.q s.D lam (a + (j + h) • d) i) := by
      simpa [literalFullLabel] using hs.trans he.symm
    rw [show n₀ + 0 • d₀ = a + j • d by simp [n₀, d₀]]
    rw [show n₀ + 1 • d₀ = a + (j + h) • d by
      dsimp [n₀, d₀]
      rw [add_nsmul]
      simp [add_assoc]]
    exact hlabels
  have hB := s.mesh.short_period_cyclic_lift hq n₀ d₀ w
    hstep halpha hmotion hsmall (by decide : 0 ≠ 1)
    (by omega : 0 < k) (by omega : 1 < k) hsame
  refine ⟨w, ?_⟩
  intro z hz
  simpa [n₀, d₀] using hB z hz

/-- The return-class affine slope is uniformly small in every coordinate.
This quantitative bound is useful when the repeated-key quadratic identity is
encoded by its shared quadratic coefficient. -/
theorem OneNinthOuterChoice.heavyReturn_returnClass_step_bound {k : ℕ}
    (s : OneNinthPrimeScale k) {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) :
    ∃ w : Fin s.D → ℝ, (∀ z, z < k →
      yRep s.q s.D (oneNinthSourceDilation k)
        ((a + j • d) + z • (h • d)) =
        fun i => yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i +
          (z : ℝ) * w i) ∧ ∀ i, |w i| ≤ 2 / (k : ℝ) ^ 2 := by
  obtain ⟨w, hw⟩ := OneNinthOuterChoice.heavyReturn_returnClass_affine s R hk
  refine ⟨w, hw, ?_⟩
  have hH : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  let n₀ := a + j • d
  let d₀ := h • d
  have hindices : a + (j + h) • d = n₀ + d₀ := by
    rw [add_nsmul]
    simp [n₀, d₀, add_assoc]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hM : 2 * (k / 2) ≤ k := by omega
  have hMreal : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hM
  have hfactor : 4 * ((k / 2 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by nlinarith
  have hnonneg : 0 ≤ 1 / (k : ℝ) ^ 3 := by positivity
  intro i
  have hrate := R.y_rate i
  rw [hH, hindices] at hrate
  have hrate' : |yRep s.q s.D (oneNinthSourceDilation k) (n₀ + d₀) i -
      yRep s.q s.D (oneNinthSourceDilation k) n₀ i| ≤
      4 * ((k / 2 : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ) := by
    simpa [n₀] using hrate
  have h1 := congrFun (hw 1 (by omega : (1 : ℕ) < k)) i
  have h1' : yRep s.q s.D (oneNinthSourceDilation k) (n₀ + d₀) i =
      yRep s.q s.D (oneNinthSourceDilation k) n₀ i + w i := by
    simpa [n₀, d₀, hindices] using h1
  have hweq : w i = yRep s.q s.D (oneNinthSourceDilation k) (n₀ + d₀) i -
      yRep s.q s.D (oneNinthSourceDilation k) n₀ i := by linarith
  calc
    |w i| = |yRep s.q s.D (oneNinthSourceDilation k) (n₀ + d₀) i -
        yRep s.q s.D (oneNinthSourceDilation k) n₀ i| := by rw [hweq]
    _ ≤ 4 * ((k / 2 : ℕ) : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ) := hrate'
    _ = (4 * ((k / 2 : ℕ) : ℝ)) * (1 / (k : ℝ) ^ 3) := by ring
    _ ≤ (2 * (k : ℝ)) * (1 / (k : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_right hfactor hnonneg
    _ = 2 / (k : ℝ) ^ 2 := by field_simp

/-- The common quadratic coefficient of the return-class norm polynomial
has an explicit bound from the coordinatewise slope estimate. -/
theorem OneNinthOuterChoice.heavyReturn_returnClass_quadratic_coefficient_bound
    {k : ℕ} (s : OneNinthPrimeScale k) {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hk : 64 ≤ k) :
    ∃ w : Fin s.D → ℝ, (∀ z, z < k →
      yRep s.q s.D (oneNinthSourceDilation k)
        ((a + j • d) + z • (h • d)) =
        fun i => yRep s.q s.D (oneNinthSourceDilation k) (a + j • d) i +
          (z : ℝ) * w i) ∧
      (s.q : ℝ) ^ 2 * ∑ i, (w i) ^ 2 ≤
        4 * (s.D : ℝ) * (s.q : ℝ) ^ 2 / (k : ℝ) ^ 4 := by
  obtain ⟨w, hw, hstep⟩ :=
    OneNinthOuterChoice.heavyReturn_returnClass_step_bound s R hk
  refine ⟨w, hw, ?_⟩
  let b : ℝ := 2 / (k : ℝ) ^ 2
  have hb : 0 ≤ b := by positivity
  have hsq (i : Fin s.D) : (w i) ^ 2 ≤ b ^ 2 := by
    have habs : |w i| ≤ b := by simpa [b] using hstep i
    have habsSq : (|w i|) ^ 2 = (w i) ^ 2 := by rw [sq_abs]
    rw [← habsSq]
    have hp := mul_nonneg (sub_nonneg.mpr habs)
      (add_nonneg (abs_nonneg (w i)) hb)
    nlinarith [hp]
  have hsum : (∑ i : Fin s.D, (w i) ^ 2) ≤ (s.D : ℝ) * b ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin s.D, b ^ 2 := Finset.sum_le_sum (fun i hi => hsq i)
      _ = (s.D : ℝ) * b ^ 2 := by simp
  have hqnonneg : 0 ≤ (s.q : ℝ) ^ 2 := sq_nonneg _
  calc
    (s.q : ℝ) ^ 2 * ∑ i, (w i) ^ 2 ≤
        (s.q : ℝ) ^ 2 * ((s.D : ℝ) * b ^ 2) :=
      mul_le_mul_of_nonneg_left hsum hqnonneg
    _ = 4 * (s.D : ℝ) * (s.q : ℝ) ^ 2 / (k : ℝ) ^ 4 := by
      dsimp [b]
      ring

/-- Any heavy return whose gap divides the dilation gives the affine lift on
the actual one-ninth-scale representative system, with no size restriction
on the gap. -/
theorem OneNinthOuterChoice.heavyReturn_affine {k : ℕ}
    (s : OneNinthPrimeScale k) {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {M j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k M hU a d beta j h)
    (hMscale : 2 * M ≤ k)
    (hk5 : 5 ≤ k) (hdiv : h ∣ oneNinthSourceDilation k) :
    ∃ A B : Fin s.D → ℝ, ∀ z : Fin k,
      yRep s.q s.D (oneNinthSourceDilation k)
        (a + (z.val : CyclicGroup s.q s.D) * d) =
        fun i => A i + (z.val : ℝ) * B i := by
  let lam := oneNinthSourceDilation k
  let u : Fin s.D → ℝ := fun i =>
    xRep s.q s.D (a + (j + h) • d) i - xRep s.q s.D (a + j • d) i
  let v : Fin s.D → ℝ := fun i =>
    yRep s.q s.D lam (a + (j + h) • d) i - yRep s.q s.D lam (a + j • d) i
  have hq : 0 < s.q := by have hq := s.two_le; omega
  have hpos : 0 < h := R.gap_pos
  have hdiv' : h ∣ lam := by simpa [lam] using hdiv
  obtain ⟨T, _, _, _, hY⟩ := R.primitive_return_path hq
  have hvu : ∀ i, v i = (lam : ℝ) * u i := R.dilation_eq
  have hH : s.mesh.H = 1 / (k : ℝ) ^ 2 := by
    simp [OneNinthPrimeScale.mesh, Parameters.meshScale]
  have hMle : (M : ℝ) ≤ (k : ℝ) / 2 := by
    have hcast : 2 * (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMscale
    linarith
  have hmotion : ∀ i, (k : ℝ) * |(lam : ℝ) * u i / h| < 1 / 2 := by
    intro i
    rw [← hvu i]
    have hrate := R.y_rate i
    rw [hH] at hrate
    have hhR : (1 : ℝ) ≤ h := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hpos.ne')
    have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hrate' : |v i| ≤ 4 * (M : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ) := by
      simpa [v] using hrate
    have hbound : (k : ℝ) * (|v i| / (h : ℝ)) ≤ 2 / (k : ℝ) := by
      have hstep : (k : ℝ) * (|v i| / (h : ℝ)) ≤
          (k : ℝ) * ((4 * (M : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ)) / (h : ℝ)) := by
        gcongr
      have hfactor : 4 * (M : ℝ) ≤ 2 * (k : ℝ) := by linarith [hMle]
      have hhlarge : (1 : ℝ) ≤ (h : ℝ) := hhR
      have hkpos2 : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hkR
      have hprod : 2 * (k : ℝ) ≤ 2 * (k : ℝ) * (h : ℝ) :=
        by simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hhlarge
            (show 0 ≤ 2 * (k : ℝ) by positivity))
      have hfour : 4 * (M : ℝ) ≤ 2 * (k : ℝ) * (h : ℝ) := hfactor.trans hprod
      have hcalc : (k : ℝ) *
          ((4 * (M : ℝ) * (1 / (k : ℝ) ^ 2) / (k : ℝ)) / (h : ℝ)) ≤
          2 / (k : ℝ) := by
        field_simp
        nlinarith [hfour, hkpos2]
      linarith
    have hsmall' : 2 / (k : ℝ) < 1 / 2 := by
      apply (div_lt_div_iff₀ hkR (by norm_num : (0 : ℝ) < 2)).2
      nlinarith [show (5 : ℝ) ≤ k by exact_mod_cast hk5]
    have habs : |v i / (h : ℝ)| = |v i| / (h : ℝ) := by
      rw [abs_div, abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < (h : ℝ))]
    simpa [abs_div, abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < (h : ℝ))] using
      hbound.trans_lt hsmall'
  have hsmall : 2 * s.mesh.H * ((k : ℝ) + 1) < 1 := by
    rw [hH]
    have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk5
    have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
    field_simp
    nlinarith [hkR]
  have halpha : s.mesh.alpha ≤ 1 / (s.q : ℝ) ^ s.D := by
    change 1 / (s.q : ℝ) ^ (s.D + 1) ≤ _
    apply one_div_le_one_div_of_le (by positivity)
    have hqR : (1 : ℝ) ≤ s.q := by exact_mod_cast (show 1 ≤ s.q by omega)
    exact pow_le_pow_right₀ hqR (by omega)
  have hsame : ∀ i,
      s.mesh.meshLabel (yRep s.q s.D lam (a + j • d) i) =
      s.mesh.meshLabel (yRep s.q s.D lam (a + (j + h) • d) i) := by
    intro i
    exact congrArg (fun L => L.2 i) (R.start_label.trans R.end_label.symm)
  have hne : j ≠ j + h := by omega
  have hstart : j < k := R.start_lt
  have hend : j + h < k := R.end_lt
  have hlift := s.mesh.short_period_path_lift hq a d T u hpos hdiv' hY
    halpha hmotion hsmall hne hstart hend hsame
  refine ⟨yRep s.q s.D lam a, fun i => (lam : ℝ) * u i / h, ?_⟩
  intro z
  simpa only [nsmul_eq_mul, lam] using hlift z.val z.isLt

/-- Every heavy-return gap not absorbed by the source dilation is beyond
its short-period cutoff. This places the nondividing branch in the long-gap
range, although it does not by itself establish the required long-return
probability estimate. -/
theorem IsHeavyLabelReturn.nondividing_gap_gt_cutoff {k : ℕ}
    {s : OneNinthPrimeScale k} {hU : 0 < oneNinthSourceUniformCount s}
    {a d : CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU a d beta j h)
    (hnd : ¬ h ∣ oneNinthSourceDilation k) :
    fixedScale k < h := by
  by_contra hnot
  have hshort : h ≤ fixedScale k := Nat.le_of_not_gt hnot
  have hmax : h ≤ 2 * k := by
    have hh := R.gap_le
    omega
  have hdiv := OAI.QuantitativeVanDerWaerden.short_period_dvd_dilation
    R.gap_pos hshort hmax
  exact hnd (by simpa [oneNinthSourceDilation] using hdiv)

/-- When the return fiber has density strictly greater than `1/M` and
`M^2 ≤ k`, the closest positive return gap is at most `M`. This sharpens the
generic `2*M` packing bound at exactly the scale needed for dilation. -/
theorem IsHeavyLabelReturn.gap_le_of_density {k : ℕ}
    {mesh : AdaptiveMesh} {q D lam Ucount M : ℕ} {hU : 0 < Ucount}
    {a d : CyclicGroup q D}
    {beta : FullLabel D (Fin Ucount) mesh.Label} {j h : ℕ}
    (R : IsHeavyLabelReturn mesh q D lam Ucount k M hU a d beta j h)
    (hM : 0 < M) (hM2 : M ^ 2 ≤ k)
    (hdense : k < M *
      (fullLabelFiber mesh q D lam Ucount hU k a d beta).card) :
    h ≤ M := by
  let J := fullLabelFiber mesh q D lam Ucount hU k a d beta
  have hJ : J.Nonempty := by
    refine ⟨j, ?_⟩
    exact mem_fullLabelFiber.mpr ⟨R.start_lt, R.start_label⟩
  have hquotM : M ≤ k / M := by
    apply (Nat.le_div_iff_mul_le hM).mpr
    simpa [pow_two, Nat.mul_comm] using hM2
  have hquotCard : k / M < J.card := by
    apply (Nat.div_lt_iff_lt_mul hM).mpr
    simpa [J, Nat.mul_comm] using hdense
  have hcard2 : 2 ≤ J.card := by omega
  have hpack := gap_mul_card_sub_one_le_span J hJ h
    (by
      intro i hi l hl hil
      exact R.minimum i hi l hl hil)
  have hspan : J.max' hJ - J.min' hJ ≤ k - 1 := by
    have hmax : J.max' hJ < k := (mem_fullLabelFiber.mp (J.max'_mem hJ)).1
    have hmin : J.min' hJ < k := (mem_fullLabelFiber.mp (J.min'_mem hJ)).1
    omega
  have hq : M ≤ k / M := hquotM
  have hr : k % M < M := Nat.mod_lt k hM
  have hdecomp : k % M + M * (k / M) = k := Nat.mod_add_div k M
  by_contra hnot
  have hMlt : M + 1 ≤ h := by omega
  have hpackR : (h : ℝ) * ((J.card - 1 : ℕ) : ℝ) ≤
      ((J.max' hJ - J.min' hJ : ℕ) : ℝ) := by exact_mod_cast hpack
  have hMone : 1 ≤ M := by omega
  have hkpos : 0 < k := by
    have hpow : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM
    omega
  have hspanR : ((J.max' hJ - J.min' hJ : ℕ) : ℝ) ≤ (k : ℝ) - 1 := by
    calc
      _ ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hspan
      _ = (k : ℝ) - 1 := by rw [Nat.cast_sub hkpos]; norm_num
  have hqSub : k / M ≤ J.card - 1 := by omega
  have hquotCardR : ((k / M : ℕ) : ℝ) ≤ ((J.card - 1 : ℕ) : ℝ) := by
    exact_mod_cast hqSub
  have hqR : (M : ℝ) ≤ ((k / M : ℕ) : ℝ) := by exact_mod_cast hq
  have hrR : ((k % M : ℕ) : ℝ) < M := by exact_mod_cast hr
  have hdecompR : ((k % M : ℕ) : ℝ) + (M : ℝ) * ((k / M : ℕ) : ℝ) = k := by
    exact_mod_cast hdecomp
  have hMltR : (M : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hMlt
  have hprodLower : ((M : ℝ) + 1) * ((k / M : ℕ) : ℝ) ≤
      (h : ℝ) * ((J.card - 1 : ℕ) : ℝ) :=
    mul_le_mul hMltR hquotCardR (by positivity) (by positivity)
  have hprodUpper : (h : ℝ) * ((J.card - 1 : ℕ) : ℝ) ≤ (k : ℝ) - 1 :=
    hpackR.trans hspanR
  have hgap : ((M : ℝ) + 1) * ((k / M : ℕ) : ℝ) > (k : ℝ) - 1 := by
    nlinarith [hqR, hrR, hdecompR, hM]
  linarith

end

end OAI.QuantitativeVanDerWaerden


