-- Prove2me | Definitions.hex_a3.hex_d3.Def_MonotoneMVJump_CE_Mom
-- name    : MonotoneMVJump_CE_Mom
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:56:10.207056+00:00
-- url     : https://prove2.me/theorems/a3d39b74-e3b0-55be-8387-9c21b56d9522
-- title:
--   Moments of the jump sum
-- statement:
--   For $S_s=\sum_{\text{atoms }(u,p),\ 0<u\le s}|p|$ we prove: $S_s$ is $\mathcal F_s$-measurable, $E[S_s]=s\,m_1$ with $m_1=1/7$, and $E[S_s^2]<\infty$ (because $\int p^2\,d\nu<\infty$).
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_ef.hex_cb.Def_MonotoneMVJump_CE_Factor
import Definitions.hex_ce.hex_38.Def_MonotoneMVJump_CE_Atoms

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

/-- Cauchy–Schwarz for `ℝ≥0∞`-valued series with finite terms -/
lemma tsum_mul_sq_le (f g : ℕ → ℝ≥0∞) (hf : ∀ j, f j ≠ ⊤) (hg : ∀ j, g j ≠ ⊤) :
    (∑' j, f j * g j) ^ 2 ≤ (∑' j, f j ^ 2) * ∑' j, g j ^ 2 := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_pow]
  refine iSup_le fun n => ?_
  calc (∑ j ∈ Finset.range n, f j * g j) ^ 2
      ≤ (∑ j ∈ Finset.range n, f j ^ 2) * ∑ j ∈ Finset.range n, g j ^ 2 := by
        lift f to ℕ → ℝ≥0 using hf
        lift g to ℕ → ℝ≥0 using hg
        have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) f g
        have h2 := (ENNReal.coe_le_coe.mpr this)
        push_cast at h2
        exact h2
    _ ≤ (∑' j, f j ^ 2) * ∑' j, g j ^ 2 :=
        mul_le_mul' (ENNReal.sum_le_tsum _) (ENNReal.sum_le_tsum _)

/-- second moment of the Poisson law -/
lemma lintegral_sq_poisson (r : ℝ≥0) :
    ∫⁻ n, ((n : ℝ≥0∞)) ^ 2 ∂(poissonMeasure r) = ENNReal.ofReal ((r : ℝ) ^ 2 + r) := by
  rw [lintegral_countable']
  have hs : HasSum (fun n : ℕ => ((n : ℝ) ^ 2) * (poissonMeasure r).real {n})
      ((r : ℝ) ^ 2 + r) := by
    convert (poissonFactorialMoment2_hasSum r).add (poissonExpectation_hasSum r) using 1
    funext n; ring
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul (by positivity), measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg n)]
  simp

lemma nu_singleton (j : ℕ) : nu {d j} = w j := by
  rw [nu_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single j]
  · simp
  · intro k hk
    have : d k ≠ d j := fun h => hk (d_injective h)
    simp [this]

lemma mI_rect (a b : ℝ≥0) (j : ℕ) :
    mI (Set.Ioc a b ×ˢ {d j}) = ENNReal.ofReal ((b : ℝ) - a) * w j := by
  unfold mI; rw [Measure.prod_prod, lebPos_Ioc, nu_singleton]


lemma m1_eq : m1 = 1 / 7 := by
  have h := lintegral_nu_one
  simp only [pow_one] at h
  rw [m1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => abs_nonneg p)
    (by fun_prop), h, ENNReal.toReal_ofReal (by norm_num)]

lemma w_le_one (j : ℕ) : w j ≤ 1 := by
  unfold w wr
  rw [ENNReal.ofReal_le_one]
  exact pow_le_one₀ (by norm_num) (by norm_num)

section Omega0

variable {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} [IsProbabilityMeasure μp]
  (K : ℕ → Ωp → ℕ) (X : ℕ → ℕ → Ωp → ℝ≥0 × ℝ)

omit [MeasurableSpace Ωp] in
lemma N00_mark (ω : Ω0 Ωp) (q : ℝ≥0 × ℝ) (hq : q ∈ N00 K X ω) : q.2 ∈ Set.range d := by
  obtain ⟨i, ⟨hi, hg⟩, rfl⟩ := hq
  exact hg.2.1 i hi

omit [MeasurableSpace Ωp] in
lemma hfin00 : ∀ (ω : Ω0 Ωp) (T : ℝ≥0), {q | q ∈ N00 K X ω ∧ q.1 ≤ T}.Finite :=
  N00_finite K X

/-- the sum of the marks of the atoms in `(0, s]` -/
noncomputable def Ssum (s : ℝ≥0) (ω : Ω0 Ωp) : ℝ :=
  ∑ q ∈ Fs (N00 K X) (hfin00 K X) ω s, |q.2|

omit [MeasurableSpace Ωp] in
lemma Ssum_nonneg (s : ℝ≥0) (ω : Ω0 Ωp) : 0 ≤ Ssum K X s ω :=
  Finset.sum_nonneg fun q _ => abs_nonneg _

omit [MeasurableSpace Ωp] in
lemma ofReal_Ssum (s : ℝ≥0) (ω : Ω0 Ωp) :
    ENNReal.ofReal (Ssum K X s ω) =
      ∑' j, ENNReal.ofReal (d j) * cnt (N00 K X) ω (Set.Ioc 0 s ×ˢ {d j}) := by
  rw [Ssum, ENNReal.ofReal_sum_of_nonneg (fun q _ => abs_nonneg _)]
  have := sum_eq_tsum_cnt (N00 K X) (N00_mark K X) ω (Fs (N00 K X) (hfin00 K X) ω s)
    (Set.Ioc 0 s) (fun q => by rw [mem_Fs]; simp [Set.mem_Ioc]) (fun p => ENNReal.ofReal |p|)
  rw [this]
  refine tsum_congr fun j => ?_
  rw [abs_of_pos (d_pos j)]

omit [MeasurableSpace Ωp] in
lemma Ssum_eq_toReal (s : ℝ≥0) (ω : Ω0 Ωp) :
    Ssum K X s ω = (∑' j, ENNReal.ofReal (d j) * cnt (N00 K X) ω (Set.Ioc 0 s ×ˢ {d j})).toReal := by
  rw [← ofReal_Ssum, ENNReal.toReal_ofReal (Ssum_nonneg K X s ω)]

variable (hK : ∀ k, Measurable (K k)) (hX : ∀ k n, Measurable (X k n))
  (hd : IsPoissonPointFamily K X mI μp)
include hK hX hd

lemma measurable_filt_cnt (s : ℝ≥0) {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B)
    (hBs : B ⊆ Set.Iic s ×ˢ Set.univ) :
    Measurable[(M0 μp K X).filt s] (fun ω => cnt (N00 K X) ω B) :=
  Measurable.of_comap_le (le_inf (measurable_cnt_N00 K X hK hX hd hB).comap_le
    ((le_iSup₂ (f := fun B (_ : MeasurableSet B ∧ B ⊆ Set.Iic s ×ˢ Set.univ) =>
      MeasurableSpace.comap (fun ω => cnt (N00 K X) ω B) inferInstance) B ⟨hB, hBs⟩).trans
      le_sup_right))

lemma measurable_filt_Ssum (s : ℝ≥0) : Measurable[(M0 μp K X).filt s] (Ssum K X s) := by
  have : Ssum K X s = fun ω =>
      (∑' j, ENNReal.ofReal (d j) * cnt (N00 K X) ω (Set.Ioc 0 s ×ˢ {d j})).toReal :=
    funext (Ssum_eq_toReal K X s)
  rw [this]
  refine Measurable.ennreal_toReal (Measurable.ennreal_tsum fun j => ?_)
  exact (measurable_filt_cnt K X hK hX hd s (measurableSet_Ioc.prod (measurableSet_singleton _))
    (Set.prod_mono (fun x hx => hx.2) (Set.subset_univ _))).const_mul _

lemma measurable_Ssum (s : ℝ≥0) : Measurable (Ssum K X s) :=
  (measurable_filt_Ssum K X hK hX hd s).mono ((M0 μp K X).filt.le s) le_rfl

lemma lintegral_cnt_sq {A : Set (ℝ≥0 × ℝ)} (hA : MeasurableSet A) (hfin : mI A < ⊤) :
    ∫⁻ ω, cnt (N00 K X) ω A ^ 2 ∂(P0 μp) =
      ENNReal.ofReal (((mI A).toNNReal : ℝ) ^ 2 + (mI A).toNNReal) := by
  simp_rw [cnt_N00 K X hK hX _ hA]
  rw [(mp3 μp).lintegral_comp (f := fun ω' => Mmod K X ω' A ^ 2)
    ((measurable_Mmod_apply K X hK hX hd hA).pow_const 2)]
  have hlaw := (Mmod_V8 K X hK hX hd).1.2.2.1 A hA hfin
  rw [← lintegral_map (f := fun y : ℝ≥0∞ => y ^ 2) (by fun_prop)
    (measurable_Mmod_apply K X hK hX hd hA), hlaw,
    lintegral_map (by fun_prop) (by fun_prop)]
  exact lintegral_sq_poisson _

lemma lintegral_cnt_rect (s : ℝ≥0) (j : ℕ) :
    ∫⁻ ω, cnt (N00 K X) ω (Set.Ioc 0 s ×ˢ {d j}) ∂(P0 μp) = ENNReal.ofReal s * w j := by
  rw [lintegral_cnt_N00 K X hK hX hd (measurableSet_Ioc.prod (measurableSet_singleton _)),
    mI_rect]
  simp

lemma lintegral_ofReal_Ssum (s : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Ssum K X s ω) ∂(P0 μp) = ENNReal.ofReal (s * m1) := by
  simp_rw [ofReal_Ssum]
  rw [lintegral_tsum (fun j => ((measurable_cnt_N00 K X hK hX hd
    (measurableSet_Ioc.prod (measurableSet_singleton _))).const_mul _).aemeasurable)]
  simp_rw [lintegral_const_mul _ (measurable_cnt_N00 K X hK hX hd
    (measurableSet_Ioc.prod (measurableSet_singleton _))), lintegral_cnt_rect K X hK hX hd]
  have h1 : ∑' j, ENNReal.ofReal (d j) * (ENNReal.ofReal s * w j)
      = ENNReal.ofReal s * ∑' j, w j * ENNReal.ofReal |d j| := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [abs_of_pos (d_pos j)]; ring
  rw [h1, ← lintegral_nu (fun p => ENNReal.ofReal |p|)]
  have h2 := lintegral_nu_one
  simp only [pow_one] at h2
  rw [h2, ← ENNReal.ofReal_mul (NNReal.coe_nonneg s), m1_eq]

lemma integral_Ssum (s : ℝ≥0) : ∫ ω, Ssum K X s ω ∂(P0 μp) = s * m1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (Ssum_nonneg K X s))
    (measurable_Ssum K X hK hX hd s).aestronglyMeasurable, lintegral_ofReal_Ssum K X hK hX hd,
    ENNReal.toReal_ofReal (mul_nonneg (NNReal.coe_nonneg s) m1_nonneg)]

omit hK hX hd [IsProbabilityMeasure μp] in
lemma cnt_ne_top (ω : Ω0 Ωp) (s : ℝ≥0) (j : ℕ) :
    cnt (N00 K X) ω (Set.Ioc 0 s ×ˢ {d j}) ≠ ⊤ := by
  unfold cnt
  have hf : (N00 K X ω ∩ Set.Ioc 0 s ×ˢ {d j}).Finite :=
    (hfin00 K X ω s).subset fun q hq => ⟨hq.1, hq.2.1.2⟩
  exact ENat.toENNReal_ne_top.mpr hf.encard_lt_top.ne

lemma lintegral_cnt_rect_sq_le (s : ℝ≥0) (j : ℕ) :
    ∫⁻ ω, cnt (N00 K X) ω (Set.Ioc 0 s ×ˢ {d j}) ^ 2 ∂(P0 μp) ≤
      ENNReal.ofReal (((s : ℝ) ^ 2 + s) * wr j) := by
  have hA : MeasurableSet (Set.Ioc 0 s ×ˢ {d j}) := measurableSet_Ioc.prod (measurableSet_singleton _)
  have hm : mI (Set.Ioc 0 s ×ˢ {d j}) = ENNReal.ofReal (s * wr j) := by
    rw [mI_rect, w, ← ENNReal.ofReal_mul (by simp)]; simp
  rw [lintegral_cnt_sq K X hK hX hd hA (by rw [hm]; exact ENNReal.ofReal_lt_top), hm]
  have hr : ((ENNReal.ofReal (s * wr j)).toNNReal : ℝ) = s * wr j := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (mul_nonneg (by simp) (wr_pos j).le)]
  rw [hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : wr j ≤ 1 := by unfold wr; exact pow_le_one₀ (by norm_num) (by norm_num)
  have h0 := (wr_pos j).le
  have hs : (0 : ℝ) ≤ s := by simp
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (s : ℝ)) h0)]

lemma lintegral_Ssum_sq_lt_top (s : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (Ssum K X s ω) ^ 2 ∂(P0 μp) < ⊤ := by
  set f : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal ((3 / 4 : ℝ) ^ (j + 1)) with hf
  set g : ℕ → Ω0 Ωp → ℝ≥0∞ := fun j ω =>
    ENNReal.ofReal ((4 / 3 : ℝ) ^ (j + 1) * d j) * cnt (N00 K X) ω (Set.Ioc 0 s ×ˢ {d j}) with hg
  have hfg : ∀ ω, ENNReal.ofReal (Ssum K X s ω) = ∑' j, f j * g j ω := by
    intro ω
    rw [ofReal_Ssum]
    refine tsum_congr fun j => ?_
    simp only [hf, hg, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_pow]
    norm_num
  have hle : ∀ ω, ENNReal.ofReal (Ssum K X s ω) ^ 2 ≤ (∑' j, f j ^ 2) * ∑' j, g j ω ^ 2 := by
    intro ω
    rw [hfg]
    exact tsum_mul_sq_le _ _ (fun j => ENNReal.ofReal_ne_top)
      (fun j => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (cnt_ne_top K X ω s j))
  have hgm : ∀ j, Measurable (g j) := fun j =>
    (measurable_cnt_N00 K X hK hX hd (measurableSet_Ioc.prod (measurableSet_singleton _))).const_mul _
  calc ∫⁻ ω, ENNReal.ofReal (Ssum K X s ω) ^ 2 ∂(P0 μp)
      ≤ ∫⁻ ω, (∑' j, f j ^ 2) * ∑' j, g j ω ^ 2 ∂(P0 μp) := lintegral_mono hle
    _ = (∑' j, f j ^ 2) * ∑' j, ∫⁻ ω, g j ω ^ 2 ∂(P0 μp) := by
        rw [lintegral_const_mul _ (Measurable.ennreal_tsum fun j => (hgm j).pow_const 2),
          lintegral_tsum fun j => ((hgm j).pow_const 2).aemeasurable]
    _ ≤ (∑' j, ENNReal.ofReal ((9 / 16 : ℝ) ^ (j + 1))) *
          ∑' j, ENNReal.ofReal (((s : ℝ) ^ 2 + s) * (8 / 9 : ℝ) ^ (j + 1)) := by
        refine mul_le_mul' (le_of_eq (tsum_congr fun j => ?_)) (ENNReal.tsum_le_tsum fun j => ?_)
        · simp only [hf]
          rw [← ENNReal.ofReal_pow (by positivity)]
          congr 1
          rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
        · simp only [hg, mul_pow]
          rw [lintegral_const_mul _ ((measurable_cnt_N00 K X hK hX hd
            (measurableSet_Ioc.prod (measurableSet_singleton _))).pow_const 2)]
          calc _ ≤ ENNReal.ofReal ((4 / 3 : ℝ) ^ (j + 1) * d j) ^ 2 *
                ENNReal.ofReal (((s : ℝ) ^ 2 + s) * wr j) :=
                mul_le_mul' le_rfl (lintegral_cnt_rect_sq_le K X hK hX hd s j)
            _ = _ := by
                rw [← ENNReal.ofReal_pow (by have := d_pos j; positivity),
                  ← ENNReal.ofReal_mul (by have := d_pos j; positivity)]
                congr 1
                unfold d wr
                have key : ∀ n : ℕ, ((4 / 3 : ℝ) ^ n * 4 ^ n) ^ 2 * (1 / 32) ^ n = (8 / 9) ^ n := by
                  intro n
                  rw [← mul_pow, ← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
                  norm_num
                rw [← key (j + 1)]
                ring
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ?_ ?_
        · rw [tsum_ofReal_geom _ (by norm_num) (by norm_num)]; exact ENNReal.ofReal_lt_top
        · have : ∀ j : ℕ, ENNReal.ofReal (((s : ℝ) ^ 2 + s) * (8 / 9 : ℝ) ^ (j + 1)) =
              ENNReal.ofReal ((s : ℝ) ^ 2 + s) * ENNReal.ofReal ((8 / 9 : ℝ) ^ (j + 1)) :=
            fun j => ENNReal.ofReal_mul (by positivity)
          simp_rw [this]
          rw [ENNReal.tsum_mul_left, tsum_ofReal_geom _ (by norm_num) (by norm_num)]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end Omega0

end MonotoneMVJump.Compare.CE


