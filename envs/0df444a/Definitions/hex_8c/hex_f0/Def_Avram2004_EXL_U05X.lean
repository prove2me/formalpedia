-- Prove2me | Definitions.hex_8c.hex_f0.Def_Avram2004_EXL_U05X
-- name    : Avram2004_EXL_U05X
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:11:14.637046+00:00
-- url     : https://prove2.me/theorems/8cf001bc-3688-4f8f-ab4c-11524526ad77
-- title:
--   Spectrally negative Lévy library, unit 05X
-- statement:
--   Unit 05X of the supporting library for the exit-problem results of Avram, Kyprianou and Pistorius (2004) on spectrally negative Lévy processes $X$. Together the units establish: the strong Markov property of $X$ at stopping times; the Wiener–Hopf factorisation, i.e. the joint law of the running supremum $S_{e_q}$ and the reflected value $S_{e_q}-X_{e_q}$ at an independent exponential time $e_q$; the Laplace exponent $\psi$ and its right inverse $\Phi(q)$; the existence and uniqueness of the $q$-scale function $W^{(q)}$ characterised by $\int_0^\infty e^{-\beta x}W^{(q)}(x)\,dx = 1/(\psi(\beta)-q)$ for $\beta>\Phi(q)$; and first-passage and reflected-exit times as stopping times.
--
--   This unit contains only definitions and auxiliary lemmas used by later results; it states no theorem of the paper by itself.
-- source:
--   Avram, Kyprianou, Pistorius (2004), Ann. Appl. Probab. 14(1), 215-238; https://arxiv.org/abs/math/0402034

import Definitions.hex_06.hex_56.Def_Avram2004_EXL_U05
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Filter Topology

namespace Avram2004.Markov92562e40

open Filter Topology

lemma reflY_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (y : ℝ) (t : ℝ≥0) (ω : Ω) :
    ∃ M : ℝ, ∀ u : ℝ≥0, u ≤ t → Shared.refl y 0 X u ω ≤ M := by
  obtain ⟨C1, hC1⟩ := supP_bdd hX t ω
  obtain ⟨C2, hC2⟩ := bddAbove_of_cadlag (fun r => -X r ω)
    (fun s => (hX.right_continuous ω s).neg)
    (fun s hs => by
      obtain ⟨l, hl⟩ := hX.left_limits ω s hs
      exact ⟨-l, hl.neg⟩) t
  refine ⟨max y C1 + C2, fun u hu => ?_⟩
  rw [refl_eq_reflQ X y u ω (hX.right_continuous ω) (supP_bdd hX u ω),
    reflQ_eq u y _ (hX.right_continuous ω) (supP_bdd hX u ω)]
  have hS : sSup ((fun z => X z ω) '' Set.Iic u) ≤ C1 :=
    csSup_le ⟨X u ω, u, Set.mem_Iic.2 le_rfl, rfl⟩ (by
      rintro _ ⟨z, hz, rfl⟩
      exact hC1 ⟨z, Set.mem_Iic.2 ((Set.mem_Iic.1 hz).trans hu), rfl⟩)
  have hX2 : -X u ω ≤ C2 := hC2 ⟨u, Set.mem_Iic.2 hu, rfl⟩
  have := max_le_max (le_refl y) hS
  linarith

set_option maxHeartbeats 1000000 in

lemma U_eq_L {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy Q X) (β lam y : ℝ) (hlam : 0 ≤ lam) (h : ℝ → ℝ) (f : ℝ → ℝ≥0∞)
    (hh : ∀ z, 0 ≤ z → 0 ≤ h z ∧ ENNReal.ofReal (h z) = resU Q X β f z) (t : ℝ≥0) (ω : Ω) :
    0 ≤ Real.exp (-β * (t : ℝ)) * h (Shared.refl y 0 X t ω)
      + lam * ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (-β * u + Shared.refl y 0 X u.toNNReal ω) ∧
    ENNReal.ofReal (Real.exp (-β * (t : ℝ)) * h (Shared.refl y 0 X t ω)
      + lam * ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (-β * u + Shared.refl y 0 X u.toNNReal ω)) =
      Lproc Q X β lam y f t ω := by
  obtain ⟨hh0, hh1⟩ := hh _ (reflY_nonneg hX y t ω)
  have hYp : Measurable (fun p : ℝ × Ω => Shared.refl y 0 X (Real.toNNReal p.1) p.2) :=
    (measurable_reflY hX).comp (measurable_const.prodMk measurable_id)
  have hem : Measurable (fun u : ℝ => Real.exp (-β * u + Shared.refl y 0 X u.toNNReal ω)) :=
    Real.measurable_exp.comp ((measurable_const.mul measurable_id).add
      (hYp.comp (measurable_id.prodMk measurable_const)))
  obtain ⟨M, hM⟩ := reflY_bound hX y t ω
  have hfin : ∫⁻ u in Set.Ioc (0 : ℝ) t,
      ENNReal.ofReal (Real.exp (-β * u + Shared.refl y 0 X u.toNNReal ω)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ u in Set.Ioc (0 : ℝ) t,
      ENNReal.ofReal (Real.exp (|β| * t + M))) ?_ ?_
    · rw [setLIntegral_const, Real.volume_Ioc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : -β * u ≤ |β| * t := by
        have := neg_abs_le β
        have hu0 : 0 ≤ u := hu.1.le
        have hut : u ≤ (t : ℝ) := hu.2
        nlinarith [abs_nonneg β]
      have h2 := hM (Real.toNNReal u) ((Real.toNNReal_le_iff_le_coe).2 hu.2)
      linarith
  have hint : ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (-β * u + Shared.refl y 0 X u.toNNReal ω) =
      (∫⁻ u in Set.Ioc (0 : ℝ) t,
        ENNReal.ofReal (Real.exp (-β * u + Shared.refl y 0 X u.toNNReal ω))).toReal := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => (Real.exp_pos _).le)
        hem.aestronglyMeasurable]
  have hI0 : 0 ≤ ∫ u in (0 : ℝ)..(t : ℝ), Real.exp (-β * u + Shared.refl y 0 X u.toNNReal ω) := by
    rw [hint]; exact ENNReal.toReal_nonneg
  have hA0 : 0 ≤ Real.exp (-β * (t : ℝ)) * h (Shared.refl y 0 X t ω) :=
    mul_nonneg (Real.exp_pos _).le hh0
  refine ⟨add_nonneg hA0 (mul_nonneg hlam hI0), ?_⟩
  have hRHS : Lproc Q X β lam y f t ω =
      ENNReal.ofReal (Real.exp (-(β * t))) * ENNReal.ofReal (h (Shared.refl y 0 X t ω)) +
        ENNReal.ofReal lam * ∫⁻ u in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-β * u + Shared.refl y 0 X u.toNNReal ω)) := by
    rw [Lproc, ← hh1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun u => ?_
    rw [runG, ← ENNReal.ofReal_mul hlam, neg_mul]
  rw [hRHS, ENNReal.ofReal_add hA0 (mul_nonneg hlam hI0), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul hlam, hint, ENNReal.ofReal_toReal hfin, neg_mul]

end Avram2004.Markov92562e40


