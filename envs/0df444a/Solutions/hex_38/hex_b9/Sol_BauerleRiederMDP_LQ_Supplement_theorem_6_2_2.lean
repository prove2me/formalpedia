-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_6_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:04:39.808088+00:00
-- url     : https://prove2.me/submissions/521bfbd6-8453-4ffa-9cc8-efa80c34ff74

import Mathlib
import Definitions.hex_1b.hex_c1.Def_BauerleRiederMDP_PartialObs_Market
import Definitions.hex_8e.hex_60.Def_BauerleRiederMDP_PartialObs_Market_Phi
import Definitions.hex_5a.hex_93.Def_BauerleRiederMDP_PartialObs_Market_filter
import Definitions.hex_2a.hex_39.Def_BauerleRiederMDP_PartialObs_Market_returnLaw
import Definitions.hex_25.hex_f5.Def_BauerleRiederMDP_PartialObs_FM62
import Definitions.hex_55.hex_83.Def_BauerleRiederMDP_PartialObs_wealth
import Definitions.hex_64.hex_3b.Def_BauerleRiederMDP_PartialObs_markovWealth
import Definitions.hex_f4.hex_3d.Def_BauerleRiederMDP_PartialObs_markovStrategy
import Definitions.hex_1c.hex_da.Def_BauerleRiederMDP_PartialObs_S0
import Definitions.hex_30.hex_06.Def_BauerleRiederMDP_PartialObs_dUnder
import Definitions.hex_a4.hex_d1.Def_BauerleRiederMDP_PartialObs_ell
import Definitions.hex_b6.hex_3f.Def_BauerleRiederMDP_PartialObs_Cmat
import Definitions.hex_86.hex_0f.Def_BauerleRiederMDP_PartialObs_dSeq
import Definitions.hex_8f.hex_fb.Def_BauerleRiederMDP_LQ_Supplement_qpValue

open MeasureTheory
open BauerleRiederMDP.PartialObs
open Matrix

open BauerleRiederMDP
open BauerleRiederMDP.LQ
open BauerleRiederMDP.LQ.Supplement

/-- **Theorem 6.2.2** (QP(b) under partial observation) (Bäuerle & Rieder, *Markov Decision
Processes with Applications to Finance* (2011), Theorem 6.2.2, p.186, PDF 199, setting of §6.2,
pp.184–185, PDF 197–198). For the solution of the Markov Decision Problem QP(b) it holds:
a) the value functions are `V_n(x, ρ) = (x S^0_N / S^0_n − b)² d_n(ρ)`, with `(d_n)` of (6.7), and
`V_0(x_0, Q_0)` is the value of QP(b);
b) with `f*_n(x, ρ) = (b S^0_n / S^0_N − x) C_{n+1}(ρ)^{−1} ℓ_{n+1}(ρ)`, the portfolio strategy
`π* = (f_0, …, f_{N−1})`, `f_n(h_n) := f*_n(x_n, μ_n(·|h_n))`, is optimal for QP(b);
c) `𝔼^{π*}_{x_0}[X_N] = x_0 S^0_N d_0(Q_0) + b(1 − d_0(Q_0))` and
`𝔼^{π*}_{x_0}[X_N²] = (x_0 S^0_N)² d_0(Q_0) + b²(1 − d_0(Q_0))`.

**Formalization Note.** The market, Assumption (FM) of §6.2 (the published `FM62`, with second
moments bounded uniformly in `y`), `S^0_n`, the filter and the functions `d̲`, `ℓ`, `C`, `d` of (6.7)
are the published `PartialObs` objects; the book's `d_n` for horizon `N` is `dSeq M (N − n)` (stages
to go). `V_n` is `qpValue`, an infimum over all history-dependent policies from time `n`, for
`n ≤ N`. Assumption (FM)(iv), `x_0 S^0_N < μ`, concerns the mean-variance level `μ`, which does
not occur in QP(b). In b) and c) `π*` is the published `markovStrategy` started from `(x_0, Q_0)`;
optimality is `𝔼[(X_N − b)²] = V_0(x_0, Q_0)`, the moments are Bochner integrals under the market
law `M.returnLaw M.Q0 N`, and `X_N` is square integrable. -/
theorem solution {EY : Type*} [MeasurableSpace EY] [StandardBorelSpace EY] {d : ℕ}
    (M : Market EY d) (i : ℕ → ℝ) (hi : ∀ n, 0 ≤ i n) (hFM : FM62 M) (N : ℕ) (b : ℝ) :
    let fstar : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ := fun n p =>
      (b * S0 i n / S0 i N - p.1) •
        ((Cmat M (dSeq M (N - (n + 1))) p.2)⁻¹ *ᵥ ell M (dSeq M (N - (n + 1))) p.2)
    -- a)
    (∀ (n : ℕ) (x : ℝ) (ρ : ProbabilityMeasure EY), n ≤ N →
      qpValue M i N b n x ρ =
        ENNReal.ofReal ((x * S0 i N / S0 i n - b) ^ 2 * dSeq M (N - n) ρ)) ∧
    -- b) and c)
    (∀ x0 : ℝ,
      let πstar := markovStrategy M i x0 M.Q0 fstar
      let P := M.returnLaw M.Q0 N
      let X := wealth i x0 πstar N
      (∀ k < N, Measurable (πstar k)) ∧ MemLp X 2 P ∧
        ∫⁻ r, ENNReal.ofReal ((X r - b) ^ 2) ∂P = qpValue M i N b 0 x0 M.Q0 ∧
        ∫ r, X r ∂P = x0 * S0 i N * dSeq M N M.Q0 + b * (1 - dSeq M N M.Q0) ∧
        ∫ r, X r ^ 2 ∂P = (x0 * S0 i N) ^ 2 * dSeq M N M.Q0 + b ^ 2 * (1 - dSeq M N M.Q0)) := by
          intro fstar
          have A_prob : ∀ (ρ : ProbabilityMeasure EY) (n : ℕ),
              IsProbabilityMeasure (M.returnLaw ρ n) := by
            have hsnoc : ∀ m : ℕ, Measurable (fun x : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
                (Fin.snoc x.1 x.2 : Fin (m+1) → Fin d → ℝ)) := by
              intro m
              refine measurable_pi_iff.mpr (fun i => ?_)
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp only [Fin.snoc_last]; exact measurable_snd
              · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
            have hg : ∀ m : ℕ, Measurable (fun x : ((Fin m → Fin d → ℝ) × EY) × ((Fin d → ℝ) × EY) =>
                ((Fin.snoc x.1.1 x.2.1 : Fin (m+1) → Fin d → ℝ), x.2.2)) := fun m =>
              ((hsnoc m).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
            have hgp : ∀ (m : ℕ) (p : (Fin m → Fin d → ℝ) × EY), Measurable (fun q : (Fin d → ℝ) × EY =>
                ((Fin.snoc p.1 q.1 : Fin (m+1) → Fin d → ℝ), q.2)) := fun m p =>
              (hg m).comp measurable_prodMk_left
            have hμ : ∀ m : ℕ, Measurable (fun p : (Fin m → Fin d → ℝ) × EY =>
                ((M.QR p.2).prod (M.QY p.2)).map (fun q => ((Fin.snoc p.1 q.1 : Fin (m+1) → Fin d → ℝ), q.2))) := by
              intro m
              refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
              have := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
                (κ := (ProbabilityTheory.Kernel.prod M.QR M.QY).comap Prod.snd measurable_snd) ((hg m) hs)
              convert this using 1
              funext p
              rw [Measure.map_apply (hgp m p) hs,
                ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.prod_apply]
              rfl
            have hJ : ∀ (ρ : ProbabilityMeasure EY) (n : ℕ), IsProbabilityMeasure (M.jointLaw ρ n) := by
              intro ρ n
              induction n with
              | zero =>
                simp only [Market.jointLaw]
                exact Measure.isProbabilityMeasure_map (by fun_prop)
              | succ n ih =>
                simp only [Market.jointLaw]
                refine isProbabilityMeasure_bind (hμ n).aemeasurable (Filter.Eventually.of_forall fun p => ?_)
                exact Measure.isProbabilityMeasure_map (hgp n p).aemeasurable
            intro ρ n
            exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
          have A_firstStep : ∀ (n : ℕ) (ρ : ProbabilityMeasure EY)
              (G : (Fin (n+1) → Fin d → ℝ) → ENNReal), Measurable G →
              ∫⁻ r, G r ∂M.returnLaw ρ (n+1) =
                ∫⁻ y, ∫⁻ z, ∫⁻ r, G (Fin.cons z r) ∂M.returnLaw (M.Phi ρ z) n ∂M.QR y ∂(ρ : Measure EY) := by
            have := M.sigmaFinite_lam
            have := M.sigmaFinite_nu
            have hqR : Measurable (Function.uncurry M.qR) := M.measurable_qR
            have hqY : Measurable (Function.uncurry M.qY) := M.measurable_qY
            have B : ∀ (ρ : ProbabilityMeasure EY) (F : (Fin d → ℝ) × EY → ENNReal), Measurable F →
                ∫⁻ y, ∫⁻ z, ∫⁻ y', F (z, y') ∂M.QY y ∂M.QR y ∂(ρ : Measure EY) =
                ∫⁻ y, ∫⁻ z, ∫⁻ y', F (z, y') ∂(M.Phi ρ z : Measure EY) ∂M.QR y ∂(ρ : Measure EY) := by
              intro ρ F hF
              have hQY1 : ∀ y, ∫⁻ y', M.qY y y' ∂M.nu = 1 := fun y => by
                have := measure_univ (μ := M.QY y)
                rwa [M.QY_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
              have hQR1 : ∀ y, ∫⁻ z, M.qR y z ∂M.lam = 1 := fun y => by
                have := measure_univ (μ := M.QR y)
                rwa [M.QR_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
              have mqR : ∀ y, Measurable (M.qR y) := fun y => hqR.comp measurable_prodMk_left
              have mqY : ∀ y, Measurable (M.qY y) := fun y => hqY.comp measurable_prodMk_left
              have mqR' : ∀ z, Measurable (fun y => M.qR y z) := fun z => hqR.comp measurable_prodMk_right
              obtain ⟨h, hh_def⟩ : ∃ h : (Fin d → ℝ) → EY → ENNReal,
                  ∀ z y', h z y' = ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY) := ⟨_, fun _ _ => rfl⟩
              have hh : Measurable (Function.uncurry h) := by
                have : Function.uncurry h = fun w : (Fin d → ℝ) × EY =>
                    ∫⁻ y, M.qR y w.1 * M.qY y w.2 ∂(ρ : Measure EY) := by
                  funext w; exact hh_def w.1 w.2
                rw [this]
                exact Measurable.lintegral_prod_right'
                  (f := fun w : ((Fin d → ℝ) × EY) × EY => M.qR w.2 w.1.1 * M.qY w.2 w.1.2)
                  ((hqR.comp (measurable_snd.prodMk measurable_fst.fst)).mul
                    (hqY.comp (measurable_snd.prodMk measurable_fst.snd)))
              obtain ⟨c, hc_def⟩ : ∃ c : (Fin d → ℝ) → ENNReal, ∀ z, c z = ∫⁻ y', h z y' ∂M.nu :=
                ⟨_, fun _ => rfl⟩
              have mF : ∀ z, Measurable (fun y' => F (z, y')) := fun z => hF.comp measurable_prodMk_left
              have mh : ∀ z, Measurable (fun y' => h z y') := fun z => hh.comp measurable_prodMk_left
              have mqYF : ∀ y z, Measurable (fun y' => M.qY y y' * F (z, y')) := fun y z => (mqY y).mul (mF z)
              have mqRqY : ∀ z y', Measurable (fun y => M.qR y z * M.qY y y') := fun z y' =>
                (mqR' z).mul (hqY.comp measurable_prodMk_right)
              have hcm : Measurable c := by
                have : c = fun z => ∫⁻ y', Function.uncurry h (z, y') ∂M.nu := by
                  funext z; exact hc_def z
                rw [this]; exact hh.lintegral_prod_right'
              have hc2 : ∀ z, c z = ∫⁻ y', ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY) ∂M.nu := by
                intro z; simp only [hc_def, hh_def]
              have hc1 : ∀ z, c z = ∫⁻ y, M.qR y z ∂(ρ : Measure EY) := by
                intro z
                rw [hc2, lintegral_lintegral_swap]
                · refine lintegral_congr fun y => ?_
                  rw [lintegral_const_mul _ (mqY y), hQY1, mul_one]
                · exact ((hqR.comp (measurable_snd.prodMk measurable_const)).mul
                    (hqY.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
              have hcint : ∫⁻ z, c z ∂M.lam = 1 := by
                simp_rw [hc1]
                rw [lintegral_lintegral_swap]
                · simp_rw [hQR1]; simp
                · exact (hqR.comp (measurable_snd.prodMk measurable_fst)).aemeasurable
              have hcfin : ∀ᵐ z ∂M.lam, c z < ⊤ := ae_lt_top hcm (by rw [hcint]; simp)
              have LHS : ∫⁻ y, ∫⁻ z, ∫⁻ y', F (z, y') ∂M.QY y ∂M.QR y ∂(ρ : Measure EY)
                  = ∫⁻ z, ∫⁻ y', h z y' * F (z, y') ∂M.nu ∂M.lam := by
                calc _ = ∫⁻ y, ∫⁻ z, ∫⁻ y', M.qR y z * (M.qY y y' * F (z, y')) ∂M.nu ∂M.lam
                        ∂(ρ : Measure EY) := by
                      refine lintegral_congr fun y => ?_
                      have e1 : ∀ z, ∫⁻ y', F (z, y') ∂M.QY y = ∫⁻ y', M.qY y y' * F (z, y') ∂M.nu :=
                        fun z => by
                          rw [M.QY_eq, lintegral_withDensity_eq_lintegral_mul _ (mqY y) (mF z)]
                          rfl
                      simp_rw [e1]
                      rw [M.QR_eq, lintegral_withDensity_eq_lintegral_mul _ (mqR y) ?_]
                      · refine lintegral_congr fun z => ?_
                        simp only [Pi.mul_apply]
                        rw [← lintegral_const_mul _ (mqYF y z)]
                      · exact Measurable.lintegral_prod_right'
                          (f := fun w : (Fin d → ℝ) × EY => M.qY y w.2 * F w)
                          ((hqY.comp (measurable_const.prodMk measurable_snd)).mul hF)
                  _ = ∫⁻ z, ∫⁻ y, ∫⁻ y', M.qR y z * (M.qY y y' * F (z, y')) ∂M.nu ∂(ρ : Measure EY)
                        ∂M.lam := by
                      apply lintegral_lintegral_swap
                      apply Measurable.aemeasurable
                      exact Measurable.lintegral_prod_right'
                        (f := fun w : (EY × (Fin d → ℝ)) × EY =>
                          M.qR w.1.1 w.1.2 * (M.qY w.1.1 w.2 * F (w.1.2, w.2)))
                        ((hqR.comp measurable_fst).mul
                          ((hqY.comp (measurable_fst.fst.prodMk measurable_snd)).mul
                            (hF.comp (measurable_fst.snd.prodMk measurable_snd))))
                  _ = ∫⁻ z, ∫⁻ y', ∫⁻ y, M.qR y z * (M.qY y y' * F (z, y')) ∂(ρ : Measure EY) ∂M.nu
                        ∂M.lam := by
                      refine lintegral_congr fun z => ?_
                      apply lintegral_lintegral_swap
                      apply Measurable.aemeasurable
                      exact (hqR.comp (measurable_fst.prodMk measurable_const)).mul
                        (hqY.mul (hF.comp (measurable_const.prodMk measurable_snd)))
                  _ = _ := by
                      refine lintegral_congr fun z => lintegral_congr fun y' => ?_
                      rw [hh_def]
                      simp_rw [← mul_assoc]
                      rw [lintegral_mul_const _ (mqRqY z y')]
              have hH : ∀ z, ∫⁻ y', F (z, y') ∂(M.Phi ρ z : Measure EY) =
                  if c z ≠ 0 ∧ c z ≠ ⊤ then (c z)⁻¹ * ∫⁻ y', h z y' * F (z, y') ∂M.nu
                  else ∫⁻ y', F (z, y') ∂(ρ : Measure EY) := by
                intro z
                by_cases hc : c z ≠ 0 ∧ c z ≠ ⊤
                · have hc' : (∫⁻ y', ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY) ∂M.nu) ≠ 0 ∧
                      (∫⁻ y', ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY) ∂M.nu) ≠ ⊤ := by
                    rw [← hc2]; exact hc
                  have hP : (M.Phi ρ z : Measure EY) =
                      (∫⁻ y', ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY) ∂M.nu)⁻¹ •
                        M.nu.withDensity (fun y' => ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY)) := by
                    unfold Market.Phi
                    exact congrArg (fun P : ProbabilityMeasure EY => (P : Measure EY)) (dif_pos hc')
                  rw [if_pos hc, hP]
                  rw [lintegral_smul_measure,
                    lintegral_withDensity_eq_lintegral_mul _ ?_ (mF z)]
                  · rw [← hc2, smul_eq_mul]; congr 1
                    refine lintegral_congr fun y' => ?_
                    simp only [Pi.mul_apply, hh_def]
                  · have : (fun y' => ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY)) = h z := by
                      funext y'; rw [hh_def]
                    rw [this]; exact hh.comp measurable_prodMk_left
                · have hc' : ¬ ((∫⁻ y', ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY) ∂M.nu) ≠ 0 ∧
                      (∫⁻ y', ∫⁻ y, M.qR y z * M.qY y y' ∂(ρ : Measure EY) ∂M.nu) ≠ ⊤) := by
                    rw [← hc2]; exact hc
                  have hP : (M.Phi ρ z : Measure EY) = ρ := by
                    unfold Market.Phi
                    exact congrArg (fun P : ProbabilityMeasure EY => (P : Measure EY)) (dif_neg hc')
                  rw [if_neg hc, hP]
              have hHm : Measurable (fun z => ∫⁻ y', F (z, y') ∂(M.Phi ρ z : Measure EY)) := by
                simp_rw [hH]
                refine Measurable.ite ?_ ?_ ?_
                · exact (hcm (measurableSet_singleton 0)).compl.inter (hcm (measurableSet_singleton ⊤)).compl
                · exact hcm.inv.mul (Measurable.lintegral_prod_right'
                    (f := fun w : (Fin d → ℝ) × EY => h w.1 w.2 * F w) (hh.mul hF))
                · exact hF.lintegral_prod_right'
              rw [LHS]
              symm
              calc _ = ∫⁻ y, ∫⁻ z, M.qR y z * ∫⁻ y', F (z, y') ∂(M.Phi ρ z : Measure EY) ∂M.lam
                        ∂(ρ : Measure EY) := by
                      refine lintegral_congr fun y => ?_
                      rw [M.QR_eq, lintegral_withDensity_eq_lintegral_mul _ (mqR y) hHm]
                      rfl
                _ = ∫⁻ z, ∫⁻ y, M.qR y z * ∫⁻ y', F (z, y') ∂(M.Phi ρ z : Measure EY)
                        ∂(ρ : Measure EY) ∂M.lam := by
                      apply lintegral_lintegral_swap
                      exact (hqR.mul (hHm.comp measurable_snd)).aemeasurable
                _ = ∫⁻ z, c z * ∫⁻ y', F (z, y') ∂(M.Phi ρ z : Measure EY) ∂M.lam := by
                      refine lintegral_congr fun z => ?_
                      rw [lintegral_mul_const _ (mqR' z), hc1]
                _ = _ := by
                      refine lintegral_congr_ae (hcfin.mono fun z hz => ?_)
                      beta_reduce
                      by_cases h0 : c z = 0
                      · have hz0 : ∀ᵐ y' ∂M.nu, h z y' = 0 := by
                          rw [hc_def, lintegral_eq_zero_iff (mh z)] at h0
                          exact h0
                        rw [h0, zero_mul]
                        symm
                        rw [lintegral_congr_ae (hz0.mono fun y' hy => by rw [hy, zero_mul])]
                        simp
                      · have hgood : c z ≠ 0 ∧ c z ≠ ⊤ := ⟨h0, hz.ne⟩
                        rw [hH z, if_pos hgood, ← mul_assoc, ENNReal.mul_inv_cancel h0 hz.ne, one_mul]
            have hsnoc : ∀ m : ℕ, Measurable (fun x : (Fin m → Fin d → ℝ) × (Fin d → ℝ) =>
                (Fin.snoc x.1 x.2 : Fin (m+1) → Fin d → ℝ)) := by
              intro m
              refine measurable_pi_iff.mpr (fun i => ?_)
              refine Fin.lastCases ?_ (fun j => ?_) i
              · simp only [Fin.snoc_last]; exact measurable_snd
              · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
            have hg : ∀ m : ℕ, Measurable (fun x : ((Fin m → Fin d → ℝ) × EY) × ((Fin d → ℝ) × EY) =>
                ((Fin.snoc x.1.1 x.2.1 : Fin (m+1) → Fin d → ℝ), x.2.2)) := fun m =>
              ((hsnoc m).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
            have hgp : ∀ (m : ℕ) (p : (Fin m → Fin d → ℝ) × EY), Measurable (fun q : (Fin d → ℝ) × EY =>
                ((Fin.snoc p.1 q.1 : Fin (m+1) → Fin d → ℝ), q.2)) := fun m p =>
              (hg m).comp measurable_prodMk_left
            have hμ : ∀ m : ℕ, Measurable (fun p : (Fin m → Fin d → ℝ) × EY =>
                ((M.QR p.2).prod (M.QY p.2)).map (fun q => ((Fin.snoc p.1 q.1 : Fin (m+1) → Fin d → ℝ), q.2))) := by
              intro m
              refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
              have := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
                (κ := (ProbabilityTheory.Kernel.prod M.QR M.QY).comap Prod.snd measurable_snd) ((hg m) hs)
              convert this using 1
              funext p
              rw [Measure.map_apply (hgp m p) hs,
                ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.Kernel.prod_apply]
              rfl
            have hcons : ∀ m : ℕ, Measurable (fun x : (Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
                (Fin.cons x.1 x.2 : Fin (m+1) → Fin d → ℝ)) := by
              intro m
              refine measurable_pi_iff.mpr (fun i => ?_)
              refine Fin.cases ?_ (fun j => ?_) i
              · simp only [Fin.cons_zero]; exact measurable_fst
              · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd
            have L3 : ∀ (n : ℕ) (ρ : ProbabilityMeasure EY) (G : (Fin (n+1) → Fin d → ℝ) × EY → ENNReal),
                Measurable G →
                ∫⁻ x, G x ∂M.jointLaw ρ (n+1) =
                  ∫⁻ p, ∫⁻ z, ∫⁻ y', G (Fin.snoc p.1 z, y') ∂M.QY p.2 ∂M.QR p.2 ∂M.jointLaw ρ n := by
              intro n ρ G hG
              rw [Market.jointLaw, Measure.lintegral_bind (hμ n).aemeasurable hG.aemeasurable]
              refine lintegral_congr fun p => ?_
              rw [lintegral_map hG (hgp n p),
                lintegral_prod (fun q => G (Fin.snoc p.1 q.1, q.2)) (hG.comp (hgp n p)).aemeasurable]
            have L3m : ∀ (n : ℕ) (G : (Fin (n+1) → Fin d → ℝ) × EY → ENNReal), Measurable G →
                Measurable (fun p : (Fin n → Fin d → ℝ) × EY =>
                  ∫⁻ z, ∫⁻ y', G (Fin.snoc p.1 z, y') ∂M.QY p.2 ∂M.QR p.2) := by
              intro n G hG
              have := (Measure.measurable_lintegral hG).comp (hμ n)
              convert this using 1
              funext p
              simp only [Function.comp]
              rw [lintegral_map hG (hgp n p),
                lintegral_prod (fun q => G (Fin.snoc p.1 q.1, q.2)) (hG.comp (hgp n p)).aemeasurable]
            have hconsq : ∀ (n : ℕ) (z : Fin d → ℝ) (G : (Fin (n+1) → Fin d → ℝ) × EY → ENNReal),
                Measurable G → Measurable (fun q : (Fin n → Fin d → ℝ) × EY => G (Fin.cons z q.1, q.2)) :=
              fun n z G hG => hG.comp (((hcons n).comp (measurable_const.prodMk measurable_fst)).prodMk
                measurable_snd)
            have P : ∀ (n : ℕ) (ρ : ProbabilityMeasure EY)
                (G : (Fin (n+1) → Fin d → ℝ) × EY → ENNReal), Measurable G →
                ∫⁻ x, G x ∂M.jointLaw ρ (n+1) =
                  ∫⁻ y, ∫⁻ z, ∫⁻ q, G (Fin.cons z q.1, q.2) ∂M.jointLaw (M.Phi ρ z) n ∂M.QR y
                    ∂(ρ : Measure EY) := by
              intro n
              induction n with
              | zero =>
                intro ρ G hG
                rw [L3 0 ρ G hG]
                have hm0 : Measurable (fun y : EY => (((fun k : Fin 0 => k.elim0) : Fin 0 → Fin d → ℝ), y)) :=
                  measurable_const.prodMk measurable_id
                rw [Market.jointLaw, lintegral_map (L3m 0 G hG) hm0]
                have hF : Measurable (fun w : (Fin d → ℝ) × EY =>
                    G (Fin.snoc ((fun k : Fin 0 => k.elim0) : Fin 0 → Fin d → ℝ) w.1, w.2)) :=
                  hG.comp (((hsnoc 0).comp (measurable_const.prodMk measurable_fst :
                    Measurable (fun w : (Fin d → ℝ) × EY =>
                      (((fun k : Fin 0 => k.elim0) : Fin 0 → Fin d → ℝ), w.1)))).prodMk measurable_snd)
                refine (B ρ _ hF).trans ?_
                refine lintegral_congr fun y => lintegral_congr fun z => ?_
                rw [Market.jointLaw, lintegral_map (hconsq 0 z G hG) hm0]
                refine lintegral_congr fun y' => ?_
                congr 2
                funext i
                fin_cases i
                rfl
              | succ n ih =>
                intro ρ G hG
                rw [L3 (n+1) ρ G hG, ih ρ _ (L3m (n+1) G hG)]
                refine lintegral_congr fun y => lintegral_congr fun z => ?_
                rw [L3 n (M.Phi ρ z) (fun q => G (Fin.cons z q.1, q.2)) (hconsq (n+1) z G hG)]
                refine lintegral_congr fun p => ?_
                simp only [Fin.cons_snoc_eq_snoc_cons]
            intro n ρ G hG
            unfold Market.returnLaw
            rw [lintegral_map hG measurable_fst, P n ρ (fun x => G x.1) (hG.comp measurable_fst)]
            refine lintegral_congr fun y => lintegral_congr fun z => ?_
            have hGc : Measurable (fun r : Fin n → Fin d → ℝ => G (Fin.cons z r)) :=
              hG.comp ((hcons n).comp (measurable_const.prodMk measurable_id))
            rw [lintegral_map hGc measurable_fst]
          have B_Phi : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) => M.Phi p.1 p.2) := by
            have hcoe : Measurable (fun ρ : ProbabilityMeasure EY => (ρ : Measure EY)) :=
              measurable_subtype_coe
            let κ : ProbabilityTheory.Kernel ((ProbabilityMeasure EY × (Fin d → ℝ)) × EY) EY :=
              ⟨fun q => (q.1.1 : Measure EY), hcoe.comp (measurable_fst.comp measurable_fst)⟩
            have : ProbabilityTheory.IsMarkovKernel κ :=
              ⟨fun q => by
                show IsProbabilityMeasure (q.1.1 : Measure EY)
                infer_instance⟩
            have hqR := M.measurable_qR
            have hqY := M.measurable_qY
            have hf : Measurable (fun q : (ProbabilityMeasure EY × (Fin d → ℝ)) × EY =>
                ∫⁻ y, M.qR y q.1.2 * M.qY y q.2 ∂(q.1.1 : Measure EY)) := by
              have : Measurable (fun r : ((ProbabilityMeasure EY × (Fin d → ℝ)) × EY) × EY =>
                  M.qR r.2 r.1.1.2 * M.qY r.2 r.1.2) := by
                apply Measurable.mul
                · exact hqR.comp (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))
                · exact hqY.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
              exact this.lintegral_kernel_prod_right' (κ := κ)
            have := M.sigmaFinite_nu
            have hc : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
                ∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) :=
              hf.lintegral_prod_right'
            have key : ∀ (s : Set EY), MeasurableSet s → ∀ p : ProbabilityMeasure EY × (Fin d → ℝ),
                ((M.Phi p.1 p.2 : ProbabilityMeasure EY) : Measure EY) s =
                if (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ 0 ∧
                  (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ ⊤ then
                  (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu)⁻¹ *
                    ∫⁻ y' in s, ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu
                else (p.1 : Measure EY) s := by
              intro s hs p
              by_cases h : (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ 0 ∧
                  (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ ⊤
              · rw [if_pos h]
                have e : M.Phi p.1 p.2 = ⟨(∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu)⁻¹ •
                    M.nu.withDensity (fun y' => ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY)), ⟨by
                      rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
                        smul_eq_mul]
                      exact ENNReal.inv_mul_cancel h.1 h.2⟩⟩ := by
                  unfold Market.Phi; exact dif_pos h
                rw [e]
                show (_ • M.nu.withDensity _) s = _
                rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
              · rw [if_neg h]
                have e : M.Phi p.1 p.2 = p.1 := by
                  unfold Market.Phi; exact dif_neg h
                rw [e]
            have hmeas : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
                ((M.Phi p.1 p.2 : ProbabilityMeasure EY) : Measure EY)) := by
              apply Measure.measurable_of_measurable_coe
              intro s hs
              have hcs : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
                  ∫⁻ y' in s, ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) :=
                hf.lintegral_prod_right'
              simp_rw [key s hs]
              refine Measurable.ite ?_ (hc.inv.mul hcs)
                ((Measure.measurable_coe hs).comp (hcoe.comp measurable_fst))
              exact ((hc (measurableSet_singleton 0)).compl).inter ((hc (measurableSet_singleton ⊤)).compl)
            exact hmeas.subtype_mk
          have B_filter : ∀ (ρ : ProbabilityMeasure EY) (n : ℕ), Measurable (M.filter ρ n) := by
            have hPhi : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) => M.Phi p.1 p.2) := by
              have hcoe : Measurable (fun ρ : ProbabilityMeasure EY => (ρ : Measure EY)) :=
                measurable_subtype_coe
              let κ : ProbabilityTheory.Kernel ((ProbabilityMeasure EY × (Fin d → ℝ)) × EY) EY :=
                ⟨fun q => (q.1.1 : Measure EY), hcoe.comp (measurable_fst.comp measurable_fst)⟩
              have : ProbabilityTheory.IsMarkovKernel κ :=
                ⟨fun q => by
                  show IsProbabilityMeasure (q.1.1 : Measure EY)
                  infer_instance⟩
              have hqR := M.measurable_qR
              have hqY := M.measurable_qY
              have hf : Measurable (fun q : (ProbabilityMeasure EY × (Fin d → ℝ)) × EY =>
                  ∫⁻ y, M.qR y q.1.2 * M.qY y q.2 ∂(q.1.1 : Measure EY)) := by
                have : Measurable (fun r : ((ProbabilityMeasure EY × (Fin d → ℝ)) × EY) × EY =>
                    M.qR r.2 r.1.1.2 * M.qY r.2 r.1.2) := by
                  apply Measurable.mul
                  · exact hqR.comp (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))
                  · exact hqY.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
                exact this.lintegral_kernel_prod_right' (κ := κ)
              have := M.sigmaFinite_nu
              have hc : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
                  ∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) :=
                hf.lintegral_prod_right'
              have key : ∀ (s : Set EY), MeasurableSet s → ∀ p : ProbabilityMeasure EY × (Fin d → ℝ),
                  ((M.Phi p.1 p.2 : ProbabilityMeasure EY) : Measure EY) s =
                  if (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ 0 ∧
                    (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ ⊤ then
                    (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu)⁻¹ *
                      ∫⁻ y' in s, ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu
                  else (p.1 : Measure EY) s := by
                intro s hs p
                by_cases h : (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ 0 ∧
                    (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ ⊤
                · rw [if_pos h]
                  have e : M.Phi p.1 p.2 = ⟨(∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu)⁻¹ •
                      M.nu.withDensity (fun y' => ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY)), ⟨by
                        rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
                          smul_eq_mul]
                        exact ENNReal.inv_mul_cancel h.1 h.2⟩⟩ := by
                    unfold Market.Phi; exact dif_pos h
                  rw [e]
                  show (_ • M.nu.withDensity _) s = _
                  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
                · rw [if_neg h]
                  have e : M.Phi p.1 p.2 = p.1 := by
                    unfold Market.Phi; exact dif_neg h
                  rw [e]
              have hmeas : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
                  ((M.Phi p.1 p.2 : ProbabilityMeasure EY) : Measure EY)) := by
                apply Measure.measurable_of_measurable_coe
                intro s hs
                have hcs : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
                    ∫⁻ y' in s, ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) :=
                  hf.lintegral_prod_right'
                simp_rw [key s hs]
                refine Measurable.ite ?_ (hc.inv.mul hcs)
                  ((Measure.measurable_coe hs).comp (hcoe.comp measurable_fst))
                exact ((hc (measurableSet_singleton 0)).compl).inter ((hc (measurableSet_singleton ⊤)).compl)
              exact hmeas.subtype_mk
            intro ρ n
            induction n with
            | zero => exact measurable_const
            | succ n ih =>
              have hinit : Measurable (fun r : Fin (n + 1) → Fin d → ℝ => Fin.init r) :=
                measurable_pi_lambda _ (fun i => measurable_pi_apply _)
              exact hPhi.comp ((ih.comp hinit).prodMk (measurable_pi_apply (Fin.last n)))
          have B_dSeq : ∀ k : ℕ, Measurable (dSeq M k) ∧
              Measurable (fun ρ => (Cmat M (dSeq M k) ρ)⁻¹ *ᵥ ell M (dSeq M k) ρ) := by
            have hPhi : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) => M.Phi p.1 p.2) := by
              have hcoe : Measurable (fun ρ : ProbabilityMeasure EY => (ρ : Measure EY)) :=
                measurable_subtype_coe
              let κ : ProbabilityTheory.Kernel ((ProbabilityMeasure EY × (Fin d → ℝ)) × EY) EY :=
                ⟨fun q => (q.1.1 : Measure EY), hcoe.comp (measurable_fst.comp measurable_fst)⟩
              have : ProbabilityTheory.IsMarkovKernel κ :=
                ⟨fun q => by
                  show IsProbabilityMeasure (q.1.1 : Measure EY)
                  infer_instance⟩
              have hqR := M.measurable_qR
              have hqY := M.measurable_qY
              have hf : Measurable (fun q : (ProbabilityMeasure EY × (Fin d → ℝ)) × EY =>
                  ∫⁻ y, M.qR y q.1.2 * M.qY y q.2 ∂(q.1.1 : Measure EY)) := by
                have : Measurable (fun r : ((ProbabilityMeasure EY × (Fin d → ℝ)) × EY) × EY =>
                    M.qR r.2 r.1.1.2 * M.qY r.2 r.1.2) := by
                  apply Measurable.mul
                  · exact hqR.comp (measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))
                  · exact hqY.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
                exact this.lintegral_kernel_prod_right' (κ := κ)
              have := M.sigmaFinite_nu
              have hc : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
                  ∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) :=
                hf.lintegral_prod_right'
              have key : ∀ (s : Set EY), MeasurableSet s → ∀ p : ProbabilityMeasure EY × (Fin d → ℝ),
                  ((M.Phi p.1 p.2 : ProbabilityMeasure EY) : Measure EY) s =
                  if (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ 0 ∧
                    (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ ⊤ then
                    (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu)⁻¹ *
                      ∫⁻ y' in s, ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu
                  else (p.1 : Measure EY) s := by
                intro s hs p
                by_cases h : (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ 0 ∧
                    (∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) ≠ ⊤
                · rw [if_pos h]
                  have e : M.Phi p.1 p.2 = ⟨(∫⁻ y', ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu)⁻¹ •
                      M.nu.withDensity (fun y' => ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY)), ⟨by
                        rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
                          smul_eq_mul]
                        exact ENNReal.inv_mul_cancel h.1 h.2⟩⟩ := by
                    unfold Market.Phi; exact dif_pos h
                  rw [e]
                  show (_ • M.nu.withDensity _) s = _
                  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs]
                · rw [if_neg h]
                  have e : M.Phi p.1 p.2 = p.1 := by
                    unfold Market.Phi; exact dif_neg h
                  rw [e]
              have hmeas : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
                  ((M.Phi p.1 p.2 : ProbabilityMeasure EY) : Measure EY)) := by
                apply Measure.measurable_of_measurable_coe
                intro s hs
                have hcs : Measurable (fun p : ProbabilityMeasure EY × (Fin d → ℝ) =>
                    ∫⁻ y' in s, ∫⁻ y, M.qR y p.2 * M.qY y y' ∂(p.1 : Measure EY) ∂M.nu) :=
                  hf.lintegral_prod_right'
                simp_rw [key s hs]
                refine Measurable.ite ?_ (hc.inv.mul hcs)
                  ((Measure.measurable_coe hs).comp (hcoe.comp measurable_fst))
                exact ((hc (measurableSet_singleton 0)).compl).inter ((hc (measurableSet_singleton ⊤)).compl)
              exact hmeas.subtype_mk
            have hcoe' : Measurable (fun ρ : ProbabilityMeasure EY => (ρ : Measure EY)) :=
              measurable_subtype_coe
            let κ0 : ProbabilityTheory.Kernel (ProbabilityMeasure EY) EY := ⟨fun ρ => (ρ : Measure EY), hcoe'⟩
            have : ProbabilityTheory.IsMarkovKernel κ0 :=
              ⟨fun ρ => by
                show IsProbabilityMeasure (ρ : Measure EY)
                infer_instance⟩
            let η : ProbabilityTheory.Kernel (ProbabilityMeasure EY × EY) (Fin d → ℝ) :=
              M.QR.comap Prod.snd measurable_snd
            have hint : ∀ g : ProbabilityMeasure EY × (Fin d → ℝ) → ℝ, Measurable g →
                Measurable (fun ρ : ProbabilityMeasure EY => ∫ y, ∫ z, g (ρ, z) ∂M.QR y ∂(ρ : Measure EY)) := by
              intro g hg
              have h1 : StronglyMeasurable (fun q : ProbabilityMeasure EY × EY => ∫ z, g (q.1, z) ∂η q) := by
                have : StronglyMeasurable (fun r : (ProbabilityMeasure EY × EY) × (Fin d → ℝ) => g (r.1.1, r.2)) :=
                  (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
                exact this.integral_kernel_prod_right' (κ := η)
              have h2 := h1.integral_kernel_prod_right' (κ := κ0)
              exact h2.measurable
            have hdU : ∀ v : ProbabilityMeasure EY → ℝ, Measurable v → Measurable (dUnder M v) := fun v hv =>
              hint (fun p => v (M.Phi p.1 p.2)) (hv.comp hPhi)
            have hell : ∀ v : ProbabilityMeasure EY → ℝ, Measurable v → Measurable (ell M v) := by
              intro v hv
              refine measurable_pi_lambda _ (fun j => ?_)
              exact hint (fun p => v (M.Phi p.1 p.2) * p.2 j) ((hv.comp hPhi).mul
                ((measurable_pi_apply j).comp measurable_snd))
            have hC : ∀ v : ProbabilityMeasure EY → ℝ, Measurable v → ∀ i j,
                Measurable (fun ρ => Cmat M v ρ i j) := by
              intro v hv i j
              exact hint (fun p => v (M.Phi p.1 p.2) * (p.2 i * p.2 j)) ((hv.comp hPhi).mul
                (((measurable_pi_apply i).comp measurable_snd).mul ((measurable_pi_apply j).comp measurable_snd)))
            have hdet : Measurable (fun A : Fin d → Fin d → ℝ => (Matrix.of A).det) :=
              (Continuous.matrix_det (continuous_id : Continuous (fun A : Fin d → Fin d → ℝ => Matrix.of A))).measurable
            have hadj : ∀ i j, Measurable (fun A : Fin d → Fin d → ℝ => (Matrix.of A).adjugate i j) := fun i j =>
              ((Continuous.matrix_adjugate (continuous_id : Continuous (fun A : Fin d → Fin d → ℝ => Matrix.of A))).matrix_elem i j).measurable
            have hinv : ∀ F : ProbabilityMeasure EY → Matrix (Fin d) (Fin d) ℝ,
                (∀ i j, Measurable (fun ρ => F ρ i j)) → ∀ i j, Measurable (fun ρ => (F ρ)⁻¹ i j) := by
              intro F hF i j
              have hFm : Measurable (fun ρ => (fun i j => F ρ i j : Fin d → Fin d → ℝ)) :=
                measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => hF i j))
              have e : ∀ ρ, (F ρ)⁻¹ i j = ((Matrix.of (fun i j => F ρ i j)).det)⁻¹ *
                  (Matrix.of (fun i j => F ρ i j)).adjugate i j := by
                intro ρ
                rw [Matrix.inv_def, Ring.inverse_eq_inv']
                rfl
              simp_rw [e]
              exact (hdet.comp hFm).inv.mul ((hadj i j).comp hFm)
            have hgen : ∀ v : ProbabilityMeasure EY → ℝ, Measurable v →
                Measurable (fun ρ => (Cmat M v ρ)⁻¹ *ᵥ ell M v ρ) := by
              intro v hv
              refine measurable_pi_lambda _ (fun i => ?_)
              simp only [Matrix.mulVec, dotProduct]
              refine Finset.measurable_sum _ (fun j _ => ?_)
              exact (hinv (Cmat M v) (hC v hv) i j).mul ((measurable_pi_apply j).comp (hell v hv))
            intro k
            induction k with
            | zero =>
              have h0 : Measurable (dSeq M 0) := measurable_const
              exact ⟨h0, hgen _ h0⟩
            | succ k ih =>
              have h1 : Measurable (dSeq M (k + 1)) := by
                show Measurable (fun ρ => dUnder M (dSeq M k) ρ -
                  ell M (dSeq M k) ρ ⬝ᵥ ((Cmat M (dSeq M k) ρ)⁻¹ *ᵥ ell M (dSeq M k) ρ))
                refine (hdU _ ih.1).sub ?_
                simp only [dotProduct]
                refine Finset.measurable_sum _ (fun j _ => ?_)
                exact ((measurable_pi_apply j).comp (hell _ ih.1)).mul ((measurable_pi_apply j).comp ih.2)
              exact ⟨h1, hgen _ h1⟩
          have hPhi : ∀ ρ, Measurable (M.Phi ρ) := fun ρ =>
            B_Phi.comp (measurable_const.prodMk measurable_id)
          have C_quad : ∀ (v : ProbabilityMeasure EY → ℝ), Measurable v → (∀ ρ, 0 < v ρ ∧ v ρ ≤ 1) →
            ∀ (ρ : ProbabilityMeasure EY) (W : ℝ) (a : Fin d → ℝ),
              ∫⁻ y, ∫⁻ z, ENNReal.ofReal ((W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z)) ∂M.QR y ∂(ρ : Measure EY) =
                ENNReal.ofReal (W ^ 2 * dUnder M v ρ + 2 * W * (a ⬝ᵥ ell M v ρ) +
                  a ⬝ᵥ (Cmat M v ρ *ᵥ a)) := by
            intro v hv hvb ρ
            obtain ⟨K, hK, hKb⟩ := hFM.moment2
            have hgm : Measurable fun z => v (M.Phi ρ z) := hv.comp (hPhi ρ)
            have hN2 : ∀ y, Integrable (fun z : Fin d → ℝ => ‖z‖ ^ 2) (M.QR y) := by
              intro y
              refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
              show ∫⁻ z, ‖‖z‖ ^ 2‖ₑ ∂M.QR y < ⊤
              simp_rw [enorm_pow, enorm_norm]
              exact lt_of_le_of_lt (hKb y) hK.lt_top
            have hN2b : ∀ y, ∫ z, ‖z‖ ^ 2 ∂M.QR y ≤ K.toReal := by
              intro y
              rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg ‖z‖)
                (hN2 y).aestronglyMeasurable]
              apply ENNReal.toReal_mono hK
              refine le_trans (le_of_eq ?_) (hKb y)
              congr 1; funext z
              rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
            have hint : ∀ F : (Fin d → ℝ) → ℝ, Measurable F → ∀ c : ℝ, (∀ z, |F z| ≤ c * (1 + ‖z‖ ^ 2)) →
                (∀ y, Integrable F (M.QR y)) ∧
                  Integrable (fun y => ∫ z, F z ∂M.QR y) (ρ : Measure EY) := by
              intro F hF c hc
              have hc0 : 0 ≤ c := by
                have := le_trans (abs_nonneg _) (hc 0); simp at this; linarith
              have hB : ∀ y, Integrable (fun z : Fin d → ℝ => c * (1 + ‖z‖ ^ 2)) (M.QR y) :=
                fun y => ((integrable_const 1).add (hN2 y)).const_mul c
              have hI : ∀ y, Integrable F (M.QR y) := fun y =>
                (hB y).mono' hF.aestronglyMeasurable
                  (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hc z)
              refine ⟨hI, ?_⟩
              refine Integrable.of_bound
                (hF.stronglyMeasurable.integral_kernel (κ := M.QR)).aestronglyMeasurable
                (c * (1 + K.toReal)) (ae_of_all _ fun y => ?_)
              refine le_trans (norm_integral_le_of_norm_le (hB y)
                (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hc z)) ?_
              rw [integral_const_mul, integral_add (integrable_const 1) (hN2 y)]
              simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
              gcongr
              exact hN2b y
            have hzj : ∀ (z : Fin d → ℝ) j, |z j| ≤ ‖z‖ := fun z j => by
              have := norm_le_pi_norm z j; rwa [Real.norm_eq_abs] at this
            have hn1 : ∀ z : Fin d → ℝ, ‖z‖ ≤ 1 + ‖z‖ ^ 2 := fun z => by nlinarith [sq_nonneg (‖z‖ - 1)]
            have PG := hint (fun z => v (M.Phi ρ z)) hgm 1 (fun z => by
              rw [abs_of_pos (hvb _).1]; nlinarith [(hvb (M.Phi ρ z)).2, sq_nonneg ‖z‖])
            have PGj : ∀ j, _ := fun j => hint (fun z => v (M.Phi ρ z) * z j)
              (hgm.mul (measurable_pi_apply j)) 1 (fun z => by
                rw [abs_mul, abs_of_pos (hvb _).1, one_mul]
                have := hzj z j; have := hn1 z
                nlinarith [(hvb (M.Phi ρ z)).2, abs_nonneg (z j)])
            have PGjk : ∀ j k, _ := fun j k => hint (fun z => v (M.Phi ρ z) * (z j * z k))
              (hgm.mul ((measurable_pi_apply j).mul (measurable_pi_apply k))) 1 (fun z => by
                rw [abs_mul, abs_mul, abs_of_pos (hvb _).1, one_mul]
                have h1 := hzj z j; have h2 := hzj z k
                have : |z j| * |z k| ≤ ‖z‖ ^ 2 := by
                  rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
                nlinarith [(hvb (M.Phi ρ z)).2, abs_nonneg (z j), abs_nonneg (z k),
                  mul_nonneg (abs_nonneg (z j)) (abs_nonneg (z k))])
            have hdm : ∀ a : Fin d → ℝ, Measurable fun z : Fin d → ℝ => a ⬝ᵥ z := fun a =>
              (continuous_const.dotProduct continuous_id).measurable
            have hF0 : ∀ (W : ℝ) (a z : Fin d → ℝ), 0 ≤ (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) :=
              fun W a z => mul_nonneg (sq_nonneg _) (hvb _).1.le
            have PF : ∀ (W : ℝ) (a : Fin d → ℝ), _ := fun W a =>
              hint (fun z => (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z))
                (((measurable_const.add (hdm a)).pow_const 2).mul hgm)
                (2 * W ^ 2 + 2 * (∑ j, |a j|) ^ 2) (fun z => by
                  rw [abs_of_nonneg (hF0 W a z)]
                  have hd : |a ⬝ᵥ z| ≤ (∑ j, |a j|) * ‖z‖ := by
                    simp only [dotProduct]
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (hzj z j) (abs_nonneg _)
                  have hd2 : (a ⬝ᵥ z) ^ 2 ≤ ((∑ j, |a j|) * ‖z‖) ^ 2 := by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
                  have hS : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
                  calc (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) ≤ (W + a ⬝ᵥ z) ^ 2 * 1 :=
                        mul_le_mul_of_nonneg_left (hvb _).2 (sq_nonneg _)
                    _ ≤ 2 * W ^ 2 + 2 * (a ⬝ᵥ z) ^ 2 := by nlinarith [sq_nonneg (W - a ⬝ᵥ z)]
                    _ ≤ 2 * W ^ 2 + 2 * ((∑ j, |a j|) * ‖z‖) ^ 2 := by linarith
                    _ ≤ (2 * W ^ 2 + 2 * (∑ j, |a j|) ^ 2) * (1 + ‖z‖ ^ 2) := by
                        rw [mul_pow]
                        nlinarith [sq_nonneg W, sq_nonneg (∑ j, |a j|), sq_nonneg ‖z‖,
                          mul_nonneg (sq_nonneg W) (sq_nonneg ‖z‖)])
            have hlinZ : ∀ (W : ℝ) (a : Fin d → ℝ) (μ : Measure (Fin d → ℝ)) (A : (Fin d → ℝ) → ℝ)
                (B : Fin d → (Fin d → ℝ) → ℝ) (C : Fin d → Fin d → (Fin d → ℝ) → ℝ),
                Integrable A μ → (∀ j, Integrable (B j) μ) → (∀ j k, Integrable (C j k) μ) →
                ∫ x, (W ^ 2 * A x + 2 * W * ∑ j, a j * B j x + ∑ j, a j * ∑ k, C j k x * a k) ∂μ =
                  W ^ 2 * ∫ x, A x ∂μ + 2 * W * ∑ j, a j * ∫ x, B j x ∂μ +
                    ∑ j, a j * ∑ k, (∫ x, C j k x ∂μ) * a k := by
              intro W a μ A B C hA hB hC
              have hB' : Integrable (fun x => ∑ j, a j * B j x) μ :=
                integrable_finsetSum _ fun j _ => (hB j).const_mul _
              have hC' : ∀ j, Integrable (fun x => ∑ k, C j k x * a k) μ := fun j =>
                integrable_finsetSum _ fun k _ => (hC j k).mul_const _
              have hC'' : Integrable (fun x => ∑ j, a j * ∑ k, C j k x * a k) μ :=
                integrable_finsetSum _ fun j _ => (hC' j).const_mul _
              have hAB : Integrable (fun x => W ^ 2 * A x + 2 * W * ∑ j, a j * B j x) μ :=
                (hA.const_mul _).add (hB'.const_mul _)
              rw [integral_add hAB hC'',
                integral_add (hA.const_mul _) (hB'.const_mul _), integral_const_mul, integral_const_mul,
                integral_finsetSum _ (fun j _ => (hC' j).const_mul _),
                integral_finsetSum _ (fun j _ => (hB j).const_mul _)]
              have e1 : ∀ j, ∫ x, a j * B j x ∂μ = a j * ∫ x, B j x ∂μ := fun j => integral_const_mul _ _
              have e2 : ∀ j, ∫ x, a j * ∑ k, C j k x * a k ∂μ = a j * ∑ k, (∫ x, C j k x ∂μ) * a k :=
                fun j => by
                  rw [integral_const_mul, integral_finsetSum _ (fun k _ => (hC j k).mul_const _)]
                  simp_rw [integral_mul_const]
              simp only [e1, e2]
            have hlinY : ∀ (W : ℝ) (a : Fin d → ℝ) (μ : Measure EY) (A : EY → ℝ)
                (B : Fin d → EY → ℝ) (C : Fin d → Fin d → EY → ℝ),
                Integrable A μ → (∀ j, Integrable (B j) μ) → (∀ j k, Integrable (C j k) μ) →
                ∫ x, (W ^ 2 * A x + 2 * W * ∑ j, a j * B j x + ∑ j, a j * ∑ k, C j k x * a k) ∂μ =
                  W ^ 2 * ∫ x, A x ∂μ + 2 * W * ∑ j, a j * ∫ x, B j x ∂μ +
                    ∑ j, a j * ∑ k, (∫ x, C j k x ∂μ) * a k := by
              intro W a μ A B C hA hB hC
              have hB' : Integrable (fun x => ∑ j, a j * B j x) μ :=
                integrable_finsetSum _ fun j _ => (hB j).const_mul _
              have hC' : ∀ j, Integrable (fun x => ∑ k, C j k x * a k) μ := fun j =>
                integrable_finsetSum _ fun k _ => (hC j k).mul_const _
              have hC'' : Integrable (fun x => ∑ j, a j * ∑ k, C j k x * a k) μ :=
                integrable_finsetSum _ fun j _ => (hC' j).const_mul _
              have hAB : Integrable (fun x => W ^ 2 * A x + 2 * W * ∑ j, a j * B j x) μ :=
                (hA.const_mul _).add (hB'.const_mul _)
              rw [integral_add hAB hC'',
                integral_add (hA.const_mul _) (hB'.const_mul _), integral_const_mul, integral_const_mul,
                integral_finsetSum _ (fun j _ => (hC' j).const_mul _),
                integral_finsetSum _ (fun j _ => (hB j).const_mul _)]
              have e1 : ∀ j, ∫ x, a j * B j x ∂μ = a j * ∫ x, B j x ∂μ := fun j => integral_const_mul _ _
              have e2 : ∀ j, ∫ x, a j * ∑ k, C j k x * a k ∂μ = a j * ∑ k, (∫ x, C j k x ∂μ) * a k :=
                fun j => by
                  rw [integral_const_mul, integral_finsetSum _ (fun k _ => (hC j k).mul_const _)]
                  simp_rw [integral_mul_const]
              simp only [e1, e2]
            have hid : ∀ (W : ℝ) (a z : Fin d → ℝ), (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) =
                W ^ 2 * v (M.Phi ρ z) + 2 * W * ∑ j, a j * (v (M.Phi ρ z) * z j) +
                  ∑ j, a j * ∑ k, (v (M.Phi ρ z) * (z j * z k)) * a k := by
              intro W a z
              have e1 : ∑ j, a j * (v (M.Phi ρ z) * z j) = v (M.Phi ρ z) * (a ⬝ᵥ z) := by
                simp only [dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
              have e2 : ∑ j, a j * ∑ k, (v (M.Phi ρ z) * (z j * z k)) * a k =
                  v (M.Phi ρ z) * (a ⬝ᵥ z) * (a ⬝ᵥ z) := by
                simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
              rw [e1, e2]; ring
            have hQ : ∀ (W : ℝ) (a : Fin d → ℝ),
                ∫ y, ∫ z, (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) ∂M.QR y ∂(ρ : Measure EY) =
                  W ^ 2 * dUnder M v ρ + 2 * W * (a ⬝ᵥ ell M v ρ) + a ⬝ᵥ (Cmat M v ρ *ᵥ a) := by
              intro W a
              simp only [hid]
              have inner : ∀ y, ∫ z, (W ^ 2 * v (M.Phi ρ z) + 2 * W * ∑ j, a j * (v (M.Phi ρ z) * z j) +
                  ∑ j, a j * ∑ k, (v (M.Phi ρ z) * (z j * z k)) * a k) ∂M.QR y =
                  W ^ 2 * ∫ z, v (M.Phi ρ z) ∂M.QR y +
                    2 * W * ∑ j, a j * ∫ z, v (M.Phi ρ z) * z j ∂M.QR y +
                    ∑ j, a j * ∑ k, (∫ z, v (M.Phi ρ z) * (z j * z k) ∂M.QR y) * a k := fun y =>
                hlinZ W a (M.QR y) (fun z => v (M.Phi ρ z)) (fun j z => v (M.Phi ρ z) * z j)
                  (fun j k z => v (M.Phi ρ z) * (z j * z k)) (PG.1 y) (fun j => (PGj j).1 y)
                  (fun j k => (PGjk j k).1 y)
              simp only [inner]
              rw [hlinY W a (ρ : Measure EY) (fun y => ∫ z, v (M.Phi ρ z) ∂M.QR y)
                (fun j y => ∫ z, v (M.Phi ρ z) * z j ∂M.QR y)
                (fun j k y => ∫ z, v (M.Phi ρ z) * (z j * z k) ∂M.QR y) PG.2 (fun j => (PGj j).2)
                (fun j k => (PGjk j k).2)]
              simp only [dUnder, ell, Cmat, dotProduct, mulVec, of_apply]
            intro W a
            have hin : ∀ y, ∫⁻ z, ENNReal.ofReal ((W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z)) ∂M.QR y =
                ENNReal.ofReal (∫ z, (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) ∂M.QR y) := fun y =>
              (ofReal_integral_eq_lintegral_ofReal ((PF W a).1 y) (ae_of_all _ (hF0 W a))).symm
            rw [lintegral_congr hin, ← ofReal_integral_eq_lintegral_ofReal (PF W a).2
              (ae_of_all _ fun y => integral_nonneg (hF0 W a)), hQ W a]
          have C_pos : ∀ (v : ProbabilityMeasure EY → ℝ), Measurable v → (∀ ρ, 0 < v ρ ∧ v ρ ≤ 1) →
            ∀ (ρ : ProbabilityMeasure EY), (Cmat M v ρ).PosDef ∧
              0 < dUnder M v ρ - ell M v ρ ⬝ᵥ ((Cmat M v ρ)⁻¹ *ᵥ ell M v ρ) ∧
              dUnder M v ρ - ell M v ρ ⬝ᵥ ((Cmat M v ρ)⁻¹ *ᵥ ell M v ρ) ≤ 1 := by
            intro v hv hvb ρ
            obtain ⟨K, hK, hKb⟩ := hFM.moment2
            have hgm : Measurable fun z => v (M.Phi ρ z) := hv.comp (hPhi ρ)
            have hN2 : ∀ y, Integrable (fun z : Fin d → ℝ => ‖z‖ ^ 2) (M.QR y) := by
              intro y
              refine ⟨(continuous_norm.pow 2).aestronglyMeasurable, ?_⟩
              show ∫⁻ z, ‖‖z‖ ^ 2‖ₑ ∂M.QR y < ⊤
              simp_rw [enorm_pow, enorm_norm]
              exact lt_of_le_of_lt (hKb y) hK.lt_top
            have hN2b : ∀ y, ∫ z, ‖z‖ ^ 2 ∂M.QR y ≤ K.toReal := by
              intro y
              rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => sq_nonneg ‖z‖)
                (hN2 y).aestronglyMeasurable]
              apply ENNReal.toReal_mono hK
              refine le_trans (le_of_eq ?_) (hKb y)
              congr 1; funext z
              rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
            have hint : ∀ F : (Fin d → ℝ) → ℝ, Measurable F → ∀ c : ℝ, (∀ z, |F z| ≤ c * (1 + ‖z‖ ^ 2)) →
                (∀ y, Integrable F (M.QR y)) ∧
                  Integrable (fun y => ∫ z, F z ∂M.QR y) (ρ : Measure EY) := by
              intro F hF c hc
              have hc0 : 0 ≤ c := by
                have := le_trans (abs_nonneg _) (hc 0); simp at this; linarith
              have hB : ∀ y, Integrable (fun z : Fin d → ℝ => c * (1 + ‖z‖ ^ 2)) (M.QR y) :=
                fun y => ((integrable_const 1).add (hN2 y)).const_mul c
              have hI : ∀ y, Integrable F (M.QR y) := fun y =>
                (hB y).mono' hF.aestronglyMeasurable
                  (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hc z)
              refine ⟨hI, ?_⟩
              refine Integrable.of_bound
                (hF.stronglyMeasurable.integral_kernel (κ := M.QR)).aestronglyMeasurable
                (c * (1 + K.toReal)) (ae_of_all _ fun y => ?_)
              refine le_trans (norm_integral_le_of_norm_le (hB y)
                (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hc z)) ?_
              rw [integral_const_mul, integral_add (integrable_const 1) (hN2 y)]
              simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
              gcongr
              exact hN2b y
            have hzj : ∀ (z : Fin d → ℝ) j, |z j| ≤ ‖z‖ := fun z j => by
              have := norm_le_pi_norm z j; rwa [Real.norm_eq_abs] at this
            have hn1 : ∀ z : Fin d → ℝ, ‖z‖ ≤ 1 + ‖z‖ ^ 2 := fun z => by nlinarith [sq_nonneg (‖z‖ - 1)]
            have PG := hint (fun z => v (M.Phi ρ z)) hgm 1 (fun z => by
              rw [abs_of_pos (hvb _).1]; nlinarith [(hvb (M.Phi ρ z)).2, sq_nonneg ‖z‖])
            have PGj : ∀ j, _ := fun j => hint (fun z => v (M.Phi ρ z) * z j)
              (hgm.mul (measurable_pi_apply j)) 1 (fun z => by
                rw [abs_mul, abs_of_pos (hvb _).1, one_mul]
                have := hzj z j; have := hn1 z
                nlinarith [(hvb (M.Phi ρ z)).2, abs_nonneg (z j)])
            have PGjk : ∀ j k, _ := fun j k => hint (fun z => v (M.Phi ρ z) * (z j * z k))
              (hgm.mul ((measurable_pi_apply j).mul (measurable_pi_apply k))) 1 (fun z => by
                rw [abs_mul, abs_mul, abs_of_pos (hvb _).1, one_mul]
                have h1 := hzj z j; have h2 := hzj z k
                have : |z j| * |z k| ≤ ‖z‖ ^ 2 := by
                  rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
                nlinarith [(hvb (M.Phi ρ z)).2, abs_nonneg (z j), abs_nonneg (z k),
                  mul_nonneg (abs_nonneg (z j)) (abs_nonneg (z k))])
            have hdm : ∀ a : Fin d → ℝ, Measurable fun z : Fin d → ℝ => a ⬝ᵥ z := fun a =>
              (continuous_const.dotProduct continuous_id).measurable
            have hF0 : ∀ (W : ℝ) (a z : Fin d → ℝ), 0 ≤ (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) :=
              fun W a z => mul_nonneg (sq_nonneg _) (hvb _).1.le
            have PF : ∀ (W : ℝ) (a : Fin d → ℝ), _ := fun W a =>
              hint (fun z => (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z))
                (((measurable_const.add (hdm a)).pow_const 2).mul hgm)
                (2 * W ^ 2 + 2 * (∑ j, |a j|) ^ 2) (fun z => by
                  rw [abs_of_nonneg (hF0 W a z)]
                  have hd : |a ⬝ᵥ z| ≤ (∑ j, |a j|) * ‖z‖ := by
                    simp only [dotProduct]
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (hzj z j) (abs_nonneg _)
                  have hd2 : (a ⬝ᵥ z) ^ 2 ≤ ((∑ j, |a j|) * ‖z‖) ^ 2 := by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
                  have hS : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg fun j _ => abs_nonneg _
                  calc (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) ≤ (W + a ⬝ᵥ z) ^ 2 * 1 :=
                        mul_le_mul_of_nonneg_left (hvb _).2 (sq_nonneg _)
                    _ ≤ 2 * W ^ 2 + 2 * (a ⬝ᵥ z) ^ 2 := by nlinarith [sq_nonneg (W - a ⬝ᵥ z)]
                    _ ≤ 2 * W ^ 2 + 2 * ((∑ j, |a j|) * ‖z‖) ^ 2 := by linarith
                    _ ≤ (2 * W ^ 2 + 2 * (∑ j, |a j|) ^ 2) * (1 + ‖z‖ ^ 2) := by
                        rw [mul_pow]
                        nlinarith [sq_nonneg W, sq_nonneg (∑ j, |a j|), sq_nonneg ‖z‖,
                          mul_nonneg (sq_nonneg W) (sq_nonneg ‖z‖)])
            have hlinZ : ∀ (W : ℝ) (a : Fin d → ℝ) (μ : Measure (Fin d → ℝ)) (A : (Fin d → ℝ) → ℝ)
                (B : Fin d → (Fin d → ℝ) → ℝ) (C : Fin d → Fin d → (Fin d → ℝ) → ℝ),
                Integrable A μ → (∀ j, Integrable (B j) μ) → (∀ j k, Integrable (C j k) μ) →
                ∫ x, (W ^ 2 * A x + 2 * W * ∑ j, a j * B j x + ∑ j, a j * ∑ k, C j k x * a k) ∂μ =
                  W ^ 2 * ∫ x, A x ∂μ + 2 * W * ∑ j, a j * ∫ x, B j x ∂μ +
                    ∑ j, a j * ∑ k, (∫ x, C j k x ∂μ) * a k := by
              intro W a μ A B C hA hB hC
              have hB' : Integrable (fun x => ∑ j, a j * B j x) μ :=
                integrable_finsetSum _ fun j _ => (hB j).const_mul _
              have hC' : ∀ j, Integrable (fun x => ∑ k, C j k x * a k) μ := fun j =>
                integrable_finsetSum _ fun k _ => (hC j k).mul_const _
              have hC'' : Integrable (fun x => ∑ j, a j * ∑ k, C j k x * a k) μ :=
                integrable_finsetSum _ fun j _ => (hC' j).const_mul _
              have hAB : Integrable (fun x => W ^ 2 * A x + 2 * W * ∑ j, a j * B j x) μ :=
                (hA.const_mul _).add (hB'.const_mul _)
              rw [integral_add hAB hC'',
                integral_add (hA.const_mul _) (hB'.const_mul _), integral_const_mul, integral_const_mul,
                integral_finsetSum _ (fun j _ => (hC' j).const_mul _),
                integral_finsetSum _ (fun j _ => (hB j).const_mul _)]
              have e1 : ∀ j, ∫ x, a j * B j x ∂μ = a j * ∫ x, B j x ∂μ := fun j => integral_const_mul _ _
              have e2 : ∀ j, ∫ x, a j * ∑ k, C j k x * a k ∂μ = a j * ∑ k, (∫ x, C j k x ∂μ) * a k :=
                fun j => by
                  rw [integral_const_mul, integral_finsetSum _ (fun k _ => (hC j k).mul_const _)]
                  simp_rw [integral_mul_const]
              simp only [e1, e2]
            have hlinY : ∀ (W : ℝ) (a : Fin d → ℝ) (μ : Measure EY) (A : EY → ℝ)
                (B : Fin d → EY → ℝ) (C : Fin d → Fin d → EY → ℝ),
                Integrable A μ → (∀ j, Integrable (B j) μ) → (∀ j k, Integrable (C j k) μ) →
                ∫ x, (W ^ 2 * A x + 2 * W * ∑ j, a j * B j x + ∑ j, a j * ∑ k, C j k x * a k) ∂μ =
                  W ^ 2 * ∫ x, A x ∂μ + 2 * W * ∑ j, a j * ∫ x, B j x ∂μ +
                    ∑ j, a j * ∑ k, (∫ x, C j k x ∂μ) * a k := by
              intro W a μ A B C hA hB hC
              have hB' : Integrable (fun x => ∑ j, a j * B j x) μ :=
                integrable_finsetSum _ fun j _ => (hB j).const_mul _
              have hC' : ∀ j, Integrable (fun x => ∑ k, C j k x * a k) μ := fun j =>
                integrable_finsetSum _ fun k _ => (hC j k).mul_const _
              have hC'' : Integrable (fun x => ∑ j, a j * ∑ k, C j k x * a k) μ :=
                integrable_finsetSum _ fun j _ => (hC' j).const_mul _
              have hAB : Integrable (fun x => W ^ 2 * A x + 2 * W * ∑ j, a j * B j x) μ :=
                (hA.const_mul _).add (hB'.const_mul _)
              rw [integral_add hAB hC'',
                integral_add (hA.const_mul _) (hB'.const_mul _), integral_const_mul, integral_const_mul,
                integral_finsetSum _ (fun j _ => (hC' j).const_mul _),
                integral_finsetSum _ (fun j _ => (hB j).const_mul _)]
              have e1 : ∀ j, ∫ x, a j * B j x ∂μ = a j * ∫ x, B j x ∂μ := fun j => integral_const_mul _ _
              have e2 : ∀ j, ∫ x, a j * ∑ k, C j k x * a k ∂μ = a j * ∑ k, (∫ x, C j k x ∂μ) * a k :=
                fun j => by
                  rw [integral_const_mul, integral_finsetSum _ (fun k _ => (hC j k).mul_const _)]
                  simp_rw [integral_mul_const]
              simp only [e1, e2]
            have hid : ∀ (W : ℝ) (a z : Fin d → ℝ), (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) =
                W ^ 2 * v (M.Phi ρ z) + 2 * W * ∑ j, a j * (v (M.Phi ρ z) * z j) +
                  ∑ j, a j * ∑ k, (v (M.Phi ρ z) * (z j * z k)) * a k := by
              intro W a z
              have e1 : ∑ j, a j * (v (M.Phi ρ z) * z j) = v (M.Phi ρ z) * (a ⬝ᵥ z) := by
                simp only [dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
              have e2 : ∑ j, a j * ∑ k, (v (M.Phi ρ z) * (z j * z k)) * a k =
                  v (M.Phi ρ z) * (a ⬝ᵥ z) * (a ⬝ᵥ z) := by
                simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
              rw [e1, e2]; ring
            have hQ : ∀ (W : ℝ) (a : Fin d → ℝ),
                ∫ y, ∫ z, (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) ∂M.QR y ∂(ρ : Measure EY) =
                  W ^ 2 * dUnder M v ρ + 2 * W * (a ⬝ᵥ ell M v ρ) + a ⬝ᵥ (Cmat M v ρ *ᵥ a) := by
              intro W a
              simp only [hid]
              have inner : ∀ y, ∫ z, (W ^ 2 * v (M.Phi ρ z) + 2 * W * ∑ j, a j * (v (M.Phi ρ z) * z j) +
                  ∑ j, a j * ∑ k, (v (M.Phi ρ z) * (z j * z k)) * a k) ∂M.QR y =
                  W ^ 2 * ∫ z, v (M.Phi ρ z) ∂M.QR y +
                    2 * W * ∑ j, a j * ∫ z, v (M.Phi ρ z) * z j ∂M.QR y +
                    ∑ j, a j * ∑ k, (∫ z, v (M.Phi ρ z) * (z j * z k) ∂M.QR y) * a k := fun y =>
                hlinZ W a (M.QR y) (fun z => v (M.Phi ρ z)) (fun j z => v (M.Phi ρ z) * z j)
                  (fun j k z => v (M.Phi ρ z) * (z j * z k)) (PG.1 y) (fun j => (PGj j).1 y)
                  (fun j k => (PGjk j k).1 y)
              simp only [inner]
              rw [hlinY W a (ρ : Measure EY) (fun y => ∫ z, v (M.Phi ρ z) ∂M.QR y)
                (fun j y => ∫ z, v (M.Phi ρ z) * z j ∂M.QR y)
                (fun j k y => ∫ z, v (M.Phi ρ z) * (z j * z k) ∂M.QR y) PG.2 (fun j => (PGj j).2)
                (fun j k => (PGjk j k).2)]
              simp only [dUnder, ell, Cmat, dotProduct, mulVec, of_apply]
            have hpos : ∀ (W : ℝ) (a : Fin d → ℝ), (W ≠ 0 ∨ a ≠ 0) →
                0 < ∫ y, ∫ z, (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) ∂M.QR y ∂(ρ : Measure EY) := by
              intro W a hWa
              have key : ∀ y, ¬ ∀ᵐ z ∂M.QR y, W + a ⬝ᵥ z = 0 := by
                intro y h
                by_cases ha : a = 0
                · subst ha
                  have hW : W ≠ 0 := hWa.resolve_right (fun h => h rfl)
                  obtain ⟨z, hz⟩ := h.exists
                  simp at hz
                  exact hW hz
                have hzi : ∀ j, Integrable (fun z : Fin d → ℝ => z j) (M.QR y) := fun j =>
                  (hint (fun z : Fin d → ℝ => z j) (measurable_pi_apply j) 1 (fun z => by
                    rw [one_mul]; exact (hzj z j).trans (hn1 z))).1 y
                have hzzi : ∀ j k, Integrable (fun z : Fin d → ℝ => z j * z k) (M.QR y) := fun j k =>
                  (hint (fun z : Fin d → ℝ => z j * z k) ((measurable_pi_apply j).mul (measurable_pi_apply k)) 1 (fun z => by
                    rw [one_mul, abs_mul]
                    have h1 := hzj z j; have h2 := hzj z k
                    have : |z j| * |z k| ≤ ‖z‖ ^ 2 := by
                      rw [sq]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
                    linarith)).1 y
                have hm0 : W + ∑ k, a k * ∫ w, w k ∂M.QR y = 0 := by
                  have h1 : ∫ z, (W + a ⬝ᵥ z) ∂M.QR y = 0 := by
                    rw [integral_congr_ae h]; simp
                  simp only [dotProduct] at h1
                  rw [integral_add (integrable_const _)
                    (integrable_finsetSum _ fun k _ => (hzi k).const_mul _),
                    integral_finsetSum _ (fun k _ => (hzi k).const_mul _)] at h1
                  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
                    one_mul] at h1
                  exact h1
                have hcovi : ∀ j k, Integrable (fun z : Fin d → ℝ =>
                    (z j - ∫ w, w j ∂M.QR y) * (z k - ∫ w, w k ∂M.QR y)) (M.QR y) := fun j k => by
                  have := (((hzzi j k).sub ((hzi k).const_mul (∫ w, w j ∂M.QR y))).sub
                    ((hzi j).const_mul (∫ w, w k ∂M.QR y))).add
                    (integrable_const ((∫ w, w j ∂M.QR y) * ∫ w, w k ∂M.QR y))
                  refine this.congr (ae_of_all _ fun z => ?_)
                  simp only [Pi.add_apply, Pi.sub_apply]; ring
                have hcov := (hFM.cov_posDef y).dotProduct_mulVec_pos ha
                have hzero : (Matrix.of fun j k : Fin d =>
                    ∫ z, (z j - ∫ w, w j ∂M.QR y) * (z k - ∫ w, w k ∂M.QR y) ∂M.QR y) *ᵥ a = 0 := by
                  funext j
                  simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
                  simp_rw [← integral_mul_const]
                  rw [← integral_finsetSum _ (fun k _ => (hcovi j k).mul_const _)]
                  apply integral_eq_zero_of_ae
                  filter_upwards [h] with z hz
                  simp only [dotProduct] at hz
                  have e : ∀ c : Fin d → ℝ, ∑ k, (z j - c j) * (z k - c k) * a k =
                      (z j - c j) * (∑ k, a k * z k - ∑ k, a k * c k) := fun c => by
                    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
                    exact Finset.sum_congr rfl fun k _ => by ring
                  have e' := e (fun k => ∫ w, w k ∂M.QR y)
                  rw [Pi.zero_apply, e']
                  have : ∑ k, a k * z k - ∑ k, a k * ∫ w, w k ∂M.QR y = 0 := by linarith
                  rw [this, mul_zero]
                rw [hzero, dotProduct_zero] at hcov
                exact lt_irrefl _ hcov
              have hinner : ∀ y, 0 < ∫ z, (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) ∂M.QR y := by
                intro y
                rw [integral_pos_iff_support_of_nonneg (fun z => hF0 W a z) ((PF W a).1 y),
                  pos_iff_ne_zero]
                intro h0
                apply key y
                rw [measure_eq_zero_iff_ae_notMem] at h0
                filter_upwards [h0] with z hz
                simp only [Function.mem_support, not_not] at hz
                rcases mul_eq_zero.1 hz with h | h
                · exact pow_eq_zero_iff two_ne_zero |>.1 h
                · exact absurd h (hvb _).1.ne'
              rw [integral_pos_iff_support_of_nonneg (fun y => (hinner y).le) (PF W a).2]
              have : Function.support (fun y => ∫ z, (W + a ⬝ᵥ z) ^ 2 * v (M.Phi ρ z) ∂M.QR y) =
                  Set.univ := Set.eq_univ_of_forall fun y => (hinner y).ne'
              rw [this, measure_univ]; exact one_pos
            have hherm : (Cmat M v ρ).IsHermitian := by
              refine Matrix.IsHermitian.ext fun j k => ?_
              simp only [Cmat, of_apply, star_trivial]
              refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae
                (ae_of_all _ fun z => ?_))
              dsimp only; ring
            have hCpos : (Cmat M v ρ).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hherm
              fun a ha => by
                rw [star_trivial]
                have := hpos 0 a (Or.inr ha)
                rw [hQ 0 a] at this
                simpa using this
            refine ⟨hCpos, ?_, ?_⟩
            · have hCu : Cmat M v ρ *ᵥ ((Cmat M v ρ)⁻¹ *ᵥ ell M v ρ) = ell M v ρ := by
                rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hCpos.isUnit),
                  one_mulVec]
              have := hpos 1 (-((Cmat M v ρ)⁻¹ *ᵥ ell M v ρ)) (Or.inl one_ne_zero)
              rw [hQ] at this
              have e1 : (-((Cmat M v ρ)⁻¹ *ᵥ ell M v ρ)) ⬝ᵥ ell M v ρ =
                  -(ell M v ρ ⬝ᵥ ((Cmat M v ρ)⁻¹ *ᵥ ell M v ρ)) := by
                rw [neg_dotProduct, dotProduct_comm]
              have e2 : (-((Cmat M v ρ)⁻¹ *ᵥ ell M v ρ)) ⬝ᵥ
                  (Cmat M v ρ *ᵥ -((Cmat M v ρ)⁻¹ *ᵥ ell M v ρ)) =
                  ell M v ρ ⬝ᵥ ((Cmat M v ρ)⁻¹ *ᵥ ell M v ρ) := by
                rw [mulVec_neg, hCu, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]
              rw [e1, e2] at this
              linarith
            · have h1 : 0 ≤ ell M v ρ ⬝ᵥ ((Cmat M v ρ)⁻¹ *ᵥ ell M v ρ) := by
                have := hCpos.inv.posSemidef.dotProduct_mulVec_nonneg (ell M v ρ)
                rwa [star_trivial] at this
              have h2 : dUnder M v ρ ≤ 1 := by
                unfold dUnder
                calc ∫ y, ∫ z, v (M.Phi ρ z) ∂M.QR y ∂(ρ : Measure EY)
                    ≤ ∫ y, (1 : ℝ) ∂(ρ : Measure EY) := integral_mono PG.2 (integrable_const 1)
                      (fun y => (integral_mono (PG.1 y) (integrable_const 1)
                        (fun z => (hvb _).2)).trans (by simp))
                  _ = 1 := by simp
              linarith
          have D1 : ∀ (m : ℕ) (j : ℕ → ℝ) (x : ℝ) (φ : (n : ℕ) → (Fin n → Fin d → ℝ) → Fin d → ℝ)
              (r : Fin (m+1) → Fin d → ℝ), wealth j x φ (m+1) r =
                wealth (fun k => j (k+1)) ((1 + j 1) * (x + φ 0 (fun k => Fin.elim0 k) ⬝ᵥ r 0))
                  (fun k r' => φ (k+1) (Fin.cons (r 0) r')) m (Fin.tail r) := by
            intro m
            induction m with
            | zero =>
              intro j x φ r
              have h0 : (Fin.init r) = (fun k => Fin.elim0 k) := funext (fun k => k.elim0)
              simp only [wealth, h0]
              rfl
            | succ m ih =>
              intro j x φ r
              rw [wealth, ih, wealth]
              have h1 : Fin.tail (Fin.init r) = Fin.init (Fin.tail r) := by
                funext k; rfl
              have h2 : (Fin.cons (r 0) (Fin.init (Fin.tail r)) : Fin (m+1) → Fin d → ℝ) = Fin.init r := by
                funext k
                refine Fin.cases ?_ ?_ k
                · rfl
                · intro k; rfl
              rw [h1, h2]
              rfl
          have D2 : ∀ (n : ℕ) (ρ : ProbabilityMeasure EY) (z : Fin d → ℝ) (r : Fin n → Fin d → ℝ),
              M.filter ρ (n+1) (Fin.cons z r) = M.filter (M.Phi ρ z) n r := by
            intro n
            induction n with
            | zero => intro ρ z r; rfl
            | succ n ih =>
              intro ρ z r
              show M.Phi (M.filter ρ (n+1) (Fin.init (Fin.cons z r : Fin (n+2) → Fin d → ℝ)))
                  ((Fin.cons z r : Fin (n+2) → Fin d → ℝ) (Fin.last (n+1))) =
                M.Phi (M.filter (M.Phi ρ z) n (Fin.init r)) (r (Fin.last n))
              have h2 : (Fin.init (Fin.cons z r : Fin (n+2) → Fin d → ℝ)) = Fin.cons z (Fin.init r) := by
                funext k
                refine Fin.cases ?_ ?_ k
                · rfl
                · intro k; rfl
              rw [h2, ih]
              rfl
          have D3 : ∀ (n : ℕ) (j : ℕ → ℝ) (x : ℝ) (ρ : ProbabilityMeasure EY)
              (f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ) (z : Fin d → ℝ) (r : Fin n → Fin d → ℝ),
              markovWealth M j x ρ f (n+1) (Fin.cons z r) =
                markovWealth M (fun k => j (k+1)) ((1 + j 1) * (x + f 0 (x, ρ) ⬝ᵥ z)) (M.Phi ρ z)
                  (fun k => f (k+1)) n r := by
            intro n
            induction n with
            | zero => intro j x ρ f z r; rfl
            | succ n ih =>
              intro j x ρ f z r
              show (1 + j (n+1+1)) * (markovWealth M j x ρ f (n+1) (Fin.init (Fin.cons z r : Fin (n+2) → Fin d → ℝ)) +
                f (n+1) (markovWealth M j x ρ f (n+1) (Fin.init (Fin.cons z r : Fin (n+2) → Fin d → ℝ)),
                  M.filter ρ (n+1) (Fin.init (Fin.cons z r : Fin (n+2) → Fin d → ℝ))) ⬝ᵥ
                  (Fin.cons z r : Fin (n+2) → Fin d → ℝ) (Fin.last (n+1))) =
                (1 + j (n+1+1)) * (markovWealth M (fun k => j (k+1)) ((1 + j 1) * (x + f 0 (x, ρ) ⬝ᵥ z)) (M.Phi ρ z)
                  (fun k => f (k+1)) n (Fin.init r) +
                  f (n+1) (markovWealth M (fun k => j (k+1)) ((1 + j 1) * (x + f 0 (x, ρ) ⬝ᵥ z)) (M.Phi ρ z)
                  (fun k => f (k+1)) n (Fin.init r), M.filter (M.Phi ρ z) n (Fin.init r)) ⬝ᵥ r (Fin.last n))
              have h2 : (Fin.init (Fin.cons z r : Fin (n+2) → Fin d → ℝ)) = Fin.cons z (Fin.init r) := by
                funext k
                refine Fin.cases ?_ ?_ k
                · rfl
                · intro k; rfl
              rw [h2, ih, D2]
              rfl
          have D4 : ∀ (n : ℕ) (j : ℕ → ℝ) (x : ℝ) (ρ : ProbabilityMeasure EY)
              (f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ) (r : Fin n → Fin d → ℝ),
              wealth j x (markovStrategy M j x ρ f) n r = markovWealth M j x ρ f n r := by
            intro n
            induction n with
            | zero => intro j x ρ f r; rfl
            | succ n ih =>
              intro j x ρ f r
              rw [wealth, markovWealth, ih]
              rfl
          have D5 : ∀ (n : ℕ) (j : ℕ → ℝ) (x t : ℝ) (φ : (n : ℕ) → (Fin n → Fin d → ℝ) → Fin d → ℝ)
              (r : Fin n → Fin d → ℝ),
              wealth j x (fun k r => t • φ k r) n r = S0 j n * x + t * (wealth j x φ n r - S0 j n * x) := by
            intro n
            induction n with
            | zero => intro j x t φ r; simp [wealth, S0]
            | succ n ih =>
              intro j x t φ r
              rw [wealth, wealth, ih]
              simp only [S0, Finset.prod_range_succ, smul_dotProduct, smul_eq_mul]
              ring
          have D6 : ∀ (j : ℕ → ℝ) (m : ℕ), S0 j (m+1) = (1 + j 1) * S0 (fun k => j (k+1)) m := by
            intro j m
            simp only [S0]
            rw [Finset.prod_range_succ']
            ring
          have D7 : ∀ (n : ℕ) (j : ℕ → ℝ) (x : ℝ) (φ : (n : ℕ) → (Fin n → Fin d → ℝ) → Fin d → ℝ),
              (∀ k < n, Measurable (φ k)) → Measurable (wealth j x φ n) := by
            intro n
            induction n with
            | zero => intro j x φ _; exact measurable_const
            | succ n ih =>
              intro j x φ hφ
              have hinit : Measurable (fun r : Fin (n+1) → Fin d → ℝ => Fin.init r) := by
                exact measurable_pi_lambda _ (fun k => measurable_pi_apply _)
              have hw := (ih j x φ (fun k hk => hφ k (by omega))).comp hinit
              have hp := (hφ n (by omega)).comp hinit
              have hl : Measurable (fun r : Fin (n+1) → Fin d → ℝ => r (Fin.last n)) := measurable_pi_apply _
              show Measurable (fun r : Fin (n+1) → Fin d → ℝ => (1 + j (n + 1)) * (wealth j x φ n (Fin.init r) + φ n (Fin.init r) ⬝ᵥ r (Fin.last n)))
              refine measurable_const.mul (hw.add ?_)
              simp only [dotProduct]
              refine Finset.measurable_sum _ (fun k _ => ?_)
              exact ((measurable_pi_apply k).comp hp).mul ((measurable_pi_apply k).comp hl)

          have dS : ∀ k ρ, 0 < dSeq M k ρ ∧ dSeq M k ρ ≤ 1 := by
            intro k
            induction k with
            | zero => intro ρ; simp [dSeq]
            | succ k ih =>
              intro ρ
              have := C_pos (dSeq M k) (B_dSeq k).1 ih ρ
              exact ⟨this.2.1, this.2.2⟩
          have hCpd : ∀ k ρ, (Cmat M (dSeq M k) ρ).PosDef := fun k ρ =>
            (C_pos _ (B_dSeq k).1 (dS k) ρ).1
          have C3 : ∀ (C : Matrix (Fin d) (Fin d) ℝ) (l : Fin d → ℝ) (du W : ℝ) (a : Fin d → ℝ),
              C.PosDef →
              W ^ 2 * (du - l ⬝ᵥ (C⁻¹ *ᵥ l)) + (a + W • (C⁻¹ *ᵥ l)) ⬝ᵥ (C *ᵥ (a + W • (C⁻¹ *ᵥ l))) =
                W ^ 2 * du + 2 * W * (a ⬝ᵥ l) + a ⬝ᵥ (C *ᵥ a) := by
            intro C l du W a hC
            have hdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
            have hCu : C *ᵥ (C⁻¹ *ᵥ l) = l := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv C hdet, Matrix.one_mulVec]
            have hsym : ∀ v w : Fin d → ℝ, v ⬝ᵥ (C *ᵥ w) = w ⬝ᵥ (C *ᵥ v) := by
              intro v w
              have hT : Cᵀ = C := by
                have := hC.isHermitian
                rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
                exact this
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
            set u := C⁻¹ *ᵥ l
            have e1 : (a + W • u) ⬝ᵥ (C *ᵥ (a + W • u)) =
                a ⬝ᵥ (C *ᵥ a) + 2 * W * (a ⬝ᵥ l) + W ^ 2 * (l ⬝ᵥ u) := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, hCu, add_dotProduct, dotProduct_add,
                dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
                hsym u a, hCu, dotProduct_comm u l]
              simp only [smul_eq_mul]
              ring
            rw [e1]
            ring
          have hcons : ∀ (k : ℕ) (z : Fin d → ℝ),
              Measurable (fun r' : Fin k → Fin d → ℝ => (Fin.cons z r' : Fin (k+1) → Fin d → ℝ)) := by
            intro k z
            refine measurable_pi_lambda _ (fun t => ?_)
            refine Fin.cases ?_ (fun t => ?_) t
            · simp only [Fin.cons_zero]; exact measurable_const
            · simp only [Fin.cons_succ]; exact measurable_pi_apply t
          have L5 : ∀ (m : ℕ) (j : ℕ → ℝ) (x : ℝ) (ρ : ProbabilityMeasure EY)
              (φ : (n : ℕ) → (Fin n → Fin d → ℝ) → Fin d → ℝ), (∀ k < m, Measurable (φ k)) →
              ENNReal.ofReal ((x * S0 j m - b) ^ 2 * dSeq M m ρ) ≤
                ∫⁻ r, ENNReal.ofReal ((wealth j x φ m r - b) ^ 2) ∂M.returnLaw ρ m := by
            intro m
            induction m with
            | zero =>
              intro j x ρ φ _
              have := A_prob ρ 0
              simp [wealth, S0, dSeq]
            | succ m ih =>
              intro j x ρ φ hφ
              rw [A_firstStep m ρ _ ((D7 (m+1) j x φ hφ).sub_const b |>.pow_const 2 |>.ennreal_ofReal)]
              set a := φ 0 (fun k => Fin.elim0 k) with ha
              set S := S0 j (m+1) with hS
              have key : ∀ z, ENNReal.ofReal ((S * x - b + (S • a) ⬝ᵥ z) ^ 2 * dSeq M m (M.Phi ρ z)) ≤
                  ∫⁻ r, ENNReal.ofReal ((wealth j x φ (m+1) (Fin.cons z r) - b) ^ 2)
                    ∂M.returnLaw (M.Phi ρ z) m := by
                intro z
                have := ih (fun k => j (k+1)) ((1 + j 1) * (x + a ⬝ᵥ z)) (M.Phi ρ z)
                  (fun k r' => φ (k+1) (Fin.cons z r'))
                  (fun k hk => (hφ (k+1) (by omega)).comp (hcons k z))
                have e : ∀ r : Fin m → Fin d → ℝ, wealth j x φ (m+1) (Fin.cons z r) =
                    wealth (fun k => j (k+1)) ((1 + j 1) * (x + a ⬝ᵥ z))
                      (fun k r' => φ (k+1) (Fin.cons z r')) m r := by
                  intro r
                  rw [D1 m j x φ]
                  simp only [Fin.cons_zero, Fin.tail_cons]
                  rfl
                simp_rw [e]
                convert this using 3
                rw [hS, D6, smul_dotProduct, smul_eq_mul]
                ring
              have hq := C_quad (dSeq M m) (B_dSeq m).1 (dS m) ρ (S * x - b) (S • a)
              calc ENNReal.ofReal ((x * S - b) ^ 2 * dSeq M (m+1) ρ)
                  ≤ ENNReal.ofReal ((S * x - b) ^ 2 * dUnder M (dSeq M m) ρ +
                      2 * (S * x - b) * ((S • a) ⬝ᵥ ell M (dSeq M m) ρ) +
                      (S • a) ⬝ᵥ (Cmat M (dSeq M m) ρ *ᵥ (S • a))) := by
                    apply ENNReal.ofReal_le_ofReal
                    rw [← C3 _ _ _ (S * x - b) (S • a) (hCpd m ρ)]
                    have h0 := (hCpd m ρ).posSemidef.dotProduct_mulVec_nonneg
                      ((S • a) + (S * x - b) • ((Cmat M (dSeq M m) ρ)⁻¹ *ᵥ ell M (dSeq M m) ρ))
                    simp only [star_trivial] at h0
                    have : dSeq M (m+1) ρ = dUnder M (dSeq M m) ρ - ell M (dSeq M m) ρ ⬝ᵥ
                        ((Cmat M (dSeq M m) ρ)⁻¹ *ᵥ ell M (dSeq M m) ρ) := rfl
                    rw [this]
                    nlinarith
                _ = _ := hq.symm
                _ ≤ _ := lintegral_mono (fun y => lintegral_mono (fun z => key z))
          have D8 : ∀ (n : ℕ) (j : ℕ → ℝ) (x : ℝ) (ρ : ProbabilityMeasure EY)
              (f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ), (∀ k, Measurable (f k)) →
              Measurable (markovWealth M j x ρ f n) := by
            intro n
            induction n with
            | zero => intro j x ρ f _; exact measurable_const
            | succ n ih =>
              intro j x ρ f hf
              have hinit : Measurable (fun r : Fin (n+1) → Fin d → ℝ => Fin.init r) := by
                exact measurable_pi_lambda _ (fun k => measurable_pi_apply _)
              have hw := (ih j x ρ f hf).comp hinit
              have hp := (hf n).comp (hw.prodMk ((B_filter ρ n).comp hinit))
              have hl : Measurable (fun r : Fin (n+1) → Fin d → ℝ => r (Fin.last n)) := measurable_pi_apply _
              show Measurable (fun r : Fin (n+1) → Fin d → ℝ => (1 + j (n + 1)) *
                (markovWealth M j x ρ f n (Fin.init r) + f n (markovWealth M j x ρ f n (Fin.init r),
                  M.filter ρ n (Fin.init r)) ⬝ᵥ r (Fin.last n)))
              refine measurable_const.mul (hw.add ?_)
              simp only [dotProduct]
              refine Finset.measurable_sum _ (fun k _ => ?_)
              exact ((measurable_pi_apply k).comp hp).mul ((measurable_pi_apply k).comp hl)
          have L6 : ∀ (m : ℕ) (j : ℕ → ℝ) (x : ℝ) (ρ : ProbabilityMeasure EY)
              (f : ℕ → ℝ × ProbabilityMeasure EY → Fin d → ℝ), (∀ k, Measurable (f k)) →
              (∀ k < m, ∀ p : ℝ × ProbabilityMeasure EY, S0 (fun t => j (t + k)) (m - k) • f k p =
                (b - p.1 * S0 (fun t => j (t + k)) (m - k)) •
                  ((Cmat M (dSeq M (m - (k+1))) p.2)⁻¹ *ᵥ ell M (dSeq M (m - (k+1))) p.2)) →
              ∫⁻ r, ENNReal.ofReal ((markovWealth M j x ρ f m r - b) ^ 2) ∂M.returnLaw ρ m =
                ENNReal.ofReal ((x * S0 j m - b) ^ 2 * dSeq M m ρ) := by
            intro m
            induction m with
            | zero =>
              intro j x ρ f _ _
              have := A_prob ρ 0
              simp [markovWealth, S0, dSeq]
            | succ m ih =>
              intro j x ρ f hfm hf
              rw [A_firstStep m ρ _ ((D8 (m+1) j x ρ f hfm).sub_const b |>.pow_const 2 |>.ennreal_ofReal)]
              set S := S0 j (m+1) with hS
              set u := (Cmat M (dSeq M m) ρ)⁻¹ *ᵥ ell M (dSeq M m) ρ with hu
              have hf0 : S • f 0 (x, ρ) = (b - x * S) • u := by
                have := hf 0 (by omega) (x, ρ)
                simpa using this
              have hfm' : ∀ k, Measurable ((fun k => f (k+1)) k) := fun k => hfm (k+1)
              have hf' : ∀ k < m, ∀ p : ℝ × ProbabilityMeasure EY,
                  S0 (fun t => (fun k => j (k+1)) (t + k)) (m - k) • (fun k => f (k+1)) k p =
                  (b - p.1 * S0 (fun t => (fun k => j (k+1)) (t + k)) (m - k)) •
                    ((Cmat M (dSeq M (m - (k+1))) p.2)⁻¹ *ᵥ ell M (dSeq M (m - (k+1))) p.2) := by
                intro k hk p
                have := hf (k+1) (by omega) p
                rw [Nat.add_sub_add_right, Nat.add_sub_add_right] at this
                exact this
              have key : ∀ z, ∫⁻ r, ENNReal.ofReal ((markovWealth M j x ρ f (m+1) (Fin.cons z r) - b) ^ 2)
                    ∂M.returnLaw (M.Phi ρ z) m =
                  ENNReal.ofReal ((S * x - b + (-(S * x - b) • u) ⬝ᵥ z) ^ 2 * dSeq M m (M.Phi ρ z)) := by
                intro z
                simp_rw [D3]
                rw [ih _ _ _ _ hfm' hf']
                congr 3
                rw [hS, D6]
                have e2 : (1 + j 1) * (x + f 0 (x, ρ) ⬝ᵥ z) * S0 (fun k => j (k + 1)) m =
                    S * x + (S • f 0 (x, ρ)) ⬝ᵥ z := by
                  rw [hS, D6, smul_dotProduct, smul_eq_mul]; ring
                rw [← D6, ← hS, e2, hf0, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
                ring
              simp_rw [key]
              rw [C_quad (dSeq M m) (B_dSeq m).1 (dS m) ρ (S * x - b) (-(S * x - b) • u)]
              congr 1
              rw [← C3 _ _ _ (S * x - b) (-(S * x - b) • u) (hCpd m ρ)]
              have : (-(S * x - b) • u + (S * x - b) • u) = 0 := by
                rw [← add_smul]; simp
              rw [← hu, this]
              simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero]
              have : dSeq M (m+1) ρ = dUnder M (dSeq M m) ρ - ell M (dSeq M m) ρ ⬝ᵥ u := rfl
              rw [this]; ring
          have S0pos : ∀ n, 0 < S0 i n := fun n =>
            Finset.prod_pos (fun k _ => by linarith [hi (k+1)])
          have S0split : ∀ n, n ≤ N → ∀ h : ℕ → ℝ, (∀ t, h t = i (n + t)) →
              S0 i N = S0 i n * S0 h (N - n) := by
            intro n hn h hh
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
            simp only [S0, Nat.add_sub_cancel_left]
            rw [Finset.prod_range_add]
            congr 1
            refine Finset.prod_congr rfl (fun k _ => ?_)
            rw [hh]; rfl
          have hfstar : ∀ n, Measurable (fstar n) := fun n =>
            (measurable_const.sub measurable_fst).smul ((B_dSeq _).2.comp measurable_snd)
          have hcost : ∀ n, n ≤ N → ∀ (x : ℝ) (ρ : ProbabilityMeasure EY),
              ∫⁻ r, ENNReal.ofReal ((markovWealth M (fun k => i (n + k)) x ρ (fun k => fstar (n + k))
                (N - n) r - b) ^ 2) ∂M.returnLaw ρ (N - n) =
                ENNReal.ofReal ((x * S0 (fun k => i (n + k)) (N - n) - b) ^ 2 * dSeq M (N - n) ρ) := by
            intro n hn x ρ
            refine L6 (N - n) _ x ρ _ (fun k => hfstar (n + k)) ?_
            intro k hk p
            have hsp := S0split (n + k) (by omega) (fun t => i (n + (t + k)))
              (fun t => by congr 1; omega)
            have e1 : N - n - k = N - (n + k) := by omega
            have e2 : N - n - (k + 1) = N - (n + k + 1) := by omega
            rw [e1, e2]
            show S0 (fun t => i (n + (t + k))) (N - (n + k)) • fstar (n + k) p = _
            simp only [fstar, smul_smul]
            congr 1
            have h1 := S0pos (n + k)
            have h2 := S0pos N
            rw [hsp] at h2 ⊢
            have h3 : 0 < S0 (fun t => i (n + (t + k))) (N - (n + k)) := by
              by_contra hc; push_neg at hc; nlinarith
            field_simp
          have hmeasS : ∀ n (x : ℝ) (ρ : ProbabilityMeasure EY) k,
              Measurable (markovStrategy M (fun k => i (n + k)) x ρ (fun k => fstar (n + k)) k) := by
            intro n x ρ k
            exact (hfstar (n + k)).comp ((D8 k _ x ρ _ (fun k => hfstar (n + k))).prodMk (B_filter ρ k))
          have partA : ∀ (n : ℕ) (x : ℝ) (ρ : ProbabilityMeasure EY), n ≤ N →
              qpValue M i N b n x ρ =
                ENNReal.ofReal ((x * S0 i N / S0 i n - b) ^ 2 * dSeq M (N - n) ρ) := by
            intro n x ρ hn
            have hS : x * S0 i N / S0 i n = x * S0 (fun k => i (n + k)) (N - n) := by
              rw [S0split n hn _ (fun t => rfl)]
              have := S0pos n
              field_simp
            rw [hS]
            apply le_antisymm
            · calc qpValue M i N b n x ρ
                  ≤ ∫⁻ r, ENNReal.ofReal ((wealth (fun k => i (n + k)) x
                      (markovStrategy M (fun k => i (n + k)) x ρ (fun k => fstar (n + k))) (N - n) r - b) ^ 2)
                      ∂M.returnLaw ρ (N - n) := by
                    unfold qpValue
                    exact iInf₂_le _ (fun k _ => hmeasS n x ρ k)
                _ = _ := by
                    simp_rw [D4]
                    exact hcost n hn x ρ
            · unfold qpValue
              exact le_iInf₂ (fun φ hφ => L5 (N - n) _ x ρ φ hφ)
          refine ⟨partA, ?_⟩
          intro x0
          intro πstar P X
          have hπ : ∀ k, Measurable (πstar k) := fun k =>
            (hfstar k).comp ((D8 k i x0 M.Q0 fstar hfstar).prodMk (B_filter M.Q0 k))
          have hXeq : ∀ r, X r = markovWealth M i x0 M.Q0 fstar N r := fun r => D4 N i x0 M.Q0 fstar r
          have hc0 := hcost 0 (Nat.zero_le _) x0 M.Q0
          simp only [zero_add, Nat.sub_zero] at hc0
          have hcostX : ∫⁻ r, ENNReal.ofReal ((X r - b) ^ 2) ∂P =
              ENNReal.ofReal ((x0 * S0 i N - b) ^ 2 * dSeq M N M.Q0) := by
            simp_rw [hXeq]; exact hc0
          have hPprob : IsProbabilityMeasure P := A_prob M.Q0 N
          have hXm : Measurable X := D7 N i x0 πstar (fun k _ => hπ k)
          have hint2 : Integrable (fun r => (X r - b) ^ 2) P := by
            refine ⟨(hXm.sub_const b).pow_const 2 |>.aestronglyMeasurable, ?_⟩
            unfold HasFiniteIntegral
            have : ∀ r, ‖(X r - b) ^ 2‖ₑ = ENNReal.ofReal ((X r - b) ^ 2) := fun r =>
              Real.enorm_eq_ofReal (sq_nonneg _)
            simp_rw [this, hcostX]
            exact ENNReal.ofReal_lt_top
          have hXb : MemLp (fun r => X r - b) 2 P :=
            (memLp_two_iff_integrable_sq (hXm.sub_const b).aestronglyMeasurable).mpr hint2
          have hX2 : MemLp X 2 P := by
            have := hXb.add (memLp_const b)
            convert this using 1
            funext r; simp
          refine ⟨fun k _ => hπ k, hX2, ?_, ?_⟩
          · rw [hcostX, partA 0 x0 M.Q0 (Nat.zero_le _)]
            simp [S0]
          -- part c
          set S := S0 i N with hSdef
          set W := S * x0 - b with hW
          set dd := dSeq M N M.Q0 with hdd
          set G : (Fin N → Fin d → ℝ) → ℝ := fun r => X r - S * x0 with hG
          have hGm : MemLp G 2 P := by
            have := hX2.sub (memLp_const (S * x0))
            convert this using 1
            funext r; simp [hG]
          have hGi : Integrable G P := hGm.integrable one_le_two
          have hG2i : Integrable (fun r => G r ^ 2) P :=
            (memLp_two_iff_integrable_sq hGm.1).mp hGm
          set A := ∫ r, G r ∂P with hA
          set B := ∫ r, G r ^ 2 ∂P with hB
          have hexp : ∀ c t : ℝ, ∫ r, (c + t * G r) ^ 2 ∂P = c ^ 2 + 2 * t * c * A + t ^ 2 * B := by
            intro c t
            have e : ∀ r, (c + t * G r) ^ 2 = c ^ 2 + ((2 * t * c) * G r + t ^ 2 * G r ^ 2) := by
              intro r; ring
            simp_rw [e]
            have i1 : Integrable (fun r => 2 * t * c * G r) P := hGi.const_mul _
            have i2 : Integrable (fun r => t ^ 2 * G r ^ 2) P := hG2i.const_mul _
            have i3 : Integrable (fun r => 2 * t * c * G r + t ^ 2 * G r ^ 2) P := i1.add i2
            rw [integral_add (integrable_const _) i3, integral_add i1 i2, integral_const_mul,
              integral_const_mul]
            simp
            ring
          have hint_t : ∀ c t : ℝ, Integrable (fun r => (c + t * G r) ^ 2) P := by
            intro c t
            have e : ∀ r, (c + t * G r) ^ 2 = c ^ 2 + ((2 * t * c) * G r + t ^ 2 * G r ^ 2) := by
              intro r; ring
            simp_rw [e]
            have i1 : Integrable (fun r => 2 * t * c * G r) P := hGi.const_mul _
            have i2 : Integrable (fun r => t ^ 2 * G r ^ 2) P := hG2i.const_mul _
            have i3 : Integrable (fun r => 2 * t * c * G r + t ^ 2 * G r ^ 2) P := i1.add i2
            exact (integrable_const _).add i3
          have hlin : ∀ c t : ℝ, ∫⁻ r, ENNReal.ofReal ((c + t * G r) ^ 2) ∂P =
              ENNReal.ofReal (c ^ 2 + 2 * t * c * A + t ^ 2 * B) := by
            intro c t
            rw [← hexp, ofReal_integral_eq_lintegral_ofReal (hint_t c t)
              (Filter.Eventually.of_forall (fun r => sq_nonneg _))]
          have hWX : ∀ r, X r - b = W + 1 * G r := by intro r; simp [hG, hW]
          have h1 : W ^ 2 + 2 * 1 * W * A + 1 ^ 2 * B = W ^ 2 * dd := by
            have := hcostX
            simp_rw [hWX, hlin] at this
            have hn1 : 0 ≤ W ^ 2 + 2 * 1 * W * A + 1 ^ 2 * B := by
              rw [← hexp]; exact integral_nonneg (fun r => sq_nonneg _)
            have hn2 : 0 ≤ (x0 * S - b) ^ 2 * dd := mul_nonneg (sq_nonneg _) (dS N M.Q0).1.le
            rw [ENNReal.ofReal_eq_ofReal_iff hn1 hn2] at this
            rw [this, hW]; ring
          have hq : ∀ t : ℝ, W ^ 2 * dd ≤ W ^ 2 + 2 * t * W * A + t ^ 2 * B := by
            intro t
            have hφt : ∀ k < N, Measurable (fun r => t • πstar k r) := fun k _ => (hπ k).const_smul t
            have := L5 N i x0 M.Q0 (fun k r => t • πstar k r) hφt
            have e : ∀ r, wealth i x0 (fun k r => t • πstar k r) N r - b = W + t * G r := by
              intro r
              rw [D5]
              simp only [hG, hW, hSdef]
              ring
            change _ ≤ ∫⁻ r, _ ∂P at this
            simp_rw [e, hlin] at this
            have hn : 0 ≤ W ^ 2 + 2 * t * W * A + t ^ 2 * B := by
              rw [← hexp]; exact integral_nonneg (fun r => sq_nonneg _)
            rw [ENNReal.ofReal_le_ofReal_iff hn] at this
            calc W ^ 2 * dd = (x0 * S - b) ^ 2 * dd := by rw [hW]; ring
              _ ≤ _ := this
          have hBnn : 0 ≤ B := integral_nonneg (fun r => sq_nonneg _)
          have hvar : A ^ 2 ≤ B := by
            have := hexp (-A) 1
            have h0 : 0 ≤ ∫ r, (-A + 1 * G r) ^ 2 ∂P := integral_nonneg (fun r => sq_nonneg _)
            nlinarith
          have hc : W * A + B = 0 := by
            by_contra hne
            set c := W * A + B
            have := hq (1 - c / (B + 1))
            have hB1 : 0 < B + 1 := by linarith
            set s := c / (B + 1) with hs
            have hsc : s * (B + 1) = c := by rw [hs]; field_simp
            have hs0 : s ≠ 0 := by
              intro h0; rw [h0] at hsc; exact hne (by linarith)
            have hs2 : 0 < s ^ 2 := by positivity
            nlinarith
          have hAval : A = W * (dd - 1) := by
            by_cases hW0 : W = 0
            · have hB0 : B = 0 := by rw [hW0] at hc; linarith
              have : A ^ 2 ≤ 0 := by linarith
              have hA0 : A = 0 := by nlinarith
              rw [hA0, hW0]; ring
            · have : W * (W + A - W * dd) = 0 := by nlinarith
              rcases mul_eq_zero.mp this with h | h
              · exact absurd h hW0
              · linarith
          have hBval : B = W ^ 2 * (1 - dd) := by
            have : B = - (W * A) := by linarith
            rw [this, hAval]; ring
          have hXG : ∀ r, X r = S * x0 + 1 * G r := by intro r; simp [hG]
          refine ⟨?_, ?_⟩
          · have : ∫ r, X r ∂P = S * x0 + A := by
              simp_rw [hXG]
              rw [integral_add (integrable_const _) (by simpa using hGi)]
              simp [hA]
            rw [this, hAval, hW]; ring
          · have : ∫ r, X r ^ 2 ∂P = (S * x0) ^ 2 + 2 * 1 * (S * x0) * A + 1 ^ 2 * B := by
              simp_rw [hXG]; exact hexp _ _
            rw [this, hBval, hAval, hW]; ring
