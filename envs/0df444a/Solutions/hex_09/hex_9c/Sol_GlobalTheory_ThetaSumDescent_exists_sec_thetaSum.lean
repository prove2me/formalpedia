-- Prove2me | solution 1 for GlobalTheory.ThetaSumDescent.exists_sec_thetaSum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:32:07.789856+00:00
-- url     : https://prove2.me/submissions/b3216754-acba-46c0-b58f-0ff3deed1c20

import Mathlib
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSectionOneClassSeriesDescends
import Definitions.hex_c2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueLinearInPolynomial
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Theorems.hex_44.hex_bd.Thm_Formalism_L2_Pj_sec_mul
import Theorems.hex_66.hex_8f.Thm_GlobalTheory_DatumInverseCharacter_exists_quot_equiv
import Theorems.hex_f2.hex_f7.Thm_GlobalTheory_ShortValMove_shortValAt_move
import Theorems.hex_83.hex_9c.Thm_GlobalTheory_ThetaSumDescent_evR_sum_mul
import Theorems.hex_24.hex_50.Thm_GlobalTheory_ThetaSumDescent_exists_sec_of_moveInv
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_ThetaSumDescent_exists_sec_theta
import Theorems.hex_10.hex_a6.Thm_GlobalTheory_ThetaSumDescent_sum_values_eq
import Theorems.hex_ce.hex_27.Thm_GlobalTheory_admissible_columns_le_and_harmonic_map_cover
import Theorems.hex_75.hex_18.Thm_GlobalTheory_chartIndependence_unconditional
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.CoverDescent
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaSumDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
theorem solution (d : DeltaDat Xo c n) (hlev : d.IsLev) [StarRing (𝓞 E)] (hnab : IsNab d.Xo₂ d.c₂ d.nab₂)
    (Λ : GenLat E n) (N : ℕ) (hU : Λ.Unimod) (hT : Λ.TrivAt d.l₂.M) (hO : Λ.LevOK N d.l₂.M) (a : (E →+* ℂ) × ℕ → ℕ)
    {T : Type} [Fintype T] (cs : T → Rul d.Xo₂ d.c₂) (w : T → (Fin n → LevQ Dw d.l₂) → c.F)
    (P : T → MvPolynomial (LtN Dw n) c.F) (hcs : ∀ t, cs t ∈ sec d.Xo₂ d.c₂ 0 0)
    (hP : ∀ t, P t ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)))
    (hinv : SumInv d cs w P) :
    ∃ f ∈ sec Xo c a n, ∀ (k : Type) [Field k] [IsAlgClosed k] [Algebra c.F k] [Algebra d.c₂.F k],
      (∀ x : c.F, algebraMap d.c₂.F k (d.eF x) = algebraMap c.F k x) →
      ∀ (y : FrPt Xo c k) (y₂ : FrPt d.Xo₂ d.c₂ k), FrOver d y₂ y → ∃ v : T → k,
        (∀ t, thLaValAt d.Xo₂ d.c₂ d.nab₂ (fun q => d.eF (w t q)) Λ N
          (MvPolynomial.map (d.eF : c.F →+* d.c₂.F) (P t)) y₂ (v t)) ∧
        evR Xo c f y = ∑ t, evR d.Xo₂ d.c₂ (cs t) y₂ * v t := by
  have hP₂ := fun t => (GlobalTheory.admissible_columns_le_and_harmonic_map_cover E H Dw l Xo c n d).2 a _ (hP t)
  choose th hth hval using fun t => exists_sec_theta d.nab₂ hnab Λ N hU hT hO a _ (hP₂ t) (fun q => d.eF (w t q)) 1
  have hG : ∑ t, cs t * th t ∈ sec d.Xo₂ d.c₂ a n := Submodule.sum_mem _ fun t _ => by
    simpa using sec_mul d.Xo₂ d.c₂ 0 a 0 n (hcs t) (hth t)
  obtain ⟨f, hf, hev⟩ := exists_sec_of_moveInv d hlev _ hG (by
    intro s ρ ν hs hρ hmv k _ _ _ y y' hfr
    have hM₂ : 0 < d.l₂.M := by have := d.l₂.three_le; omega
    have hmb : ((d.l₂.M : ℕ) : 𝓞 E) ∈ d.l₂.Mb := by
      refine (Ideal.mul_le_inf.trans inf_le_left : d.l₂.Mb * d.l₂.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) ≤ _) ?_
      rw [d.l₂.prod]; exact Ideal.mem_span_singleton_self _
    obtain ⟨g', hg'⟩ := s.inv d.l₂.M hM₂
    obtain ⟨σ, hσ⟩ := GlobalTheory.DatumInverseCharacter.exists_quot_equiv Dw hmb _ g' hg'
    rw [evR_sum_mul, evR_sum_mul]
    refine sum_values_eq d.nab₂ hnab Λ N hU hT hO a _ hP₂ (fun t q => d.eF (w t q))
      (fun t q => d.eF (w t fun b => σ.toEquiv.symm (q b))) 1 y _ _ _ _ (fun t => hval t k y)
      (fun t => GlobalTheory.ShortValMove.shortValAt_move GlobalTheory.firstFiveLaws.1 GlobalTheory.chartIndependence_unconditional E H Dw d.l₂ d.Xo₂
        d.c₂ d.nab₂ hnab k ρ.hom ν _ _ y y' hmv hfr σ.toEquiv hσ n a _ (hP₂ t) _ Λ 1 N _ (hval t k y')) fun q mo => ?_
    have e := hinv s ρ hs hρ σ.toEquiv hσ k y y' hfr.1 q mo
    simp only [map_mul d.eF] at e
    simp only [MvPolynomial.coeff_map]
    exact e)
  exact ⟨f, hf, fun k _ _ _ _ hk y y₂ ho => ⟨_, fun t => hval t k y₂, (hev k hk y y₂ ho).trans (evR_sum_mul _ _ _)⟩⟩
