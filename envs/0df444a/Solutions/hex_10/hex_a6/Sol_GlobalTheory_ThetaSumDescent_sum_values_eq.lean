-- Prove2me | solution 1 for GlobalTheory.ThetaSumDescent.sum_values_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:03:24.627677+00:00
-- url     : https://prove2.me/submissions/032cc958-c216-4631-afa0-84d5d2bd1e55

import Mathlib
import Definitions.hex_c8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSectionOneClassSeriesDescends
import Definitions.hex_c2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueLinearInPolynomial
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Theorems.hex_8c.hex_13.Thm_GlobalTheory_Frames_frMapUniq_refl
import Theorems.hex_7b.hex_48.Thm_GlobalTheory_ShortValue_finite_levelQuotient
import Theorems.hex_86.hex_cd.Thm_GlobalTheory_ShortValueLinear_isHomogeneous_of_rowDeg
import Theorems.hex_9e.hex_f3.Thm_GlobalTheory_ThetaSumDescent_formula_eq
import Theorems.hex_75.hex_18.Thm_GlobalTheory_chartIndependence_unconditional
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_6a.hex_60.Thm_GlobalTheory_shortThetaValue_existsUnique_natural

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
theorem solution [StarRing (𝓞 E)] (nab : NabV Xo c) (hnab : IsNab Xo c nab) (Λ : GenLat E n) (N : ℕ)
    (hU : Λ.Unimod) (hT : Λ.TrivAt l.M) (hO : Λ.LevOK N l.M) (a : (E →+* ℂ) × ℕ → ℕ) {T : Type} [Fintype T]
    (P : T → MvPolynomial (LtN Dw n) c.F)
    (hP : ∀ t, P t ∈ HHa Dw.mult n c.F ComplexEmbedding.conjugate (InPsi H) (fun τ i => a (τ, i)))
    (w w' : T → (Fin n → LevQ Dw l) → c.F) (β : c.F) {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S)
    (x x' v v' : T → S) (hv : ∀ t, ShortValAt Xo c nab (w t) Λ β N (P t) y (v t))
    (hv' : ∀ t, ShortValAt Xo c nab (w' t) Λ β N (P t) y (v' t))
    (h : ∀ q mo, ∑ t, x' t * algebraMap c.F S (w' t q * (P t).coeff mo) =
      ∑ t, x t * algebraMap c.F S (w t q * (P t).coeff mo)) :
    ∑ t, x' t * v' t = ∑ t, x t * v t := by
  classical
  rcases isEmpty_or_nonempty T with hT0 | ⟨⟨t₀⟩⟩
  · simp
  haveI := ShortValue.finite_levelQuotient Dw l
  haveI := Fintype.ofFinite (Fin n → LevQ Dw l)
  obtain ⟨S', _, _, φ, y', z, tp, F, hf, hm, hz, hg, ht, hF, -⟩ := hv t₀
  have hid : (AlgHom.id c.F S').toRingHom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.of_bijective Function.bijective_id
  have hu := fun t w₀ v₀ hv₀ =>
    ((shortThetaValue_existsUnique_natural GlobalTheory.firstFiveLaws.1 GlobalTheory.chartIndependence_unconditional E H Dw l Xo c nab hnab
      n Λ N hU hT hO a (P t) (hP t) w₀ β).2 S S' φ y y' hm v₀ _ hv₀
      ⟨S', _, _, AlgHom.id c.F S', y', z, tp, F, hid, Frames.frMapUniq_refl y', hz, hg, ht, hF, rfl⟩).trans
      (formula_eq _ _ w₀ _ _ (P t) (ShortValueLinear.isHomogeneous_of_rowDeg (hP t).2.2)
        (Finset.univ.biUnion fun t => (P t).support) (Finset.subset_biUnion_of_mem (fun t => (P t).support) (Finset.mem_univ t)))
  apply hf.injective
  change φ _ = φ _
  simp only [map_sum, map_mul φ, hu _ _ _ (hv _), hu _ _ _ (hv' _), Finset.mul_sum _ _ (φ _)]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset T))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset T))]
  refine Finset.sum_congr rfl fun mo _ => ?_
  have e := congrArg φ (h q mo)
  simp only [map_sum, map_mul φ, φ.commutes] at e
  simp only [← _root_.mul_assoc (φ _), ← Finset.sum_mul, e]
