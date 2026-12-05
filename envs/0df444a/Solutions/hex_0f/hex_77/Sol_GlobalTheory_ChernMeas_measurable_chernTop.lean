-- Prove2me | solution 1 for GlobalTheory.ChernMeas.measurable_chernTop
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:41:50.355631+00:00
-- url     : https://prove2.me/submissions/f0b9d993-9a4f-4d00-86bd-65b6588ec151

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_4d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableChernPolyTopDensity
import Theorems.hex_3b.hex_a9.Thm_GlobalTheory_ChernMeas_chernPoly_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.ChernMeas
theorem solution {n : ℕ} {ι : Type} {m : ι → ℕ} (R : MvPolynomial (ι × ℕ) ℝ) (G : V n → Mat m ℂ) :
    Measurable (fun v => chernTop R G v) := by
  let P : measPoly (V n) (Fin n × Fin n) :=
    aeval (fun x : ι × ℕ => (⟨_, chernPoly_mem (fun u => G u x.1) x.2⟩ : measPoly (V n) (Fin n × Fin n))) R
  have e (v : V n) : aeval (fun x : ι × ℕ => chernPoly (fun u => G u x.1) v x.2) R = P.1 v := by
    change _ = evalAt v P
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  simp only [chernTop, e, topCoeff]
  refine Measurable.const_mul (Complex.measurable_re.comp ?_) _
  exact Finset.measurable_sum _ fun w _ => (P.2 _).const_mul _
