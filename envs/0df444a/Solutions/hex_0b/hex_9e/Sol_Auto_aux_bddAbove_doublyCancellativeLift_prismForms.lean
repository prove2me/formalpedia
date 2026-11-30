-- Prove2me | solution 1 for Auto.aux_bddAbove_doublyCancellativeLift_prismForms
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:55.134531+00:00
-- url     : https://prove2.me/submissions/61c70060-d3ce-451f-883a-e72809bf72ed

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_bb.hex_fa.Thm_Auto_prismBLInequality
public import Theorems.hex_e2.hex_fb.Thm_Auto_doublyCancellativeLift_memW0

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n J : ℕ) (hn : 1 ≤ n) (hJ : 1 ≤ J)
    (rho : Fin J → KKernel (n - 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j)) :
    BddAbove (Set.range (fun G : NormalizedFunctionTuple n =>
      |prismBrascampLiebForm n n hn le_rfl
        (doublyCancellativeLift n J hn rho phi) (fun i x => G.1 i x)|)) := by
  classical
  let K := doublyCancellativeLift n J hn rho phi
  have hK : MemW0 K := by
    dsimp [K]
    exact doublyCancellativeLift_memW0 n J hn hJ rho phi hrho hphi
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector n)) :=
    isAddHaarMeasure_volume_pi (Fin n)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector n × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hKtop : eLpNorm K 1 volume ≠ ∞ :=
    (memLp_one_iff_integrable.mpr
      (aux_memW0_integrable_of_addHaar hK)).eLpNorm_ne_top
  refine ⟨(eLpNorm K 1 volume).toReal, ?_⟩
  rintro _ ⟨G, rfl⟩
  have hprism := prismBLInequality n n hn le_rfl K hK G.1 G.2
  have hreal : ‖prismBrascampLiebForm n n hn le_rfl K
      (fun i x => G.1 i x)‖ ≤ (eLpNorm K 1 volume).toReal := by
    simpa using ENNReal.toReal_mono hKtop hprism
  simpa only [Real.norm_eq_abs] using hreal
end Auto
