-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSZeta.integrableOn_band_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:14:20.152901+00:00
-- url     : https://prove2.me/submissions/f3ddfba4-d10c-41e1-863c-10631d9fb9ed

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_96.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerZetaIntegralBoundaryRelation
import Theorems.hex_9d.hex_9c.Thm_GlobalTheory_CompanionTheory_RSZeta_Dt_pos
import Theorems.hex_4b.hex_3c.Thm_GlobalTheory_CompanionTheory_RSZeta_measurable_w
import Theorems.hex_e5.hex_7b.Thm_GlobalTheory_CompanionTheory_RSZeta_norm_cdet
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta
namespace GlobalTheory.CompanionTheory.RSZeta
theorem _root_.solution {μ : Measure G2} {𝓕 : Set G2} {mK : Measure KA} {𝓓 : Set Jd}
    {H : G2 → ℂ} (c : HeckeCharacter ℚ) (hS : Set0 μ 𝓕 mK 𝓓) (hH : Aut H) (s : ℂ)
    (hmb : MeasurableSet band) :
    IntegrableOn (fun g => H g * cdet c g * ((Dt g : ℝ) : ℂ) ^ s) (𝓕 ∩ band) μ := by
  obtain ⟨C, hC⟩ := hH.bdd
  have hmF : MeasurableSet (𝓕 ∩ band) := hS.meas.inter hmb
  refine Measure.integrableOn_of_bounded (M := C * (2 : ℝ) ^ |s.re|) hS.vol.ne
    (measurable_w hH c s).aestronglyMeasurable ?_
  refine (ae_restrict_iff' hmF).2 (Eventually.of_forall fun g hg => ?_)
  obtain ⟨h1, h2⟩ := hg.2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hp : (Dt g) ^ s.re ≤ (2 : ℝ) ^ |s.re| :=
    (Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self _)).trans
      (Real.rpow_le_rpow (Dt_pos g).le h2.le (abs_nonneg _))
  rw [norm_mul, norm_mul, norm_cdet, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos (Dt_pos g)]
  exact mul_le_mul (hC g) hp (Real.rpow_nonneg (Dt_pos g).le _) hC0
end GlobalTheory.CompanionTheory.RSZeta
