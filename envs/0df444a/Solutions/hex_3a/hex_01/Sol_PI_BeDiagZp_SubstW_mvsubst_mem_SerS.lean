-- Prove2me | solution 1 for PI.BeDiagZp.SubstW.mvsubst_mem_SerS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:33:57.874264+00:00
-- url     : https://prove2.me/submissions/75e5f446-a5c9-4555-8acd-113fb57fd87a

import Definitions.hex_61.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_SubstOps
import Definitions.hex_3f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_PowerSeriesDiagonalLinear
import Theorems.hex_e3.hex_2c.Thm_PI_BeDiagZp_SubstW_constantCoeff_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.BeDiagZp PI.BeDiagZp.SubstW
namespace PI.BeDiagZp.SubstW
theorem _root_.solution {K : Type*} [CommRing K] (S : Subring K) {σ τ : Type*} [Finite σ]
    {a : σ → MvPowerSeries τ K} {f : MvPowerSeries σ K}
    (ha0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (ha : ∀ i, a i ∈ SerS S τ) (hf : f ∈ SerS S σ) : MvPowerSeries.subst a f ∈ SerS S τ := by
  choose b hb using ha
  obtain ⟨g, rfl⟩ := hf
  have hb0 : ∀ i, MvPowerSeries.constantCoeff (b i) = 0 := by
    intro i
    exact constantCoeff_lift S (b i) (c := 0) (by rw [hb i, ha0 i]; rfl)
  have hsub : MvPowerSeries.HasSubst b := MvPowerSeries.hasSubst_of_constantCoeff_zero hb0
  refine ⟨MvPowerSeries.subst b g, ?_⟩
  rw [MvPowerSeries.map_subst hsub]
  congr 1
  funext i
  exact hb i
end PI.BeDiagZp.SubstW
