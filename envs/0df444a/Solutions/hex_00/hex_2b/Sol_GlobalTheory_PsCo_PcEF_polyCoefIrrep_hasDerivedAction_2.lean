-- Prove2me | solution 2 for GlobalTheory.PsCo.PcEF.polyCoefIrrep_hasDerivedAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:10:06.802483+00:00
-- url     : https://prove2.me/submissions/77b2198f-119f-4e3d-8345-34610c20dcfa

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_2f.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_URepCompRed
import Definitions.hex_d3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyCoefIrrepHasDerivedAction
import Theorems.hex_8c.hex_38.Thm_P2M_GlobalTheory_PsCo_PcEF_PolynomialCoefficientDerivedAction_d__of_wt_97cb2731a3b7
import Theorems.hex_e6.hex_d9.Thm_GlobalTheory_PsCo_PcEF_PolynomialCoefficientDerivedAction_hw
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e9.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_HW_derivExists
import Theorems.hex_f8.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uRepHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
namespace GlobalTheory.PsCo.PcEF
theorem _root_.solution : ToKType := by
  intro n ε γ W _ _ _ T hT _
  obtain ⟨-, hU, hK⟩ := hT
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  obtain ⟨τ, hτc, hτ⟩ := uRepHom n ε W T hU
  obtain ⟨dτ, hder⟩ := derivExists n ε W τ hτc
  have hσ : ∀ g : KG ε, T (toMK g) = ((τ g : unitary (W →L[ℂ] W)) : W →L[ℂ] W) := fun g => (hτ g).symm
  obtain ⟨v0, -, hv0, hwt0⟩ := hK.2.2.2.1
  have hn : ‖v0‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  set w : W := ((‖v0‖⁻¹ : ℝ) : ℂ) • v0 with hwdef
  have hwn : ‖w‖ = 1 := by
    rw [hwdef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
  have hwt : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) T γ w := by
    intro θ hθ
    rw [hwdef, map_smul, hwt0 θ hθ, smul_comm]
  refine ⟨KType.mk (V := W) τ hτc ?_ dτ hder w hwn
    (fun a => PolynomialCoefficientDerivedAction.dτ_of_wt τ dτ hder T hσ hwt a)
    (fun a b hab he => PolynomialCoefficientDerivedAction.hw τ dτ hder T hσ hK.2.2.2.2 hwt a b hab he), fun k => ?_⟩
  · intro S hS
    refine hK.2.2.1 S le_top (fun g hg v hv => ?_)
    have h := hS (torepK ε hg) v hv
    rw [← hσ] at h
    exact h
  · show LinearMap.trace ℂ W ((((τ k : unitary (W →L[ℂ] W)) : W →L[ℂ] W)) : W →ₗ[ℂ] W) = trK T (toMK k)
    rw [← hσ]
    rfl
end GlobalTheory.PsCo.PcEF
