-- Prove2me | solution 1 for GlobalTheory.KernelContRep.ext_ae_eq_on_fund
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:09:00.298513+00:00
-- url     : https://prove2.me/submissions/2ca2c931-37a5-4a2c-9341-0c1f61cb9086

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_f8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightConvolutionOperatorAeEqIntegralAdelic
import Definitions.hex_55.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnfoldKernel
import Definitions.hex_ab.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicKernelConvergencePropertiesStatement
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsContRepKernelIntegralCompactSupport
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_80.hex_16.Thm_GlobalTheory_AdelicUnfold_measurePreserving_left
import Theorems.hex_1c.hex_3f.Thm_GlobalTheory_RatDiscrete_countable_GFset
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.KernelContRep
namespace GlobalTheory.KernelContRep
theorem _root_.solution (B : RowsAut) (y : B.I.L2 B.μf B.fund) :
    B.I.ext y =ᵐ[(B.I.muA B.μf).restrict B.fund] (y : B.I.GA → ℂ) := by
  have h2 : ∀ᵐ z ∂(B.I.muA B.μf), ∀ γ ∈ B.I.GFset, γ ≠ 1 →
      γ * z ∉ (fun y => γ * y) '' B.fund ∩ B.fund := by
    refine (ae_ball_iff (GlobalTheory.RatDiscrete.countable_GFset B.I)).2 fun γ hγ => ?_
    by_cases h1 : γ = 1
    · exact Filter.Eventually.of_forall fun z h => absurd h1 h
    · filter_upwards [(GlobalTheory.AdelicUnfold.measurePreserving_left B.I B.μf γ).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.1 (B.fund_spec.2.2 γ hγ h1))] with z hz _
      exact hz
  filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem B.fund_spec.1] with z hz hzf
  have h := B.fund_spec.2.1 z
  have e : B.I.rep B.fund z = h.choose * z := by
    unfold AutInst.rep; exact dif_pos h
  have e1 : h.choose = 1 := by
    by_contra hne
    exact hz _ h.choose_spec.1 hne ⟨⟨z, hzf, rfl⟩, h.choose_spec.2⟩
  show (y : B.I.GA → ℂ) (B.I.rep B.fund z) = _
  rw [e, e1, one_mul]
end GlobalTheory.KernelContRep
