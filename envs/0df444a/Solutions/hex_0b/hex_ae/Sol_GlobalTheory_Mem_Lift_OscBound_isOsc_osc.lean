-- Prove2me | solution 1 for GlobalTheory.Mem.Lift.OscBound.isOsc_osc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:45:30.626121+00:00
-- url     : https://prove2.me/submissions/9f9fe7a7-f173-47a3-bd49-23793543fe8e

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_bb.hex_8c.Thm_GlobalTheory_RealWeil_Osc_good_of_sm
import Theorems.hex_c1.hex_77.Thm_GlobalTheory_RealWeil_Osc_intw_add
import Theorems.hex_68.hex_95.Thm_GlobalTheory_RealWeil_Osc_intw_comm
import Theorems.hex_9c.hex_05.Thm_GlobalTheory_RealWeil_Osc_intw_smul
import Theorems.hex_9c.hex_d6.Thm_GlobalTheory_RealWeil_Osc_norm_osc
import Theorems.hex_25.hex_84.Thm_GlobalTheory_RealWeil_Osc_osc_heis
import Theorems.hex_a4.hex_78.Thm_GlobalTheory_RealWeil_Osc_osc_mul
import Theorems.hex_04.hex_2d.Thm_GlobalTheory_RealWeil_Osc_osc_one
import Theorems.hex_8c.hex_2d.Thm_GlobalTheory_RealWeil_Osc_proj_comm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_RealWeil_Osc_sm_osc
import Theorems.hex_26.hex_a5.Thm_GlobalTheory_RealWeil_Osc_vacOp_apply
import Theorems.hex_89.hex_59.Thm_GlobalTheory_RealWeil_Osc_vacOp_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Lift GlobalTheory.Mem.Lift.OscBound
open GlobalTheory.RealWeil.Osc GlobalTheory.RealWeil.UnitaryOsc
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B} {G : Type} [Group G] {k : G →* (V →L[ℝ] V)} {c : G → ℂ}
namespace GlobalTheory.Mem.Lift.OscBound
theorem _root_.solution (hJ : ∀ x, J (J x) = -x) (h : IsHeis (omJ J) ρ)
    (hk : ∀ g x y, omJ J (k g x) (k g y) = omJ J x y) (hc : c 1 = 1) (hl : ∀ g, star (c g) * c g * lam (k g) = 1)
    (hm : ∀ g g', c g * c g' * mu J (k (g * g')) (k g) = c (g * g') * lam (k (g * g'))) :
    IsOsc ρ (fun g v => k g v) (osc h hk c) := by
  refine ⟨fun g f f' hf hf' => ?_, fun g a f _ => intw_smul a f, fun g f hf => sm_osc hJ h hk g hf,
    fun f hf => osc_one hJ h hk hc hf, fun g g' f hf => osc_mul hJ h hk hl hm g g' hf,
    fun g v f hf => osc_heis hJ h hk g v hf, fun g A hA f hf => ?_,
    fun H _ _ _ Φ hΦ g f hf => norm_osc hJ h hk hl Φ hΦ g hf⟩
  · exact intw_add (h.twist (k g) (hk g)) (vacOp_proj hJ h hk g) (good_of_sm hJ h hf) (good_of_sm hJ h hf')
  · refine intw_comm (h.twist (k g) (hk g)) (vacOp_proj hJ h hk g) (good_of_sm hJ h hf) A hA (fun v => hA _)
      fun x => ?_
    rw [vacOp_apply, vacOp_apply, map_smul, proj_comm (h.twist (k g) (hk g)) A (fun v => hA _), proj_comm h A hA]
end GlobalTheory.Mem.Lift.OscBound
