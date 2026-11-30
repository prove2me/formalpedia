-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_proof_e6670fcd22f9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:27:35.613379+00:00
-- url     : https://prove2.me/submissions/d9b82140-d957-4ae7-a3bc-d9d8ea2c9c0d

import Mathlib
import Definitions.hex_5c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ComplexFibreIdealBot
import Definitions.hex_de.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Characterised
import Definitions.hex_53.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsIncIdealNeBotDim
import Definitions.hex_fb.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PSpecFirstMemIncIdeal
import Definitions.hex_bb.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_AevalGenericIdealIff
import Definitions.hex_93.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PGenericFibreIdeal
import Definitions.hex_0e.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PComplexFibreCycle
import Theorems.hex_42.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_complexFibreIdeal_eq_map_5d0f6ada62a8
import Theorems.hex_ad.hex_28.Thm_P2M_GroundTheory_Heights__Heights_ComplexFibreCycle_specFirst_eq_zero_iff_daad34c39e31
import Theorems.hex_be.hex_53.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExtend_proof_14040d77a0cf
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_IsMultiHomog_specFirst_e9679426b5b5
import Theorems.hex_78.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_ComplexChowFormToChowForm_proof_775875bd000c
import Theorems.hex_8a.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreIdeal_proof_d302268479b9
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964
import Theorems.hex_49.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_SpecFirstMemIncIdeal_proof_7bce0fa7429b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar)
open ComplexFibreCycle
namespace GroundTheory.Heights₂.Heights
namespace ComplexFibreCycle
theorem _root_.solution (hBC : ChowFormBaseChange.Statement) (hNe : SpecFirstNe.Statement)
    (hBot : IncIdealNeBotDim.Statement) (hDim : ConeDimOfChowForm.Statement) :
    ComplexFibreCycle.Statement := by
  intro n e δ P f hP hf
  obtain ⟨c, hc, f₀, rfl, hf₀⟩ := ObjectsChow.ComplexChowFormToChowForm.proof n e δ P f hP hf
  have hI := (ObjectsChow.GenericFibreIdeal.proof n (e + 1) P hP).1
  have key := hBC ℚ n (e + 1) (ObjectsChow.genericIdeal P) f₀ (Rat.castHom ℂ) hI hf₀
  rw [← complexFibreIdeal_eq_map] at key
  obtain ⟨hprime, c', hc', g, hg, hfeq⟩ := key
  have hCne : ∀ {k : ℕ} (a : ℂ), a ≠ 0 → (C a : MvPolynomial (Fin k × Fin n) ℂ) ≠ 0 :=
    fun a ha => by rwa [Ne, C_eq_zero]
  refine ⟨hprime, ?_, fun u => ?_⟩
  · unfold IsChowFormCycle
    exact ⟨c * c', mul_ne_zero hc hc', g, hg, by rw [hfeq, ← mul_assoc, ← C_mul]⟩
  · have hsC : ∀ a : ℂ, IndefiniteRowSideFullHecke.ArithBezout.specFirst (e := e) u (C a) = C a := by
      intro a
      simp [IndefiniteRowSideFullHecke.ArithBezout.specFirst]
    rw [hfeq, map_mul, map_mul, hsC, hsC, map_prod]
    simp only [map_pow]
    constructor
    · intro h W hW hu
      apply h
      rw [Finset.prod_eq_zero hW, mul_zero, mul_zero]
      rw [(specFirst_eq_zero_iff hNe hBot hDim (hprime W hW) (hg W hW) u).mpr hu,
        zero_pow (Finsupp.mem_support_iff.mp hW)]
    · intro h
      refine mul_ne_zero (hCne c hc) (mul_ne_zero (hCne c' hc')
        (Finset.prod_ne_zero_iff.mpr fun W hW => pow_ne_zero _ ?_))
      rw [Ne, specFirst_eq_zero_iff hNe hBot hDim (hprime W hW) (hg W hW) u]
      exact h W hW
end ComplexFibreCycle
end GroundTheory.Heights₂.Heights
