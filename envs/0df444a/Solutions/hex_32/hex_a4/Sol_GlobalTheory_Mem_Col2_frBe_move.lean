-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.frBe_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:01:44.020376+00:00
-- url     : https://prove2.me/submissions/d32240c4-93e9-481b-bec8-ed47e38ba318

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_cd.hex_3c.Thm_GlobalTheory_TopStep_redV_redGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} (γ f : Sp E n ≃ₗ[E] Sp E n) (c : GLint E n P) (x : Sp E n) :
    frBe P (γ * f * (c⁻¹).1) x = (redGL n P c).1.mulVec (frBe P f (γ.symm x)) := by
  have e : (γ * f * (c⁻¹).1).symm x = c.1 (f.symm (γ.symm x)) := rfl
  by_cases hx : f.symm (γ.symm x) ∈ stdAt E n P
  · rw [frBe, frBe, e, if_pos hx, if_pos (glint_mem c hx), redV_redGL c hx]
  · rw [frBe_off f hx, frBe_off, Matrix.mulVec_zero]
    rw [e, c.2]
    exact hx
end GlobalTheory.Mem.Col2
