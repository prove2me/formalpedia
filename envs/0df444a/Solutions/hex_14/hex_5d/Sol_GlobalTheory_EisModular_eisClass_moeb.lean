-- Prove2me | solution 1 for GlobalTheory.EisModular.eisClass_moeb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T10:39:25.334757+00:00
-- url     : https://prove2.me/submissions/d4d3a6bb-78c5-48a5-bf52-90a419951483

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDualIffLatM
import Theorems.hex_4f.hex_36.Thm_GlobalTheory_EisModular_clsEquiv_mk
import Theorems.hex_8a.hex_38.Thm_GlobalTheory_EisModular_eisTerm_moeb
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a8.hex_14.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_eisClass_mk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open scoped nonZeroDivisors
open NumberField Complex GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.RealMult GlobalTheory.LatJet
open GlobalTheory GlobalTheory.EisModular
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.EisModular
theorem _root_.solution [IsTotallyReal F] {𝔞 𝔟 : Frac F} {a b c d : F} (h : InModularGroup 𝔞 𝔟 a b c d)
    {z : Emb F → ℂ} (hz : z ∈ halfSpace F) {k : ℕ} (hk : Even k) (σ : ℂ) (x : Quotient (latRel 𝔞 𝔟)) :
    eisClass 𝔞 𝔟 k σ (moeb a b c d z) x =
      (∏ τ, den c d z τ) ^ k * ((‖∏ τ, den c d z τ‖ : ℝ) : ℂ) ^ (2 * σ) * eisClass 𝔞 𝔟 k σ z (clsEquiv h x) := by
  induction x using Quotient.inductionOn with
  | h p =>
    rw [clsEquiv_mk, eisClass_mk _ _ hk, eisClass_mk _ _ hk, latEquiv_apply]
    exact eisTerm_moeb h.1 hz k σ p.1
end GlobalTheory.EisModular
