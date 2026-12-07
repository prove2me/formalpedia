-- Prove2me | solution 1 for GlobalTheory.T.mem_compactPart_centralizer_iff_torus_integral_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:19:15.091415+00:00
-- url     : https://prove2.me/submissions/096cef29-1f07-44d2-986a-75e0b2145ad9

import Mathlib
import Definitions.hex_41.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartCentralizerIffTorusIntegralUnits
import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_10.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartCentralizerIffTorusIntegralUnitsStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_cc.hex_7f.Thm_GlobalTheory_KapOrb_CptInt_mem_cptPart_iff_torusOf_mem_intUnits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat GlobalTheory.KapOrb
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), ¬ IsSplitAt w → ∀ (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E), Bridge w K e → ∀ (B : GlobalTheory.UnitLemma.InvAlg K) (Q : (w.adicCompletion E)[X]) (u x : B.A) (n : ℕ) (γ : GLw n w) (hγ : γ ∈ UL n w) (ψ : B.A ≃+ (Fin n → w.adicCompletion E)), Fits w e B Q u → IsModelMap w e B u x γ ψ → ∀ h ∈ twCent (MonoidHom.id (UL n w)) ⟨γ, hγ⟩, (h ∈ cptPart (twCent (MonoidHom.id (UL n w)) ⟨γ, hγ⟩) ↔ torusOf w B ψ h.1 ∈ GlobalTheory.UnitLemma.intUnits K.O B.A) := by
  first | exact @GlobalTheory.KapOrb.CptInt.mem_cptPart_iff_torusOf_mem_intUnits | exact GlobalTheory.KapOrb.CptInt.mem_cptPart_iff_torusOf_mem_intUnits | (intros; apply GlobalTheory.KapOrb.CptInt.mem_cptPart_iff_torusOf_mem_intUnits <;> assumption)
end _root_.GlobalTheory.T
