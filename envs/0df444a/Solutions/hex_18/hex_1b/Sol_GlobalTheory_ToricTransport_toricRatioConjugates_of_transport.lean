-- Prove2me | solution 1 for GlobalTheory.ToricTransport.toricRatioConjugates_of_transport
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:21:57.907598+00:00
-- url     : https://prove2.me/submissions/fe3959c1-d7c2-4dd6-9e76-2e20849f64d0

import Mathlib
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Definitions.hex_7a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTransport
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_bf.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEntireLatticeSumOfHeckeLContinuation
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactors
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_de.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricRatioConjugatesOfTransport
import Theorems.hex_a5.hex_b8.Thm_GlobalTheory_CMVal_PicFin_finite_picO
import Theorems.hex_ad.hex_78.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticeNormTransport_lamF_ne_zero
import Theorems.hex_6d.hex_a6.Thm_GlobalTheory_ToricTransport_condQ_ne_bot
import Theorems.hex_4b.hex_38.Thm_GlobalTheory_ToricTransport_conjChar_one
import Theorems.hex_73.hex_d6.Thm_GlobalTheory_ToricTransport_coordIn_div
import Theorems.hex_d0.hex_e0.Thm_GlobalTheory_ToricTransport_exists_toricSum_ne_zero
import Theorems.hex_f6.hex_b5.Thm_GlobalTheory_ToricTransport_exists_twistedSum
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_ToricTransport_isTwistedSum_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeGal
open GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols (IsTwistedSum IsSymbol conjChar classOf ToricRatioConjugates)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt IsConjChar lamF upIdele)
open GlobalTheory GlobalTheory.ToricTransport
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
theorem solution (hT : TwistedTransport) : ToricRatioConjugates := by
  intro E _ _ _ K _ _ _ d δ ι I _ φ s κ 𝔣 Q χ hU hK hd hδ hφ hι hs hκ hb hQ hχ
  obtain ⟨Ω₀, hΩ₀, halg, hconj⟩ := hT K d δ ι hK hd hδ
  obtain ⟨T₀, hT₀, h0⟩ := exists_toricSum_ne_zero hU hφ hs hb hχ
  choose T hTw using exists_twistedSum hU hφ hs hb hχ Q
  have hD : IsDatum ι φ s κ 𝔣 Q χ := ⟨hU, hφ, hι, hs, hκ, hb, hQ, hχ⟩
  have hD₀ : IsDatum ι φ s κ 𝔣 ∅ χ := ⟨hU, hφ, hι, hs, hκ, hb, fun _ h => absurd h (Finset.notMem_empty _), hχ⟩
  have hT₀' := (isTwistedSum_one T₀).2 hT₀
  have e : condQ 𝔣 ∅ = 𝔣 := by simp [condQ]
  refine ⟨T₀, T, e ▸ hT₀, h0, hTw, fun ψ => ?_, fun Ω _ _ _ j art hj ha g σ t hgE hgl hσ ht ψ => ⟨?_, ?_⟩⟩
  · rw [← coordIn_div E hd hs κ hΩ₀, div_eq_mul_inv]
    exact (halg E I φ s κ 𝔣 Q χ hD ψ _ (hTw ψ)).mul (halg E I φ s κ 𝔣 ∅ χ hD₀ 1 _ hT₀').inv
  · obtain ⟨Ω₁, hΩ₁, h⟩ := hconj Ω j art hj ha g σ t hσ ht
    have hw : IsConjWt φ g κ κ := fun i i' hi => by
      have : φ i = φ i' := RingHom.ext fun x => (hgE i x).symm.trans (hi x)
      rw [(hφ (φ i)).unique (Or.inl rfl) (Or.inl this)]
    have hc : IsConjChar φ s κ g χ χ := ⟨fun y => (hgl y).symm, hχ.2.2.1⟩
    have h1 := h E I φ s κ 𝔣 Q χ hD κ χ hw hc ψ _ _ (hTw ψ) (hTw _)
    have h2 := h E I φ s κ 𝔣 ∅ χ hD₀ κ χ hw hc 1 T₀ T₀ hT₀' (by rw [conjChar_one]; exact hT₀')
    have hl := GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.lamF_ne_zero s χ (upIdele K E t)
    have hm : ((modF t : ℝ) : ℂ) ≠ 0 := by
      have := GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.lamF_ne_zero 1 (1 : HChar K) t
      rw [lamF, pow_one] at this
      exact right_ne_zero_of_mul this
    rw [← coordIn_div E hd hs κ hΩ₀, map_div₀, h1, h2, coordIn_div E hd hs κ hΩ₁, conjChar_one]
    simp only [MonoidHom.one_apply, Units.val_one, mul_one]
    have := (conjChar g ψ (classOf K (condQ 𝔣 Q) t)).ne_zero
    field_simp
  · have := PicFin.finite_picO E _ (condQ_ne_bot hb Q)
    exact (conjChar g ψ).isOfFinOrder (isOfFinOrder_of_finite _)
