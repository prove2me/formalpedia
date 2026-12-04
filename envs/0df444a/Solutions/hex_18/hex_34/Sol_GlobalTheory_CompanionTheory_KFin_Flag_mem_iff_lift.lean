-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Flag.mem_iff_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:14:32.788404+00:00
-- url     : https://prove2.me/submissions/13a373e9-2d7b-4078-9683-0b4bbf30421f

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
import Theorems.hex_8a.hex_9d.Thm_GlobalTheory_CompanionTheory_KFin_Flag_mem_iff_of_hyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}
namespace GlobalTheory.CompanionTheory.KFin.Flag
theorem _root_.solution (H : IsHerm c h) {a b : V} (hyp : IsHyp h a b) {L L₂ : Submodule 𝔬 V}
    (hE : IsEvenInt c 𝔬 h L) (hE₂ : IsEvenInt c 𝔬 h L₂) (ha : a ∈ L) (hb : b ∈ L)
    (ha₂ : a ∈ L₂) (hb₂ : b ∈ L₂) (q : V ≃ₗ[R] V) (hq : ∀ s t, h (q s) (q t) = h s t)
    (hqa : q a = a) (hqb : q b = b)
    (hp : ∀ m : perp H a b, (m : V) ∈ L ↔ q m ∈ L₂) (z : V) : z ∈ L ↔ q z ∈ L₂ := by
  have e1 : h a (q z) = h a z := by
    conv_lhs => rw [← hqa]
    exact hq _ _
  have e2 : h b (q z) = h b z := by
    conv_lhs => rw [← hqb]
    exact hq _ _
  have e3 : projV H a b (q z) = q (projV H a b z) := by
    rw [projV_apply, projV_apply, e1, e2, map_sub, map_sub, map_smul, map_smul, hqa, hqb]
  rw [mem_iff_of_hyp H hE ha hb, mem_iff_of_hyp H hE₂ ha₂ hb₂, e1, e2, e3,
    hp ⟨_, projV_mem H hyp z⟩]
end GlobalTheory.CompanionTheory.KFin.Flag
