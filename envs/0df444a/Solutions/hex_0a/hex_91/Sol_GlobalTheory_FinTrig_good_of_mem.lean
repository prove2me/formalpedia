-- Prove2me | solution 1 for GlobalTheory.FinTrig.good_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:31:30.001351+00:00
-- url     : https://prove2.me/submissions/40216964-d8a1-4143-992d-0fd11cbf9ac8

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_93.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntLevelSchwartzBruhatFiniteAdelicStatement
import Definitions.hex_5b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharSeparatesIntegralFiniteAdelesStatement
import Definitions.hex_d3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartz
import Theorems.hex_16.hex_5d.Thm_GlobalTheory_FinTrig_inv_level
import Theorems.hex_38.hex_14.Thm_GlobalTheory_FinTrig_lev_of_mul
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
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
theorem solution {Φ : (κ → AF F) → ℂ} (h : Φ ∈ schA F κ) : Good Φ := by
  induction h using Submodule.span_induction with
  | mem Φ hΦ =>
    obtain ⟨f, g, hg, rfl⟩ := hΦ
    obtain ⟨d, hd, hinv⟩ := inv_level g hg
    refine ⟨d, hd, tsupport g, hg.2, fun x hx => ?_, fun x x' h1 h2 => ?_⟩
    · simp only [pureA]
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    · simp only [pureA]
      have e1 : (fun i => InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1) =
          fun i => InfiniteAdeleRing.ringEquiv_mixedSpace F (x' i).1 := funext fun i => by rw [h1 i]
      have e2 : (fun i => (x i).2) = (fun i => (x' i).2) + fun i => (x i).2 - (x' i).2 := by
        funext i; simp
      rw [e1, e2, hinv _ _ h2]
  | zero => exact ⟨1, one_ne_zero, ∅, isCompact_empty, fun x _ => rfl, fun _ _ _ _ => rfl⟩
  | add Φ Ψ _ _ hΦ hΨ =>
    obtain ⟨d, hd, T, hT, h0, hi⟩ := hΦ
    obtain ⟨d', hd', T', hT', h0', hi'⟩ := hΨ
    refine ⟨d * d', mul_ne_zero hd hd', T ∪ T', hT.union hT', fun x hx => ?_, fun x x' h1 h2 => ?_⟩
    · simp only [Set.mem_union, not_or] at hx
      simp [h0 x hx.1, h0' x hx.2]
    · have h2' : Lev (d' * d) (fun i => (x i).2 - (x' i).2) := by rw [mul_comm]; exact h2
      simp only [Pi.add_apply]
      rw [hi x x' h1 (lev_of_mul hd' h2), hi' x x' h1 (lev_of_mul hd h2')]
  | smul a Φ _ hΦ =>
    obtain ⟨d, hd, T, hT, h0, hi⟩ := hΦ
    exact ⟨d, hd, T, hT, fun x hx => by simp [h0 x hx], fun x x' h1 h2 => by simp [hi x x' h1 h2]⟩
