-- Prove2me | solution 1 for GlobalTheory.CharFlag.lift_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:31:57.317296+00:00
-- url     : https://prove2.me/submissions/0d9fa070-2ba1-4d93-8e34-3f29b0a28a7a

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
namespace GlobalTheory.CharFlag
theorem _root_.solution (π : Representation k Γ V) (S : Submodule k V) (hS : Stab π S) {t : ℕ} (ψ : Fin t → Γ →* kˣ)
    (h : HasCharFlag (quotRep π S hS) ψ) :
    ∃ (R : ℕ) (W : Fin (R + 1 + 1) → Submodule k V) (rs : Fin t → Fin R), W 0 = ⊥ ∧ W (Fin.succ 0) = S ∧
      W (Fin.last (R + 1)) = ⊤ ∧ Monotone W ∧ (∀ g j x, x ∈ W j → π g x ∈ W j) ∧ Function.Injective rs ∧
      ∀ s, ∃ x ∈ W (rs s).succ.succ, x ∉ W (rs s).succ.castSucc ∧
        W (rs s).succ.succ = W (rs s).succ.castSucc ⊔ Submodule.span k {x} ∧
        ∀ g, π g x - ((ψ s g : kˣ) : k) • x ∈ W (rs s).succ.castSucc := by
  obtain ⟨R, W, rs, h0, h1, hm, hst, hinj, hstep⟩ := h
  refine ⟨R, Fin.cons ⊥ fun j => (W j).comap S.mkQ, rs, rfl, ?_, ?_, ?_, ?_, hinj, fun s => ?_⟩
  · rw [Fin.cons_succ, h0, Submodule.comap_bot, Submodule.ker_mkQ]
  · rw [← Fin.succ_last, Fin.cons_succ, h1, Submodule.comap_top]
  · intro i j hij
    induction i using Fin.cases with
    | zero => exact bot_le
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
      | succ j => exact Submodule.comap_mono (hm (Fin.succ_le_succ_iff.1 hij))
  · intro g j x hx
    induction j using Fin.cases with
    | zero =>
      have hx0 : x = 0 := hx
      rw [hx0, map_zero]
      exact Submodule.zero_mem _
    | succ j => exact hst g j (S.mkQ x) hx
  · obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hstep s
    obtain ⟨x, rfl⟩ := S.mkQ_surjective y
    rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    refine ⟨x, hy1, hy2, le_antisymm (fun z hz => ?_) (sup_le (Submodule.comap_mono
      (hm (Fin.castSucc_lt_succ).le)) ((Submodule.span_singleton_le_iff_mem _ _).2 hy1)), fun g => ?_⟩
    · rw [Submodule.mem_comap, hy3] at hz
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hz
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      refine Submodule.mem_sup.2 ⟨z - c • x, ?_, c • x,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x), sub_add_cancel _ _⟩
      rw [Submodule.mem_comap, map_sub, map_smul, ← hab, add_sub_cancel_right]
      exact ha
    · rw [Submodule.mem_comap, map_sub, map_smul]
      exact hy4 g
end GlobalTheory.CharFlag
