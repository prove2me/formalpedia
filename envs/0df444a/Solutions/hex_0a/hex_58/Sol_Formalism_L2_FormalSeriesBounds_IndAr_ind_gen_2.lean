-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.IndAr.ind_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:48:46.148825+00:00
-- url     : https://prove2.me/submissions/acabd45e-908b-4859-b5f2-9dccd226ebc5

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_94.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_IndAr_valuation_nonneg_of_zero
import Theorems.hex_3b.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_IndAr_v_inv
import Theorems.hex_5a.hex_6f.Thm_Formalism_L2_FormalSeriesBounds_IndAr_exists_ge_of_mm_fin
import Theorems.hex_fc.hex_71.Thm_Formalism_L2_FormalSeriesBounds_IndAr_tendsto_pow_lk
import Theorems.hex_a6.hex_96.Thm_Formalism_L2_FormalSeriesBounds_IndAr_units_of_sep
import Theorems.hex_15.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_IndAr_entry_cg
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_f4.hex_82.Thm_Formalism_L2_FormalSeriesBounds_InL_zero
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C} {O : Type} [CommRing O] {d : ℕ} [NeZero d]
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution (em : ZMod d → O →+* C) (hint : ∀ a x, V.Ge 0 (em a x))
    (hfr : ∀ a x, V.MM (em (a + 1) x - em a x ^ V.l))
    (hsp : ∀ a a' : ZMod d, a ≠ a' → ∃ x, V.v (em a x - em a' x) = 0)
    (N : Type) (ty : N → ZMod d) (M : Set (ℕ → N → C))
    (h1 : 1 ∈ M) (hadd : ∀ m m', m ∈ M → m' ∈ M → m + m' ∈ M) (hneg : ∀ m, m ∈ M → -m ∈ M)
    (hmul : ∀ m m', m ∈ M → m' ∈ M → m * m' ∈ M)
    (hteich : ∀ c : C, V.Ge 0 c → (fun s (_ : N) => c ^ (V.l ^ s)) ∈ M)
    (hact : ∀ α : O, (fun (_ : ℕ) n => em (ty n) α) ∈ M)
    (hlim : ∀ (m : ℕ → ℕ → N → C) (m' : ℕ → N → C), (∀ k, m k ∈ M) → VLim V m m' → m' ∈ M)
    (a : ZMod d) : (fun (s : ℕ) (n : N) => if ty n = a + (s : ZMod d) then (1 : C) else 0) ∈ M := by
  have hsp' : ∀ t : ZMod d × ZMod d, ∃ x : O, t.1 ≠ t.2 → V.v (em t.1 x - em t.2 x) = 0 := by
    intro t
    by_cases h : t.1 = t.2
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨x, hx⟩ := hsp t.1 t.2 h
      exact ⟨x, fun _ => hx⟩
  choose xs hxs using hsp'
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_ge_of_mm_fin
    (fun q : (ZMod d × ZMod d) × ZMod d => em (q.2 + 1) (xs q.1) - em q.2 (xs q.1) ^ V.l)
    (fun q => hfr _ _)
  have hfrob : ∀ t b, V.Ge δ (em (b + 1) (xs t) - em b (xs t) ^ V.l) := fun t b => hδ (t, b)
  have h0 : (0 : ℕ → N → C) ∈ M := by
    have h2 := hadd 1 (-1) h1 (hneg 1 h1)
    rwa [add_neg_cancel] at h2
  have hpowM : ∀ m, m ∈ M → ∀ j : ℕ, m ^ j ∈ M := by
    intro m hm j
    induction j with
    | zero =>
      rw [pow_zero]
      exact h1
    | succ j ih =>
      rw [pow_succ]
      exact hmul _ _ ih hm
  have hsumM : ∀ (s : Finset ℕ) (f : ℕ → ℕ → N → C), (∀ j ∈ s, f j ∈ M) → (∑ j ∈ s, f j) ∈ M := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · intro _
      rw [Finset.sum_empty]
      exact h0
    · intro j s hj ih hf
      rw [Finset.sum_insert hj]
      exact hadd _ _ (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hprodM : ∀ (s : Finset (ZMod d × ZMod d)) (f : ZMod d × ZMod d → ℕ → N → C),
      (∀ i ∈ s, f i ∈ M) → (∏ i ∈ s, f i) ∈ M := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · intro _
      rw [Finset.prod_empty]
      exact h1
    · intro j s hj ih hf
      rw [Finset.prod_insert hj]
      exact hmul _ _ (hf j (Finset.mem_insert_self j s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  let mfac : ZMod d × ZMod d → ℕ → N → C := fun t s n => fac V em xs a (ty n) s t
  have hmfac : ∀ t ∈ TT d, mfac t ∈ M := by
    intro t ht
    have ht' : t.1 ≠ t.2 := (Finset.mem_filter.1 ht).2
    have hu : V.v (em a (xs t)) = 0 := units_of_sep em hint (xs t) hδ0 (hfrob t) t.1 t.2 (hxs t ht') a
    have e : mfac t = -(∑ j ∈ Finset.range (V.l ^ d - 1),
        ((fun (_ : ℕ) (n : N) => em (ty n) (xs t)) *
          (fun (s : ℕ) (_ : N) => ((em a (xs t))⁻¹) ^ (V.l ^ s))) ^ j) := by
      funext s n
      simp only [mfac, fac, Pi.neg_apply, Finset.sum_apply, Pi.pow_apply, Pi.mul_apply]
    rw [e]
    apply hneg
    apply hsumM
    intro j _
    apply hpowM
    exact hmul _ _ (hact _) (hteich _ (valuation_nonneg_of_zero (v_inv hu)))
  let P : ℕ → N → C := ∏ t ∈ TT d, mfac t
  have hP : P ∈ M := hprodM (TT d) mfac hmfac
  have hPsn : ∀ s n, P s n = ∏ t ∈ TT d, fac V em xs a (ty n) s t := by
    intro s n
    simp only [P, mfac, Finset.prod_apply]
  refine hlim (fun k => P ^ (V.l ^ k)) _ (fun k => hpowM P hP _) ?_
  intro K s n
  obtain ⟨hint0, hcg⟩ := entry_cg em hint xs hδ0 hδ1 hfrob hxs a (ty n) s
  have hε : (if ty n = a + (s : ZMod d) then (1 : C) else 0) = 0 ∨
      (if ty n = a + (s : ZMod d) then (1 : C) else 0) = 1 := by
    split_ifs <;> simp
  obtain ⟨k0, hk0⟩ := tendsto_pow_lk hδ0 hint0 hε hcg K
  refine ⟨k0, fun k hk => ?_⟩
  simp only [Pi.pow_apply]
  rw [hPsn]
  exact hk0 k hk
end Formalism.L2.FormalSeriesBounds.IndAr
