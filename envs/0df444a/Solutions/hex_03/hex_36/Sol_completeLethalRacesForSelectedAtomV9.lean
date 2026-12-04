-- Prove2me | solution 1 for completeLethalRacesForSelectedAtomV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:13:03.818892+00:00
-- url     : https://prove2.me/submissions/2c5b25b8-fb41-4cb4-a2f0-4bf6cbcd55d2

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem firstLocallyFiniteMarkDetectedByCountableRacesV9
    {E : Type} (S : Set (NNReal × E))
    (hf : ∀ t : NNReal, {a ∈ S | a.1 ≤ t}.Finite)
    (hi : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (a : NNReal × E) (ha : a ∈ S) (hmin : ∀ b ∈ S, a.1 ≤ b.1)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k : Nat, t ≤ v k ∧ (v k : WithTop NNReal) < l) (B : Set E) :
    a.2 ∈ B ↔ ∃ k : Nat,
      (∃ b ∈ S, b.1 ≤ v k ∧ b.2 ∈ B) ∧
      ¬ (∃ b ∈ S, b.1 ≤ v k ∧ b.2 ∉ B) := by
  classical
  constructor
  · intro haB
    by_cases h : ∃ b ∈ S, b.2 ∉ B
    · obtain ⟨p,hp,hpB⟩ := h
      let W : Set (NNReal × E) := {b ∈ S | b.1 ≤ p.1 ∧ b.2 ∉ B}
      have hfW : W.Finite := (hf p.1).subset (fun b hb => ⟨hb.1,hb.2.1⟩)
      have hn : W.Nonempty := ⟨p,hp,le_rfl,hpB⟩
      have ex : ∃ x ∈ W, ∀ y ∈ W, x.1 ≤ y.1 := by
        have nW : hfW.toFinset.Nonempty := ⟨p,hfW.mem_toFinset.mpr ⟨hp,le_rfl,hpB⟩⟩
        simpa only [hfW.mem_toFinset] using hfW.toFinset.exists_min_image Prod.fst nW
      obtain ⟨c,hc,hl⟩ := ex
      have hlt : a.1 < c.1 := lt_of_le_of_ne (hmin c hc.1) (by
        intro he
        have e := hi a ha c hc.1 he
        exact hc.2.2 (e ▸ haB))
      obtain ⟨k,hak,hkc⟩ := hv a.1 (c.1 : WithTop NNReal) (WithTop.coe_lt_coe.mpr hlt)
      refine ⟨k,⟨a,ha,hak,haB⟩,?_⟩
      rintro ⟨b,hb,hbk,hbB⟩
      have hbc : b.1 < c.1 := hbk.trans_lt (WithTop.coe_lt_coe.mp hkc)
      exact (not_le_of_gt hbc) (hl b ⟨hb,hbc.le.trans hc.2.1,hbB⟩)
    · obtain ⟨k,hk,_⟩ := hv a.1 ⊤ (WithTop.coe_lt_top _)
      exact ⟨k,⟨a,ha,hk,haB⟩, fun ⟨b,hb,_,hB⟩ => h ⟨b,hb,hB⟩⟩
  · rintro ⟨k,⟨b,hb,hbtime,_⟩,hn⟩
    by_contra haB
    exact hn ⟨a,ha,(hmin b hb).trans hbtime,haB⟩


theorem solution
    (S : Set (NNReal × ExcursionMarkV2)) (M : Measure (NNReal × ExcursionMarkV2))
    (I : Set ExcursionMarkV2) (hI : MeasurableSet I) (hs : ∀ a ∈ S, a.2 ∈ I)
    (hf : ∀ t, {a ∈ S | a.1 ≤ t}.Finite)
    (hi : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (hh : ∀ t : NNReal, ∀ B : Set ExcursionMarkV2, MeasurableSet B →
      (M (Ioc 0 t ×ˢ B) ≠ 0 ↔ ∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B))
    (F : Option (NNReal × ExcursionMarkV2)) (he : F = none ↔ S = ∅)
    (hm : ∀ a, F = some a → a ∈ S ∧ ∀ b ∈ S, a.1 ≤ b.1)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    let L := F.elim (⊤:WithTop NNReal) (fun a => (a.1 : WithTop NNReal))
    let J := F.map Prod.snd
    (∀ t : NNReal, (t:WithTop NNReal) < L ↔ M (Ioc 0 t ×ˢ I) = 0) ∧
    (J = none ↔ L = ⊤) ∧
    (∀ B : Set ExcursionMarkV2, MeasurableSet B → (J ∈ Option.some '' B ↔ ∃ k,
      M (Ioc 0 (v k) ×ˢ (I ∩ B)) ≠ 0 ∧ M (Ioc 0 (v k) ×ˢ (I ∩ Bᶜ)) = 0)) := by
  classical
  dsimp only
  have hB (t : NNReal) (B : Set ExcursionMarkV2) (mb : MeasurableSet B) :
      M (Ioc 0 t ×ˢ (I ∩ B)) ≠ 0 ↔ ∃ a ∈ S, a.1 ≤ t ∧ a.2 ∈ B := by
    rw [hh t _ (hI.inter mb)]
    exact ⟨fun ⟨a,ha,ht,_,hb⟩ => ⟨a,ha,ht,hb⟩,fun ⟨a,ha,ht,hb⟩ => ⟨a,ha,ht,hs a ha,hb⟩⟩
  have hZ (t : NNReal) : M (Ioc 0 t ×ˢ I) = 0 ↔ ¬∃ a ∈ S, a.1 ≤ t := by
    have H := not_congr (hh t I hI)
    simp only [not_ne_iff] at H
    rw [H]
    exact not_congr ⟨fun ⟨a,ha,ht,_⟩ => ⟨a,ha,ht⟩,fun ⟨a,ha,ht⟩ => ⟨a,ha,ht,hs a ha⟩⟩
  have hBZ (t : NNReal) (B : Set ExcursionMarkV2) (mb : MeasurableSet B) :
      M (Ioc 0 t ×ˢ (I ∩ Bᶜ)) = 0 ↔ ¬∃ a ∈ S, a.1 ≤ t ∧ a.2 ∉ B := by
    simpa only [not_ne_iff,mem_compl_iff] using not_congr (hB t Bᶜ mb.compl)
  cases F with
  | none =>
    have emp := he.mp rfl
    refine ⟨fun t => ?_,iff_of_true rfl rfl,fun B mb => ?_⟩
    · rw [hZ]
      simp [emp]
      exact WithTop.coe_lt_top _
    · simp [hB _ _ mb,emp]
  | some a =>
    obtain ⟨ha,hmn⟩ := hm a rfl
    refine ⟨fun t => ?_,iff_of_false (by simp) WithTop.coe_ne_top,fun B mb => ?_⟩
    · change (t:WithTop NNReal) < (a.1:WithTop NNReal) ↔ _
      rw [WithTop.coe_lt_coe,hZ]
      exact ⟨fun h ⟨b,hb,hbt⟩ => (not_le_of_gt h) ((hmn b hb).trans hbt),
        fun h => lt_of_not_ge fun h' => h ⟨a,ha,h'⟩⟩
    · have eb : Option.some a.2 ∈ Option.some '' B ↔ a.2 ∈ B := by simp
      change Option.some a.2 ∈ _ ↔ _
      simpa only [eb,hB _ _ mb,hBZ _ _ mb] using
        firstLocallyFiniteMarkDetectedByCountableRacesV9 S hf hi a ha hmn v hv B
