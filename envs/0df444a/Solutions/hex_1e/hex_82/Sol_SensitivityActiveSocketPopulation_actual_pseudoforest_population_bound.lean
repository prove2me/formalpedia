-- Prove2me | solution 1 for SensitivityActiveSocketPopulation.actual_pseudoforest_population_bound
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:09:34.753187+00:00
-- url     : https://prove2.me/submissions/5a3b677a-a06d-40b1-8136-2d797163c447

import Definitions.hex_02.hex_28.Def_Sensitivity214439_PairedSemantic_Solutions_ActiveSocketMacroGeometry
import Definitions.hex_17.hex_9d.Def_Sensitivity214439_PairedSemantic_Solutions_TournamentSocketGuards
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Definitions.hex_6e.hex_12.Def_Sensitivity214439_Phase0_Solutions_TournamentGuardCoverage
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Fin
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace SensitivityActiveSocketGeometry
end SensitivityActiveSocketGeometry
namespace SensitivityActiveSocketPopulation
end SensitivityActiveSocketPopulation
namespace SensitivityGraphPopulation
end SensitivityGraphPopulation
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityPseudoforest
end SensitivityPseudoforest
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! Population inequalities with actual positive-socket and guard-count premises. -/
open SensitivityActiveSocketPopulation
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityHighHeadGuardBridge
open SensitivityActiveSocketGeometry SensitivityGraphPopulation SensitivityPseudoforest
set_option autoImplicit false
variable {V M B I Color : Type} {L : ℕ}


noncomputable section
open scoped Classical
variable {V : Type}
def outgoing (R : V → V → Prop) (s : Finset V) (v : V) : Finset V := s.filter (R v)
def incoming (R : V → V → Prop) (s : Finset V) (v : V) : Finset V := s.filter (fun w => R w v)
def neighbors (R : V → V → Prop) (s : Finset V) (v : V) : Finset V :=
  s.filter (fun w => R v w ∨ R w v)
def IsSink (R : V → V → Prop) (s : Finset V) (v : V) : Prop := ∀ w ∈ s, ¬ R v w

structure WeightedCover (R : V → V → Prop) (s : Finset V) where
  colors : V → Finset (Fin 3)
  size : ∀ v ∈ s, (colors v).card = if IsSink R s v then 2 else 1
  proper : ∀ v ∈ s, ∀ w ∈ s, R v w → Disjoint (colors v) (colors w)













theorem sink_erase_source {R : V → V → Prop} {s : Finset V} {v : V}
    (hsource : ∀ w ∈ s, ¬ R w v) {w : V} (hw : w ∈ s) :
    IsSink R (s.erase v) w ↔ IsSink R s w := by
  constructor
  · intro h a ha hra
    by_cases hav : a = v
    · exact hsource w hw (hav ▸ hra)
    · exact h a (Finset.mem_erase.mpr ⟨hav, ha⟩) hra
  · intro h a ha
    exact h a (Finset.mem_of_mem_erase ha)

def extend_source_cover {R : V → V → Prop} {s : Finset V} {v : V}
    (hv : v ∈ s) (hsource : ∀ w ∈ s, ¬ R w v)
    (cover : WeightedCover R (s.erase v)) (palette : Finset (Fin 3))
    (hsize : palette.card = if IsSink R s v then 2 else 1)
    (hproper : ∀ w ∈ s.erase v, R v w → Disjoint palette (cover.colors w)) :
    WeightedCover R s where
  colors := Function.update cover.colors v palette
  size := by
    intro w hw
    by_cases hwv : w = v
    · subst w
      rw [Function.update_self]
      exact hsize
    · rw [Function.update_of_ne hwv,
        cover.size w (Finset.mem_erase.mpr ⟨hwv, hw⟩), sink_erase_source hsource hw]
  proper := by
    intro a ha b hb hab
    have hbne : b ≠ v := by intro h; exact hsource a ha (h ▸ hab)
    by_cases haeq : a = v
    · subst a
      rw [Function.update_self, Function.update_of_ne hbne]
      exact hproper b (Finset.mem_erase.mpr ⟨hbne, hb⟩) hab
    · rw [Function.update_of_ne haeq, Function.update_of_ne hbne]
      exact cover.proper a (Finset.mem_erase.mpr ⟨haeq, ha⟩)
        b (Finset.mem_erase.mpr ⟨hbne, hb⟩) hab








end

theorem cover_exists {V : Type} (R : V → V → Prop) (hirr : ∀ v, ¬ R v v) (n : ℕ) :
    ∀ s : Finset V, s.card = n → (∀ v ∈ s, (outgoing R s v).card ≤ 1) → Nonempty (WeightedCover R s) := by
  induction n with
  | zero =>
    intro s hs _
    rw [Finset.card_eq_zero] at hs; subst hs
    exact ⟨⟨fun _ => ∅, by simp, by simp⟩⟩
  | succ n ih =>
    intro s hs hout
    have hout' : ∀ v : V, ∀ u ∈ s.erase v, (outgoing R (s.erase v) u).card ≤ 1 := by
      intro v u hu
      refine le_trans (Finset.card_le_card ?_) (hout u (Finset.mem_of_mem_erase hu))
      exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)
    have huniq : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, R a b → R a c → b = c := by
      intro a ha b hb c hc h1 h2
      exact Finset.card_le_one.1 (hout a ha) b (Finset.mem_filter.2 ⟨hb, h1⟩) c (Finset.mem_filter.2 ⟨hc, h2⟩)
    have hrec : ∀ v ∈ s, Nonempty (WeightedCover R (s.erase v)) := by
      intro v hv
      exact ih _ (by rw [Finset.card_erase_of_mem hv]; omega) (hout' v)
    by_cases hsrc : ∃ v ∈ s, ∀ w ∈ s, ¬ R w v
    · obtain ⟨v, hv, hsource⟩ := hsrc
      obtain ⟨cover⟩ := hrec v hv
      have : ∃ palette : Finset (Fin 3), palette.card = (if IsSink R s v then 2 else 1) ∧
          ∀ w ∈ s.erase v, R v w → Disjoint palette (cover.colors w) := by
        by_cases hsk : IsSink R s v
        · refine ⟨{0,1}, by rw [if_pos hsk]; rfl, fun w hw h => absurd h (hsk w (Finset.mem_of_mem_erase hw))⟩
        · rw [if_neg hsk]
          unfold IsSink at hsk
          push Not at hsk
          obtain ⟨w, hw, hvw⟩ := hsk
          have hwv : w ≠ v := fun e => hirr v (e ▸ hvw)
          have hwe : w ∈ s.erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
          have h2 : (cover.colors w).card ≤ 2 := by
            rw [cover.size w hwe]; split_ifs <;> omega
          have : ∃ c : Fin 3, c ∉ cover.colors w := by
            by_contra hc
            push Not at hc
            have : (Finset.univ : Finset (Fin 3)) ⊆ cover.colors w := fun c _ => hc c
            have := Finset.card_le_card this
            simp at this; omega
          obtain ⟨c, hc⟩ := this
          refine ⟨{c}, rfl, fun w' hw' h => ?_⟩
          have : w' = w := huniq v hv w' (Finset.mem_of_mem_erase hw') w hw h hvw
          subst this
          exact Finset.disjoint_singleton_left.2 hc
      obtain ⟨p, hp, hpr⟩ := this
      exact ⟨extend_source_cover hv hsource cover p hp hpr⟩
    · push Not at hsrc
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨v, hv⟩ := hne
      have hsum : ∑ a ∈ s, (s.filter (R a)).card = ∑ b ∈ s, (s.filter (fun a => R a b)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have hin1 : ∀ b ∈ s, 1 ≤ (s.filter (fun a => R a b)).card := by
        intro b hb
        obtain ⟨a, ha, h⟩ := hsrc b hb
        exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩
      have hle : ∑ a ∈ s, (s.filter (R a)).card ≤ ∑ a ∈ s, 1 := Finset.sum_le_sum (fun a ha => hout a ha)
      have hinex : ∀ b ∈ s, (s.filter (fun a => R a b)).card = 1 := by
        intro b hb
        by_contra hc
        have : ∑ a ∈ s, 1 < ∑ b ∈ s, (s.filter (fun a => R a b)).card :=
          Finset.sum_lt_sum hin1 ⟨b, hb, by have := hin1 b hb; omega⟩
        omega
      have houtex : ∀ a ∈ s, ∃ b ∈ s, R a b := by
        intro a ha
        by_contra hc
        push Not at hc
        have h0 : (s.filter (R a)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact hc
        have : ∑ a ∈ s, (s.filter (R a)).card < ∑ a ∈ s, 1 :=
          Finset.sum_lt_sum (fun a ha => hout a ha) ⟨a, ha, by omega⟩
        have h2 : ∑ a ∈ s, 1 ≤ ∑ b ∈ s, (s.filter (fun a => R a b)).card := Finset.sum_le_sum hin1
        omega
      obtain ⟨u, hu, huv⟩ := hsrc v hv
      obtain ⟨w, hw, hvw⟩ := houtex v hv
      have huv' : u ≠ v := fun e => hirr v (e ▸ huv)
      have hwv : w ≠ v := fun e => hirr v (e ▸ hvw)
      obtain ⟨cover⟩ := hrec v hv
      have hue : u ∈ s.erase v := Finset.mem_erase.2 ⟨huv', hu⟩
      have hwe : w ∈ s.erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
      have husink : IsSink R (s.erase v) u := by
        intro a ha h
        have := huniq u hu a (Finset.mem_of_mem_erase ha) v hv h huv
        exact (Finset.mem_erase.1 ha).1 this
      have hnosink : ∀ a ∈ s, ¬ IsSink R s a := by
        intro a ha h
        obtain ⟨b, hb, hab⟩ := houtex a ha
        exact h b hb hab
      have hothers : ∀ a ∈ s.erase v, a ≠ u → ¬ IsSink R (s.erase v) a := by
        intro a ha hau h
        obtain ⟨b, hb, hab⟩ := houtex a (Finset.mem_of_mem_erase ha)
        by_cases hbv : b = v
        · subst hbv
          have : a = u := Finset.card_le_one.1 (le_of_eq (hinex b hv)) a
            (Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase ha, hab⟩) u (Finset.mem_filter.2 ⟨hu, huv⟩)
          exact hau this
        · exact h b (Finset.mem_erase.2 ⟨hbv, hb⟩) hab
      have h2 : (cover.colors u).card = 2 := by
        rw [cover.size u hue, if_pos husink]
      have hw2 : (cover.colors w).card ≤ 2 := by
        rw [cover.size w hwe]; split_ifs <;> omega
      -- shrink the palette of u to one colour
      have hshr : ∃ cu ∈ cover.colors u, ∃ cv : Fin 3, cv ≠ cu ∧ cv ∉ (if u = w then ({cu} : Finset (Fin 3)) else cover.colors w) := by
        have hne : (cover.colors u).Nonempty := Finset.card_pos.1 (by omega)
        by_cases huw : u = w
        · obtain ⟨cu, hcu⟩ := hne
          refine ⟨cu, hcu, ?_⟩
          have : ∀ c : Fin 3, ∃ d : Fin 3, d ≠ c := by decide
          obtain ⟨d, hd⟩ := this cu
          exact ⟨d, hd, by rw [if_pos huw]; simpa using hd⟩
        · simp only [if_neg huw]
          have hsz : (cover.colors w).card = 1 := by
            rw [cover.size w hwe, if_neg (hothers w hwe (Ne.symm huw))]
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hsz
          rw [ha]
          have : ∀ P : Finset (Fin 3), P.card = 2 → ∀ a : Fin 3, ∃ cu ∈ P, ∃ cv : Fin 3, cv ≠ cu ∧ cv ∉ ({a} : Finset (Fin 3)) := by decide
          exact this _ h2 a
      obtain ⟨cu, hcu, cv, hcvu, hcvw⟩ := hshr
      let col : V → Finset (Fin 3) := Function.update (Function.update cover.colors u {cu}) v {cv}
      have colv : col v = {cv} := Function.update_self ..
      have colu : col u = {cu} := by
        show Function.update (Function.update cover.colors u {cu}) v {cv} u = _
        rw [Function.update_of_ne huv', Function.update_self]
      have colo : ∀ a, a ≠ u → a ≠ v → col a = cover.colors a := by
        intro a h1 h3
        show Function.update (Function.update cover.colors u {cu}) v {cv} a = _
        rw [Function.update_of_ne h3, Function.update_of_ne h1]
      have colsub : ∀ a, a ≠ v → col a ⊆ cover.colors a := by
        intro a ha
        by_cases hau : a = u
        · subst hau; rw [colu]; exact Finset.singleton_subset_iff.2 hcu
        · rw [colo a hau ha]
      refine ⟨⟨col, ?_, ?_⟩⟩
      · intro a ha
        rw [if_neg (hnosink a ha)]
        by_cases hav : a = v
        · subst hav; rw [colv]; rfl
        by_cases hau : a = u
        · subst hau; rw [colu]; rfl
        have hae : a ∈ s.erase v := Finset.mem_erase.2 ⟨hav, ha⟩
        rw [colo a hau hav, cover.size a hae, if_neg (hothers a hae hau)]
      · intro a ha b hb hab
        by_cases hav : a = v
        · subst hav
          have hbw : b = w := huniq a ha b hb w hw hab hvw
          rw [hbw, colv, Finset.disjoint_singleton_left]
          by_cases huw : u = w
          · rw [← huw, colu]; simpa using hcvu
          · rw [colo w (Ne.symm huw) hwv]; rw [if_neg huw] at hcvw; exact hcvw
        by_cases hbv : b = v
        · have hau : a = u := Finset.card_le_one.1 (le_of_eq (hinex v hv)) a
            (Finset.mem_filter.2 ⟨ha, hbv ▸ hab⟩) u (Finset.mem_filter.2 ⟨hu, huv⟩)
          rw [hbv, hau, colu, colv, Finset.disjoint_singleton]
          exact Ne.symm hcvu
        exact Disjoint.mono (colsub a hav) (colsub b hbv)
          (cover.proper a (Finset.mem_erase.2 ⟨hav, ha⟩) b (Finset.mem_erase.2 ⟨hbv, hb⟩) hab)

theorem psb {V : Type} (R : V → V → Prop) (hirr : ∀ v, ¬ R v v)
    (s : Finset V) (alpha : ℕ)
    (hout : ∀ v ∈ s, (outgoing R s v).card ≤ 1)
    (hind : ∀ t ⊆ s, (∀ v ∈ t, ∀ w ∈ t, ¬ R v w) → t.card ≤ alpha) :
    s.card + (s.filter (IsSink R s)).card ≤ 3 * alpha := by
  classical
  obtain ⟨cover⟩ := cover_exists R hirr s.card s rfl hout
  have h1 : ∑ v ∈ s, (cover.colors v).card = s.card + (s.filter (IsSink R s)).card := by
    rw [Finset.sum_congr rfl cover.size, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> rfl)
  have h2 : ∑ v ∈ s, (cover.colors v).card = ∑ c : Fin 3, (s.filter (fun v => c ∈ cover.colors v)).card := by
    have : ∀ v, (cover.colors v).card = ∑ c : Fin 3, if c ∈ cover.colors v then 1 else 0 := by
      intro v
      rw [← Finset.card_filter, Finset.filter_univ_mem]
    simp only [this]
    rw [Finset.sum_comm]
    simp only [Finset.card_filter]
  rw [← h1, h2]
  have : ∑ c : Fin 3, (s.filter (fun v => c ∈ cover.colors v)).card ≤ ∑ c : Fin 3, alpha := by
    apply Finset.sum_le_sum
    intro c _
    apply hind _ (Finset.filter_subset _ _)
    intro v hv w hw h
    rw [Finset.mem_filter] at hv hw
    exact Finset.disjoint_left.1 (cover.proper v hv.1 w hw.1 h) hv.2 hw.2
  simpa using this

theorem chd {M B : Type} {macroArc : M → M → Prop} {label : M → M → Bool} {internalArc : B → B → Prop}
    (hinternal : CoversPairs internalArc) (active : M × B → Bool)
    {v w : M × B} (h : Conflict macroArc label active v w) :
    DirectedConflict macroArc label internalArc active v w ∨
      DirectedConflict macroArc label internalArc active w v := by
  obtain ⟨hne, h⟩ := h
  by_cases hm : v.1 = w.1
  · have h2 : v.2 ≠ w.2 := fun e => hne (Prod.ext hm e)
    rcases hinternal v.2 w.2 h2 with a | a
    · left
      refine ⟨Or.inr ⟨hm.symm, h2.symm, a⟩, ?_⟩
      unfold pairedCheck
      rw [if_pos hm.symm]
      cases active w <;> simp
    · right
      refine ⟨Or.inr ⟨hm, h2, a⟩, ?_⟩
      unfold pairedCheck
      rw [if_pos hm]
      cases active v <;> simp
  rcases h with h | ⟨a, e⟩ | ⟨a, e⟩
  · exact absurd h hm
  · left
    refine ⟨Or.inl ⟨Ne.symm hm, a⟩, ?_⟩
    unfold pairedCheck
    rw [if_neg (Ne.symm hm), e]; simp
  · right
    refine ⟨Or.inl ⟨hm, a⟩, ?_⟩
    unfold pairedCheck
    rw [if_neg hm, e]; simp

theorem dcle {M B I Color : Type} {L : ℕ} [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop) (active : M × B → Bool)
    (s : Finset (M × B)) (cutoff : ℕ) (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ s, passes row cutoff (socketInput x (v, active v))) (v : M × B) :
    (s.filter (DirectedConflict macroArc label internalArc active v)).card ≤
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x := by
  classical
  unfold guardCount
  have hmem : ∀ w : M × B, ∀ q ∈ pairedCheck label v w, q.1 = w := by
    intro w q hq
    unfold pairedCheck at hq
    split_ifs at hq
    · rcases Finset.mem_insert.1 hq with h | h
      · rw [h]
      · rw [Finset.mem_singleton.1 h]
    · rw [Finset.mem_singleton.1 hq]
  apply Finset.card_le_card_of_injOn (pairedCheck label v)
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_filter] at hw
    obtain ⟨hws, harc, hin⟩ := hw
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, (w, active w), hin, hactive w hws⟩
    unfold pairedTournamentGuards
    rw [Finset.mem_union]
    unfold pairedCheck
    rcases harc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left
      rw [if_neg h1]
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    · right
      rw [if_pos h1]
      exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩, rfl⟩
  · intro a ha b _ heq
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    have h1 := ha.2.2
    rw [heq] at h1
    exact hmem b _ h1

theorem dcirr {M B : Type} (macroArc : M → M → Prop) (label : M → M → Bool) (internalArc : B → B → Prop)
    (active : M × B → Bool) (v : M × B) : ¬ DirectedConflict macroArc label internalArc active v v := by
  rintro ⟨h | h, _⟩
  · exact h.1 rfl
  · exact h.2.1 rfl

theorem _root_.solution [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hinternal : CoversPairs internalArc) (active : M × B → Bool)
    (s zeros : Finset (M × B)) (hzeros : zeros ⊆ s) (cutoff alpha : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ s, passes row cutoff (socketInput x (v, active v)))
    (hbudget : ∀ v ∈ s,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x ≤ 1)
    (hzero : ∀ v ∈ zeros,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x = 0)
    (hcap : ∀ t ⊆ s, Independent macroArc label active t → t.card ≤ alpha) :
    s.card + zeros.card ≤ 3 * alpha  := by
  classical
  set R := DirectedConflict macroArc label internalArc active with hR
  have hout : ∀ v ∈ s, (outgoing R s v).card ≤ 1 := fun v hv =>
    le_trans (dcle row macroArc label internalArc active s cutoff x hactive v) (hbudget v hv)
  have h := psb R (dcirr macroArc label internalArc active) s alpha hout (by
    intro t ht hind
    refine hcap t ht (fun v hv w hw hc => ?_)
    rcases chd hinternal active hc with h | h
    · exact hind v hv w hw h
    · exact hind w hw v hv h)
  have hz : zeros ⊆ s.filter (IsSink R s) := by
    intro v hv
    refine Finset.mem_filter.2 ⟨hzeros hv, fun w hw h => ?_⟩
    have h1 := dcle row macroArc label internalArc active s cutoff x hactive v
    rw [hzero v hv] at h1
    have : w ∈ s.filter (DirectedConflict macroArc label internalArc active v) := Finset.mem_filter.2 ⟨hw, h⟩
    have := Finset.card_pos.2 ⟨w, this⟩
    omega
  have := Finset.card_le_card hz
  omega


