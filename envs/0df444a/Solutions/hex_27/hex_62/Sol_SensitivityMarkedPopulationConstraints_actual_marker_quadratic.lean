-- Prove2me | solution 1 for SensitivityMarkedPopulationConstraints.actual_marker_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:15:26.131347+00:00
-- url     : https://prove2.me/submissions/8f8a4d21-4fbc-4a05-817f-1eb3fc4729de

import Definitions.hex_02.hex_28.Def_Sensitivity214439_PairedSemantic_Solutions_ActiveSocketMacroGeometry
import Definitions.hex_4c.hex_49.Def_Sensitivity214439_PairedSemantic_Solutions_HighHeadGuardBridge
import Definitions.hex_9e.hex_af.Def_Sensitivity214439_PairedSemantic_Solutions_MarkedSocketPopulation
import Definitions.hex_b7.hex_8c.Def_Sensitivity214439_PairedSemantic_Solutions_PairedPopulationConstraints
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
import Mathlib.Data.Nat.Choose.Basic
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
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityMarkedPopulationConstraints
end SensitivityMarkedPopulationConstraints
namespace SensitivityMarkedPseudoforestPopulation
end SensitivityMarkedPseudoforestPopulation
namespace SensitivityMarkedSocketPopulation
end SensitivityMarkedSocketPopulation
namespace SensitivityPairedPopulation
end SensitivityPairedPopulation
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! The explicit marked quadratic and pseudoforest inequalities used by the
finite paired-population checker, derived from actual guard incidences. -/
open SensitivityMarkedPopulationConstraints
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityHighHeadGuardBridge
open SensitivityActiveSocketGeometry SensitivityActiveSocketPopulation
open SensitivityMarkedSocketPopulation SensitivityMarkedPseudoforestPopulation
open SensitivityPairedPopulation
set_option autoImplicit false
variable {M B I Color : Type} {L : ℕ} [Fintype M] [Fintype B]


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

theorem lmb {M B I Color : Type} {L : ℕ} [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (active : M × B → Bool) (candidates markers : Finset (M × B))
    (hdisj : Disjoint candidates markers) (cutoff : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ w ∈ candidates, passes row cutoff (socketInput x (w, active w)))
    (hhigh : ∀ w ∈ markers, ∀ b, passes row cutoff (socketInput x (w, b))) (v : M × B) :
    (candidates.filter (DirectedConflict macroArc label internalArc active v)).card +
      (markers.filter (pairedArc macroArc internalArc v)).card ≤
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  unfold guardCount
  have hmem : ∀ w : M × B, ∀ q ∈ pairedCheck label v w, q.1 = w := by
    intro w q hq
    unfold pairedCheck at hq
    split_ifs at hq
    · rcases Finset.mem_insert.1 hq with h | h
      · rw [h]
      · rw [Finset.mem_singleton.1 h]
    · rw [Finset.mem_singleton.1 hq]
  have hne : ∀ w : M × B, ∃ q, q ∈ pairedCheck label v w := by
    intro w
    unfold pairedCheck
    split_ifs
    · exact ⟨_, Finset.mem_insert_self _ _⟩
    · exact ⟨_, Finset.mem_singleton_self _⟩
  have hguard : ∀ w, pairedArc macroArc internalArc v w →
      pairedCheck label v w ∈ pairedTournamentGuards macroArc label internalArc v := by
    intro w harc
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
  have hprop : ∀ w ∈ candidates.filter (DirectedConflict macroArc label internalArc active v) ∪
      markers.filter (pairedArc macroArc internalArc v),
      pairedArc macroArc internalArc v w ∧ guardActive row cutoff x (pairedCheck label v w) := by
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · rw [Finset.mem_filter] at hw
      exact ⟨hw.2.1, (w, active w), hw.2.2, hactive w hw.1⟩
    · rw [Finset.mem_filter] at hw
      obtain ⟨⟨a, b⟩, hq⟩ := hne w
      have h1 : a = w := hmem w _ hq
      refine ⟨hw.2, (a, b), hq, ?_⟩
      rw [h1]
      exact hhigh w hw.1 b
  apply Finset.card_le_card_of_injOn (pairedCheck label v)
  · intro w hw
    rw [Finset.mem_coe] at hw
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hguard w (hprop w hw).1, (hprop w hw).2⟩
  · intro a _ b _ heq
    obtain ⟨q, hq⟩ := hne a
    have h1 := hmem a q hq
    rw [heq] at hq
    exact h1.symm.trans (hmem b q hq)

theorem cleandom {M B I Color : Type} {L : ℕ}
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (active : M × B → Bool) (candidates : Finset (M × B)) (cutoff : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ candidates, passes row cutoff (socketInput x (v, active v)))
    (marker v : M × B) (hvc : v ∈ candidates)
    (harc : pairedArc macroArc internalArc marker v)
    (hna : ¬ guardActive row cutoff x (pairedCheck label marker v)) :
    CleanlyDominates macroArc label active marker.1 v := by
  rcases harc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine ⟨h2, fun e => hna ⟨(v, active v), ?_, hactive v hvc⟩⟩
    unfold pairedCheck
    rw [if_neg h1, e]; simp
  · refine absurd ⟨(v, active v), ?_, hactive v hvc⟩ hna
    unfold pairedCheck
    rw [if_pos h1]
    cases active v <;> simp

theorem choose2_cast (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    nlinarith

theorem me_succ (A n : ℕ) (hA : 0 < A) : minimumEdges (n + 1) A = minimumEdges n A + n / A := by
  unfold minimumEdges
  have h1 := Nat.div_add_mod n A
  have h2 := Nat.mod_lt n hA
  set a := n / A with ha
  set b := n % A with hb
  have hc : (a + 1).choose 2 = a.choose 2 + a := by
    have t : (a + 1).choose 2 = a.choose 1 + a.choose 2 := Nat.choose_succ_succ' a 1
    rw [Nat.choose_one_right] at t; omega
  by_cases h : b + 1 < A
  · have e : n + 1 = (b + 1) + A * a := by omega
    have d : (n + 1) / A = a := by
      rw [e, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt h, Nat.zero_add]
    have m : (n + 1) % A = b + 1 := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    rw [d, m]; ring
  · have e : n + 1 = 0 + A * (a + 1) := by rw [Nat.mul_add]; omega
    have d : (n + 1) / A = a + 1 := by
      rw [e, Nat.add_mul_div_left _ _ hA, Nat.zero_div, Nat.zero_add]
    have m : (n + 1) % A = 0 := by
      rw [e, Nat.add_mul_mod_self_left, Nat.zero_mod]
    rw [d, m, hc, Nat.zero_mul, Nat.add_zero]
    have hA' : A = b + 1 := by omega
    rw [hA']; ring

theorem me_mono (A : ℕ) (hA : 0 < A) : Monotone (fun n => minimumEdges n A) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  rw [me_succ A n hA]; exact Nat.le_add_right _ _

theorem turan_lower {V : Type*} [Fintype V] (G : SimpleGraph V) (A : ℕ) (hA : 0 < A)
    (hind : ∀ s : Finset V, G.IsIndepSet s → s.card ≤ A) :
    minimumEdges (Fintype.card V) A ≤ Nat.card G.edgeSet := by
  classical
  have hcf : Gᶜ.CliqueFree (A + 1) := by
    intro s hs
    have hi : G.IsIndepSet s := by
      rw [← SimpleGraph.isClique_compl]; exact hs.isClique
    have := hind s hi
    have := hs.card_eq
    omega
  set n := Fintype.card V with hn
  have h : Gᶜ.edgeFinset.card ≤ (n ^ 2 - (n % A) ^ 2) * (A - 1) / (2 * A) + (n % A).choose 2 :=
    hcf.card_edgeFinset_le
  have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 := by
    rw [← Finset.card_union_of_disjoint, ← SimpleGraph.edgeFinset_sup]
    · rw [hn, ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      congr 1
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.compl_adj, SimpleGraph.top_adj]
        constructor
        · rintro (h | h)
          · exact h.ne
          · exact h.1
        · intro h
          by_cases g : G.Adj u v
          · exact Or.inl g
          · exact Or.inr ⟨h, g⟩
    · rw [SimpleGraph.disjoint_edgeFinset]; exact disjoint_compl_right
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have h1 := Nat.div_add_mod n A
  have h2 := Nat.mod_lt n hA
  unfold minimumEdges
  set a := n / A with ha
  set b := n % A with hb
  have hkey : (n ^ 2 - b ^ 2) * (A - 1) / (2 * A) = a * (A * a + 2 * b) * (A - 1) / 2 := by
    have : n ^ 2 - b ^ 2 = A * (a * (A * a + 2 * b)) := by
      apply Nat.sub_eq_of_eq_add
      rw [← h1]; ring
    rw [this, mul_assoc, mul_comm 2 A, Nat.mul_div_mul_left _ _ hA]
  rw [hkey] at h
  have hev : 2 ∣ a * (A * a + 2 * b) * (A - 1) := by
    rw [← even_iff_two_dvd]
    obtain ⟨B, hB⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
    rw [hB, Nat.add_sub_cancel]
    rcases Nat.even_or_odd a with e | e
    · exact (e.mul_right _).mul_right _
    rcases Nat.even_or_odd B with f | f
    · exact f.mul_left _
    · have : Even ((B + 1) * a + 2 * b) := (f.add_one.mul_right a).add (even_two_mul b)
      exact (this.mul_left a).mul_right _
  obtain ⟨T, hT⟩ := hev
  rw [hT, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at h
  have c1 := choose2_cast n
  have c2 := choose2_cast a
  have c3 := choose2_cast b
  have goal : A * a.choose 2 + b * a + T + b.choose 2 = n.choose 2 := by
    obtain ⟨B, hB⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
    have hT' : a * ((B+1) * a + 2 * b) * B = 2 * T := by
      rw [← hT, hB, Nat.add_sub_cancel]
    have hn' : n = (B+1) * a + b := by rw [← hB]; omega
    rw [hB]
    zify at c1 c2 c3 hT' hn' ⊢
    have : (2:ℤ) * ((B+1) * (a.choose 2) + b * a + T + b.choose 2) = 2 * n.choose 2 := by
      have e1 : (2:ℤ) * n.choose 2 = n * n - n := by linarith
      have e2 : (2:ℤ) * a.choose 2 = a * a - a := by linarith
      have e3 : (2:ℤ) * b.choose 2 = b * b - b := by linarith
      have : (2:ℤ) * ((B+1) * (a.choose 2) + b * a + T + b.choose 2) =
          (B+1) * (2 * a.choose 2) + 2 * b * a + 2 * T + 2 * b.choose 2 := by ring
      rw [this, e1, e2, e3, ← hT', hn']
      ring
    linarith
  omega

theorem edge_le {M B : Type} {macroArc : M → M → Prop} {label : M → M → Bool} {internalArc : B → B → Prop}
    (hinternal : CoversPairs internalArc) (active : M × B → Bool) (s : Finset (M × B))
    (D : Finset (M × B)) [DecidableRel (DirectedConflict macroArc label internalArc active)]
    (G : SimpleGraph s) (hG : ∀ a b : s, G.Adj a b → Conflict macroArc label active a.1 b.1) :
    Nat.card G.edgeSet ≤ ∑ v ∈ s, (s.filter (DirectedConflict macroArc label internalArc active v)).card := by
  classical
  set S : Finset (Σ _ : s, M × B) := (Finset.univ : Finset s).sigma
    (fun v => s.filter (DirectedConflict macroArc label internalArc active v.1)) with hS
  have h1 : S.card = ∑ v ∈ s, (s.filter (DirectedConflict macroArc label internalArc active v)).card := by
    rw [hS, Finset.card_sigma]
    exact Finset.sum_coe_sort s (fun v => (s.filter (DirectedConflict macroArc label internalArc active v)).card)
  rw [← h1, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  let f : (Σ _ : s, M × B) → Sym2 s := fun p => if h : p.2 ∈ s then s(p.1, ⟨p.2, h⟩) else s(p.1, p.1)
  refine le_trans (Finset.card_le_card (t := S.image f) ?_) Finset.card_image_le
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hc := hG a b he
    rw [Finset.mem_image]
    rcases chd hinternal active hc with h | h
    · refine ⟨⟨a, b.1⟩, ?_, ?_⟩
      · rw [hS, Finset.mem_sigma]; exact ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨b.2, h⟩⟩
      · simp only [f, dif_pos b.2, Subtype.coe_eta]
    · refine ⟨⟨b, a.1⟩, ?_, ?_⟩
      · rw [hS, Finset.mem_sigma]; exact ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨a.2, h⟩⟩
      · simp only [f, dif_pos a.2, Subtype.coe_eta]
        exact Sym2.eq_swap

open Classical in
/-- blow-up of the conflict relation over a family of candidate subsets -/
theorem blow {M B K : Type} {macroArc : M → M → Prop} {label : M → M → Bool} {internalArc : B → B → Prop}
    (hinternal : CoversPairs internalArc) (active : M × B → Bool) (candidates : Finset (M × B))
    (I : Finset K) (C : K → Finset (M × B)) (hC : ∀ k ∈ I, C k ⊆ candidates) (cap : K → ℕ) (A : ℕ) (hA : 0 < A)
    (hcapsum : ∑ k ∈ I, cap k ≤ A)
    (hcap : ∀ k ∈ I, ∀ t ⊆ C k, Independent macroArc label active t → t.card ≤ cap k) :
    minimumEdges (∑ k ∈ I, (C k).card) A ≤
      I.card * ∑ v ∈ candidates, (candidates.filter (DirectedConflict macroArc label internalArc active v)).card := by
  set W : Finset (Σ _ : K, M × B) := I.sigma C with hW
  let G : SimpleGraph W :=
    { Adj := fun a b => a.1.1 = b.1.1 ∧ Conflict macroArc label active a.1.2 b.1.2
      symm := ⟨fun _ _ h => ⟨h.1.symm, conflict_symm h.2⟩⟩
      loopless := ⟨fun _ h => conflict_irrefl macroArc label active _ h.2⟩ }
  have hWc : Fintype.card W = ∑ k ∈ I, (C k).card := by
    rw [Fintype.card_coe, hW, Finset.card_sigma]
  have hindep : ∀ t : Finset W, G.IsIndepSet t → t.card ≤ A := by
    intro t ht
    refine le_trans ?_ hcapsum
    set u := t.map (Function.Embedding.subtype _) with hu
    have hcu : t.card = u.card := (Finset.card_map _).symm
    have hmemu : ∀ p ∈ u, ∃ h : p ∈ W, (⟨p, h⟩ : W) ∈ t := by
      intro p hp
      rw [hu, Finset.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨q.2, hq⟩
    have hmap : ∀ p ∈ u, p.1 ∈ I := by
      intro p hp
      obtain ⟨h, _⟩ := hmemu p hp
      rw [hW, Finset.mem_sigma] at h
      exact h.1
    rw [hcu, Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (t := I) hmap]
    refine Finset.sum_le_sum (fun k hk => ?_)
    set F := u.filter (fun p => p.1 = k) with hF
    have hinj : Set.InjOn Sigma.snd (F : Set (Σ _ : K, M × B)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, hF, Finset.mem_filter] at ha hb
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      simp only at ha hb hab
      rw [ha.2, hb.2, hab]
    rw [← Finset.card_image_of_injOn hinj]
    refine hcap k hk _ ?_ ?_
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      rw [hF, Finset.mem_filter] at hp
      obtain ⟨h, _⟩ := hmemu p hp.1
      rw [hW, Finset.mem_sigma] at h
      exact hp.2 ▸ h.2
    · intro v hv w hw hc
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hw
      rw [hF, Finset.mem_filter] at hp hq
      obtain ⟨h1, m1⟩ := hmemu p hp.1
      obtain ⟨h2, m2⟩ := hmemu q hq.1
      have hne : (⟨p, h1⟩ : W) ≠ ⟨q, h2⟩ := by
        intro e
        have : p = q := Subtype.ext_iff.1 e
        exact hc.1 (by rw [this])
      exact ht m1 m2 hne ⟨hp.2.trans hq.2.symm, hc⟩
  have h := turan_lower G A hA hindep
  rw [hWc] at h
  refine le_trans h ?_
  -- count edges of the blow-up
  set D : Finset (Σ _ : K, (Σ _ : M × B, M × B)) := I.sigma (fun _ =>
    candidates.sigma (fun v => candidates.filter (DirectedConflict macroArc label internalArc active v))) with hD
  have hDc : D.card = I.card * ∑ v ∈ candidates, (candidates.filter (DirectedConflict macroArc label internalArc active v)).card := by
    rw [hD, Finset.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_sigma]
  rw [← hDc, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have key : ∀ e ∈ G.edgeFinset, ∃ d ∈ D, ∃ a b : W, e = s(a,b) ∧ a.1 = ⟨d.1, d.2.1⟩ ∧ b.1 = ⟨d.1, d.2.2⟩ := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      obtain ⟨hk, hc⟩ := he
      have haW : a.1.1 ∈ I ∧ a.1.2 ∈ C a.1.1 := Finset.mem_sigma.1 (show a.1 ∈ I.sigma C from a.2)
      have hbW : b.1.1 ∈ I ∧ b.1.2 ∈ C b.1.1 := Finset.mem_sigma.1 (show b.1 ∈ I.sigma C from b.2)
      have hac : a.1.2 ∈ candidates := hC _ haW.1 haW.2
      have hbc : b.1.2 ∈ candidates := hC _ hbW.1 hbW.2
      rcases chd hinternal active hc with h | h
      · refine ⟨⟨a.1.1, ⟨a.1.2, b.1.2⟩⟩, ?_, a, b, rfl, rfl, ?_⟩
        · rw [hD, Finset.mem_sigma, Finset.mem_sigma]
          exact ⟨haW.1, hac, Finset.mem_filter.2 ⟨hbc, h⟩⟩
        · simp only [hk]
      · refine ⟨⟨b.1.1, ⟨b.1.2, a.1.2⟩⟩, ?_, b, a, Sym2.eq_swap, rfl, ?_⟩
        · rw [hD, Finset.mem_sigma, Finset.mem_sigma]
          exact ⟨hbW.1, hbc, Finset.mem_filter.2 ⟨hac, h⟩⟩
        · simp only [← hk]
  have hmk : ∀ d : (Σ _ : K, (Σ _ : M × B, M × B)), ∀ e1 e2 : Sym2 W,
      (∃ a b : W, e1 = s(a,b) ∧ a.1 = ⟨d.1, d.2.1⟩ ∧ b.1 = ⟨d.1, d.2.2⟩) →
      (∃ a b : W, e2 = s(a,b) ∧ a.1 = ⟨d.1, d.2.1⟩ ∧ b.1 = ⟨d.1, d.2.2⟩) → e1 = e2 := by
    rintro d e1 e2 ⟨a, b, h1, ha, hb⟩ ⟨a', b', h2, ha', hb'⟩
    have x1 : a = a' := Subtype.ext (ha.trans ha'.symm)
    have x2 : b = b' := Subtype.ext (hb.trans hb'.symm)
    rw [h1, h2, x1, x2]
  have key' : ∀ e : G.edgeFinset, ∃ d, d ∈ D ∧ ∃ a b : W, e.1 = s(a,b) ∧ a.1 = ⟨d.1, d.2.1⟩ ∧ b.1 = ⟨d.1, d.2.2⟩ :=
    fun e => key e.1 e.2
  choose f hf using key'
  rw [← Fintype.card_coe G.edgeFinset, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn f (fun e _ => (hf e).1) ?_
  intro a _ b _ hab
  apply Subtype.ext
  exact hmk (f a) a.1 b.1 (hf a).2 (by rw [hab]; exact (hf b).2)

theorem tangent (r b d : ℕ) : b.choose (r+1) + d * b.choose r ≤ d.choose (r+1) + b * b.choose r := by
  rcases le_total b d with h | h
  · induction d, h using Nat.le_induction with
    | base => omega
    | succ d hd ih =>
      rw [Nat.choose_succ_succ' d r, add_mul, one_mul]
      have := Nat.choose_le_choose r hd
      omega
  · induction b, h using Nat.le_induction with
    | base => omega
    | succ b hb ih =>
      have hp : (b+1).choose (r+1) = b.choose r + b.choose (r+1) := Nat.choose_succ_succ' b r
      have h1 : b.choose r ≤ (b+1).choose r := Nat.choose_le_choose r (Nat.le_succ b)
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h1
      rw [hp, hc]
      have : d * c ≤ b * c := Nat.mul_le_mul_right c hb
      nlinarith [ih, this]

theorem csum {α : Type*} (s : Finset α) (d : α → ℕ) (r b rem : ℕ) (hrem : rem ≤ s.card)
    (h : s.card * b + rem ≤ ∑ v ∈ s, d v) :
    s.card * b.choose (r+1) + rem * b.choose r ≤ ∑ v ∈ s, (d v).choose (r+1) := by
  have ht := Finset.sum_le_sum (s := s) (fun v _ => tangent r b (d v))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, ← Finset.sum_mul, smul_eq_mul, smul_eq_mul] at ht
  have h2 := Nat.mul_le_mul_right (b.choose r) h
  rw [add_mul, mul_assoc] at h2
  omega

/-- number of markers cleanly reaching `v` -/
theorem count_split {M B I Color : Type} {L : ℕ}
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hcovers : CoversPairs (pairedArc macroArc internalArc))
    (candidates markers : Finset (M × B)) (hdisj : Disjoint candidates markers) (cutoff : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    [DecidableRel (pairedArc macroArc internalArc)]
    [∀ marker v : M × B, Decidable (guardActive row cutoff x (pairedCheck label marker v))] :
    markers.card * candidates.card ≤
      (∑ v ∈ candidates, (markers.filter fun m => pairedArc macroArc internalArc m v ∧ ¬ guardActive row cutoff x (pairedCheck label m v)).card) +
      (∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card) +
      (∑ m ∈ markers, (candidates.filter fun v => pairedArc macroArc internalArc m v ∧
            guardActive row cutoff x (pairedCheck label m v)).card) := by
  classical
  have hsw : (∑ m ∈ markers, (candidates.filter fun v => pairedArc macroArc internalArc m v ∧
            guardActive row cutoff x (pairedCheck label m v)).card) =
      ∑ v ∈ candidates, (markers.filter fun m => pairedArc macroArc internalArc m v ∧
            guardActive row cutoff x (pairedCheck label m v)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hsw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun v hv => ?_)
  refine le_trans (Finset.card_le_card (t := (markers.filter fun m => pairedArc macroArc internalArc m v ∧ ¬ guardActive row cutoff x (pairedCheck label m v)) ∪
    (markers.filter (pairedArc macroArc internalArc v)) ∪ (markers.filter fun m => pairedArc macroArc internalArc m v ∧
            guardActive row cutoff x (pairedCheck label m v))) ?_)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  intro m hm
  have hne : m ≠ v := fun e => Finset.disjoint_left.1 hdisj hv (e ▸ hm)
  simp only [Finset.mem_union, Finset.mem_filter]
  rcases hcovers m v hne with h | h
  · by_cases ha : guardActive row cutoff x (pairedCheck label m v)
    · exact Or.inr ⟨hm, h, ha⟩
    · exact Or.inl (Or.inl ⟨hm, h, ha⟩)
  · exact Or.inl (Or.inr ⟨hm, h⟩)

open Classical in
theorem power_core {M B I Color : Type} {L : ℕ} [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hinternal : CoversPairs internalArc) (hcovers : CoversPairs (pairedArc macroArc internalArc))
    (active : M × B → Bool) (candidates markers : Finset (M × B))
    (hdisj : Disjoint candidates markers) (cutoff k residual totalAlpha : ℕ)
    (alpha : Finset (M × B) → ℕ) (hpos : 0 < totalAlpha)
    (halpha : (∑ selected ∈ markers.powersetCard (k + 1), alpha selected) ≤ totalAlpha)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ candidates, passes row cutoff (socketInput x (v, active v)))
    (hhigh : ∀ v ∈ markers, ∀ b, passes row cutoff (socketInput x (v, b)))
    (hresidual : (∑ m ∈ markers, (candidates.filter fun v => pairedArc macroArc internalArc m v ∧
            guardActive row cutoff x (pairedCheck label m v)).card) ≤ residual)
    (hcap : ∀ selected ∈ markers.powersetCard (k + 1), ∀ s ⊆ candidates,
      Independent macroArc label active s →
      (∀ marker ∈ selected, ∀ v ∈ s, CleanlyDominates macroArc label active marker.1 v) →
      s.card ≤ alpha selected) :
    (∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card) ≤
      (∑ v ∈ candidates, guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x) ∧
    minimumEdges (candidates.card * ((markers.card * candidates.card - (∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card) - residual) / candidates.card).choose (k + 1) +
        ((markers.card * candidates.card - (∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card) - residual) % candidates.card) *
          ((markers.card * candidates.card - (∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card) - residual) / candidates.card).choose k) totalAlpha +
      markers.card.choose (k + 1) * (∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card) ≤
      markers.card.choose (k + 1) * (∑ v ∈ candidates,
        guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x) := by
  classical
  set T := ∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card with hT
  set E := ∑ v ∈ candidates, (candidates.filter (DirectedConflict macroArc label internalArc active v)).card with hE
  set S := ∑ v ∈ candidates, guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x with hS
  have hES : E + T ≤ S := by
    rw [hE, hT, hS, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun v _ => lmb row macroArc label internalArc active candidates markers hdisj cutoff x hactive hhigh v)
  refine ⟨by omega, ?_⟩
  set D : M × B → Finset (M × B) := fun v => markers.filter fun m => pairedArc macroArc internalArc m v ∧ ¬ guardActive row cutoff x (pairedCheck label m v) with hD
  set C : Finset (M × B) → Finset (M × B) := fun sel => candidates.filter (fun v => sel ⊆ D v) with hC
  have hblow := blow (internalArc := internalArc) hinternal active candidates (markers.powersetCard (k+1)) C
    (fun _ _ => Finset.filter_subset _ _) alpha totalAlpha hpos halpha (by
      intro sel hsel t ht hind
      refine hcap sel hsel t (ht.trans (Finset.filter_subset _ _)) hind (fun m hm v hv => ?_)
      have h1 := ht hv
      simp only [hC, Finset.mem_filter] at h1
      have h2 := h1.2 hm
      simp only [hD, Finset.mem_filter] at h2
      exact cleandom row macroArc label internalArc active candidates cutoff x hactive m v h1.1 h2.2.1 h2.2.2)
  rw [Finset.card_powersetCard, ← hE] at hblow
  have hcount : ∑ sel ∈ markers.powersetCard (k+1), (C sel).card = ∑ v ∈ candidates, (D v).card.choose (k+1) := by
    have : ∀ v, (D v).card.choose (k+1) = ((markers.powersetCard (k+1)).filter (fun sel => sel ⊆ D v)).card := by
      intro v
      rw [← Finset.card_powersetCard]
      congr 1
      ext sel
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1.trans (Finset.filter_subset _ _), h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩
        exact ⟨h1, h2⟩
    simp only [this, hC, Finset.card_filter]
    exact Finset.sum_comm
  rw [hcount] at hblow
  set appear := markers.card * candidates.card - T - residual with happ
  have hsplit := count_split row macroArc label internalArc hcovers candidates markers hdisj cutoff x
  have hsum : appear ≤ ∑ v ∈ candidates, (D v).card := by
    have : markers.card * candidates.card ≤ (∑ v ∈ candidates, (D v).card) + T + residual := by
      refine le_trans hsplit ?_
      simp only [hD, hT]
      exact Nat.add_le_add_left hresidual _
    omega
  have hcop : candidates.card * (appear / candidates.card).choose (k+1) + (appear % candidates.card) * (appear / candidates.card).choose k
      ≤ ∑ v ∈ candidates, (D v).card.choose (k+1) := by
    rcases Nat.eq_zero_or_pos candidates.card with h0 | h0
    · have : appear = 0 := by rw [happ, h0]; simp
      rw [this, h0]; simp
    · refine csum candidates (fun v => (D v).card) k _ _ (le_of_lt (Nat.mod_lt _ h0)) ?_
      rw [Nat.div_add_mod]; exact hsum
  have h1 := le_trans (me_mono totalAlpha hpos hcop) hblow
  dsimp only at h1
  have h2 := Nat.mul_le_mul_left (markers.card.choose (k+1)) hES
  rw [Nat.mul_add] at h2
  omega

open Classical in
theorem degen {V : Type} (R : V → V → Prop) (hirr : ∀ v, ¬ R v v) (q alpha : ℕ) (n : ℕ) :
    ∀ s : Finset V, s.card ≤ n → (∀ v ∈ s, (s.filter (R v)).card ≤ q) →
      ∃ t ⊆ s, (∀ v ∈ t, ∀ w ∈ t, ¬ R v w) ∧ s.card ≤ (2 * q + 1) * t.card := by
  classical
  induction n with
  | zero =>
    intro s hs _
    exact ⟨∅, Finset.empty_subset _, by simp, by omega⟩
  | succ n ih =>
    intro s hs hout
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    have hsum : ∑ b ∈ s, (s.filter (fun a => R a b)).card = ∑ a ∈ s, (s.filter (R a)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have htot : ∑ v ∈ s, ((s.filter (R v)).card + (s.filter (fun a => R a v)).card) ≤ ∑ v ∈ s, 2 * q := by
      rw [Finset.sum_add_distrib, hsum]
      have : ∑ a ∈ s, (s.filter (R a)).card ≤ ∑ a ∈ s, q := Finset.sum_le_sum (fun a ha => hout a ha)
      rw [← Finset.mul_sum, two_mul]
      have h2 : ∑ _a ∈ s, q = q * ∑ _a ∈ s, 1 := by rw [Finset.mul_sum]; simp
      have h3 : q * ∑ _a ∈ s, 1 = ∑ _a ∈ s, q := h2.symm
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at this ⊢
      omega
    obtain ⟨v, hv, hdeg⟩ := Finset.exists_le_of_sum_le hne htot
    set N := insert v (s.filter (R v) ∪ s.filter (fun a => R a v)) with hN
    have hNc : N.card ≤ 2 * q + 1 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      have := Finset.card_union_le (s.filter (R v)) (s.filter (fun a => R a v))
      omega
    have hsub : s \ N ⊆ s := Finset.sdiff_subset
    have hlt : (s \ N).card ≤ n := by
      have : s \ N ⊆ s.erase v := by
        intro a ha
        rw [Finset.mem_sdiff] at ha
        exact Finset.mem_erase.2 ⟨fun e => ha.2 (e ▸ Finset.mem_insert_self _ _), ha.1⟩
      have := Finset.card_le_card this
      rw [Finset.card_erase_of_mem hv] at this
      omega
    obtain ⟨t, ht, hind, hc⟩ := ih (s \ N) hlt (by
      intro a ha
      refine le_trans (Finset.card_le_card ?_) (hout a (hsub ha))
      intro b hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨hsub hb.1, hb.2⟩)
    have hvt : v ∉ t := fun h => (Finset.mem_sdiff.1 (ht h)).2 (Finset.mem_insert_self _ _)
    have hnadj : ∀ w ∈ t, ¬ R v w ∧ ¬ R w v := by
      intro w hw
      have h := Finset.mem_sdiff.1 (ht hw)
      constructor
      · intro r; exact h.2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h.1, r⟩)))
      · intro r; exact h.2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h.1, r⟩)))
    refine ⟨insert v t, Finset.insert_subset hv (ht.trans hsub), ?_, ?_⟩
    · intro a ha b hb
      rcases Finset.mem_insert.1 ha with ha | ha <;> rcases Finset.mem_insert.1 hb with hb | hb
      · rw [ha, hb]; exact hirr v
      · rw [ha]; exact (hnadj b hb).1
      · rw [hb]; exact (hnadj a ha).2
      · exact hind a ha b hb
    · rw [Finset.card_insert_of_notMem hvt, Nat.mul_succ]
      have : s.card ≤ (s \ N).card + N.card := by
        have := Finset.card_le_card_sdiff_add_card (s := s) (t := N)
        omega
      omega

theorem _root_.solution
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hinternal : CoversPairs internalArc) (hcovers : CoversPairs (pairedArc macroArc internalArc))
    (active : M × B → Bool) (candidates markers : Finset (M × B))
    (hdisj : Disjoint candidates markers) (cutoff alpha beta q residual : ℕ)
    (ha : 0 < alpha) (hb : 0 < beta) (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ candidates, passes row cutoff (socketInput x (v, active v)))
    (hhigh : ∀ v ∈ markers, ∀ b, passes row cutoff (socketInput x (v, b)))
    (hbudget : ∀ v ∈ candidates,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x ≤ q)
    (hresidual : (∑ v ∈ markers,
      (failedIntoCandidates row macroArc label internalArc candidates cutoff x v).card) ≤ residual)
    (hordinary : ∀ t ⊆ candidates, Independent macroArc label active t → t.card ≤ alpha)
    (hmarked : ∀ marker ∈ markers, ∀ t ⊆ candidates, Independent macroArc label active t →
      (∀ v ∈ t, CleanlyDominates macroArc label active marker.1 v) → t.card ≤ beta) :
    markerQuadratic alpha beta q candidates.card markers.card residual  := by
  classical
  unfold markerQuadratic
  set T := ∑ v ∈ candidates, (markers.filter (pairedArc macroArc internalArc v)).card with hT
  set E := ∑ v ∈ candidates, (candidates.filter (DirectedConflict macroArc label internalArc active v)).card with hE
  have hES : E + T ≤ q * candidates.card := by
    rw [hE, hT, ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun v hv => le_trans (lmb row macroArc label internalArc active candidates markers hdisj cutoff x hactive hhigh v) (hbudget v hv))
  have hblow := blow (internalArc := internalArc) hinternal active candidates (Finset.univ : Finset Unit) (fun _ => candidates)
    (fun _ _ => Finset.Subset.refl _) (fun _ => alpha) alpha ha (by simp) (fun _ _ t ht hind => hordinary t ht hind)
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.card_singleton, one_mul] at hblow
  rw [← hE] at hblow
  have hquad : candidates.card ^ 2 ≤ alpha * (candidates.card + 2 * E) := by
    refine le_trans ?_ (Nat.mul_le_mul_left alpha (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hblow) _))
    unfold minimumEdges
    have h1 := Nat.div_add_mod candidates.card alpha
    have h2 := Nat.mod_lt candidates.card ha
    set n := candidates.card
    set a := n / alpha
    set b := n % alpha
    have c := choose2_cast a
    have key : n + 2 * (alpha * a.choose 2 + b * a) = alpha * (a * a) + 2 * a * b + b := by
      rw [← h1, ← c]; ring
    rw [key, ← h1]
    have : b * b ≤ alpha * b := Nat.mul_le_mul_right _ (le_of_lt h2)
    nlinarith
  have hm : markers.card * candidates.card ≤ markers.card * ((2 * q + 1) * beta) + T +
      (∑ m ∈ markers, (candidates.filter fun v => pairedArc macroArc internalArc m v ∧
            guardActive row cutoff x (pairedCheck label m v)).card) := by
    have hone : ∀ marker ∈ markers, candidates.card ≤ (2 * q + 1) * beta +
        (candidates.filter fun v => pairedArc macroArc internalArc v marker).card +
        (candidates.filter fun v => pairedArc macroArc internalArc marker v ∧
            guardActive row cutoff x (pairedCheck label marker v)).card := by
      intro marker hmk
      have hnot : marker ∉ candidates := fun h => Finset.disjoint_left.1 hdisj h hmk
      set clean := candidates.filter (fun v => pairedArc macroArc internalArc marker v ∧
        ¬ guardActive row cutoff x (pairedCheck label marker v)) with hcl
      have hsubc : clean ⊆ candidates := Finset.filter_subset _ _
      have hpart : candidates.card ≤ clean.card +
          (candidates.filter fun v => pairedArc macroArc internalArc v marker).card +
          (candidates.filter fun v => pairedArc macroArc internalArc marker v ∧
            guardActive row cutoff x (pairedCheck label marker v)).card := by
        refine le_trans (Finset.card_le_card (t := clean ∪
            (candidates.filter fun v => pairedArc macroArc internalArc v marker) ∪
            (candidates.filter fun v => pairedArc macroArc internalArc marker v ∧
            guardActive row cutoff x (pairedCheck label marker v))) ?_)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        intro v hv
        have hne : marker ≠ v := fun e => hnot (e ▸ hv)
        simp only [hcl, Finset.mem_union, Finset.mem_filter]
        rcases hcovers marker v hne with h | h
        · by_cases hact : guardActive row cutoff x (pairedCheck label marker v)
          · exact Or.inr ⟨hv, h, hact⟩
          · exact Or.inl (Or.inl ⟨hv, h, hact⟩)
        · exact Or.inl (Or.inr ⟨hv, h⟩)
      obtain ⟨t, ht, hind, hc⟩ := degen (DirectedConflict macroArc label internalArc active)
        (dcirr macroArc label internalArc active) q beta clean.card clean le_rfl (by
          intro v hv
          have h1 : (candidates.filter (DirectedConflict macroArc label internalArc active v)).card ≤ q := by
            have := lmb row macroArc label internalArc active candidates markers hdisj cutoff x hactive hhigh v
            have := hbudget v (hsubc hv)
            omega
          refine le_trans (Finset.card_le_card ?_) h1
          intro w hw
          rw [Finset.mem_filter] at hw ⊢
          exact ⟨hsubc hw.1, hw.2⟩)
      have hbb : t.card ≤ beta := by
        refine hmarked marker hmk t (ht.trans hsubc) (fun a ha' b hb' h => ?_) (fun v hv => ?_)
        · rcases chd hinternal active h with h | h
          · exact hind a ha' b hb' h
          · exact hind b hb' a ha' h
        · have := ht hv
          rw [hcl, Finset.mem_filter] at this
          exact cleandom row macroArc label internalArc active candidates cutoff x hactive marker v this.1 this.2.1 this.2.2
      have := le_trans hc (Nat.mul_le_mul_left (2 * q + 1) hbb)
      omega
    have hs := Finset.sum_le_sum hone
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hs
    have hdc : ∑ marker ∈ markers, (candidates.filter fun v => pairedArc macroArc internalArc v marker).card = T := by
      rw [hT]
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hdc] at hs
    exact hs
  have hres : (∑ m ∈ markers, (candidates.filter fun v => pairedArc macroArc internalArc m v ∧
      guardActive row cutoff x (pairedCheck label m v)).card) ≤ residual := hresidual
  have hX : markers.card * (candidates.card - (2 * q + 1) * beta) - residual ≤ T := by
    rw [Nat.mul_sub]; omega
  have h3 := Nat.mul_le_mul_left (2 * alpha) hX
  have h4 := Nat.mul_le_mul_left (2 * alpha) hES
  nlinarith


