-- Prove2me | solution 1 for DynEdgeOrient.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T14:17:08.182485+00:00
-- url     : https://prove2.me/submissions/a82d73b7-e9ef-4bb2-a297-bfc6a2a446f0

import Mathlib
import Definitions.hex_e9.hex_f8.Def_DynEdgeOrient_NodeQuantities
import Definitions.hex_ce.hex_b7.Def_DynEdgeOrient_Orientation

namespace Sol_DEO_5_4

open DynEdgeOrient

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- The predicate defining `closure`. -/
def ClosedP (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ T : Finset V) : Prop :=
  S₀ ⊆ T ∧ ∀ v, v ∉ T → ∃ t ∈ Finset.Icc lo hi, (edgesBetween ends (G t) {v} T).card < 2 * α

lemma edgesBetween_mono (ends : E → V × V) (F : Finset E) (v : V) {T T' : Finset V}
    (h : T ⊆ T') : edgesBetween ends F {v} T ⊆ edgesBetween ends F {v} T' := by
  intro e
  simp only [edgesBetween, Finset.mem_filter, Finset.mem_singleton]
  rintro ⟨he, h1 | h2⟩
  · exact ⟨he, Or.inl ⟨h1.1, h h1.2⟩⟩
  · exact ⟨he, Or.inr ⟨h h2.1, h2.2⟩⟩

lemma closedP_inter (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ : Finset V)
    {T₁ T₂ : Finset V} (h₁ : ClosedP ends G α lo hi S₀ T₁) (h₂ : ClosedP ends G α lo hi S₀ T₂) :
    ClosedP ends G α lo hi S₀ (T₁ ⊓ T₂) := by
  refine ⟨Finset.subset_inter h₁.1 h₂.1, fun v hv => ?_⟩
  rw [Finset.inf_eq_inter, Finset.mem_inter, not_and_or] at hv
  rcases hv with hv | hv
  · obtain ⟨t, ht, hc⟩ := h₁.2 v hv
    exact ⟨t, ht, lt_of_le_of_lt (Finset.card_le_card
      (edgesBetween_mono ends _ v (by rw [Finset.inf_eq_inter]; exact Finset.inter_subset_left))) hc⟩
  · obtain ⟨t, ht, hc⟩ := h₂.2 v hv
    exact ⟨t, ht, lt_of_le_of_lt (Finset.card_le_card
      (edgesBetween_mono ends _ v (by rw [Finset.inf_eq_inter]; exact Finset.inter_subset_right))) hc⟩

lemma closure_closed (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ : Finset V) :
    ClosedP ends G α lo hi S₀ (DynEdgeOrient.closure ends G α lo hi S₀) := by
  unfold DynEdgeOrient.closure
  have key : ∀ s : Finset (Finset V), (∀ T ∈ s, ClosedP ends G α lo hi S₀ T) →
      ClosedP ends G α lo hi S₀ (s.inf id) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨by simp, fun v hv => ?_⟩
      simp at hv
    | insert a s ha ih =>
      intro h
      rw [Finset.inf_insert]
      exact closedP_inter ends G α lo hi S₀ (h a (Finset.mem_insert_self _ _))
        (ih fun T hT => h T (Finset.mem_insert_of_mem hT))
  apply key
  intro T hT
  exact (Finset.mem_filter.1 hT).2

lemma closure_le (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ T : Finset V)
    (h : ClosedP ends G α lo hi S₀ T) : DynEdgeOrient.closure ends G α lo hi S₀ ⊆ T := by
  unfold DynEdgeOrient.closure
  exact Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

lemma subset_closure (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ : Finset V) :
    S₀ ⊆ closure ends G α lo hi S₀ := (closure_closed ends G α lo hi S₀).1

/-- Edges not entirely inside a total set do not change during its window. -/
lemma filter_const (ends : E → V × V) (G : ℕ → Finset E) {R : Finset V} {lo hi : ℕ}
    (hT : IsTotal ends G R lo hi) (P : E → Prop) [DecidablePred P]
    (hP : ∀ e, P e → ¬((ends e).1 ∈ R ∧ (ends e).2 ∈ R)) :
    ∀ t, lo ≤ t → t ≤ hi → (G t).filter P = (G lo).filter P := by
  intro t hlo
  induction t, hlo using Nat.le_induction with
  | base => intro _; rfl
  | succ t hlt ih =>
    intro hthi
    rw [← ih (by omega)]
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hp⟩
      refine ⟨?_, hp⟩
      by_contra hne
      exact hP e hp (hT t hlt (by omega) e (Finset.mem_symmDiff.2 (Or.inr ⟨he, hne⟩)))
    · rintro ⟨he, hp⟩
      refine ⟨?_, hp⟩
      by_contra hne
      exact hP e hp (hT t hlt (by omega) e (Finset.mem_symmDiff.2 (Or.inl ⟨he, hne⟩)))

lemma between_const (ends : E → V × V) (G : ℕ → Finset E) {R : Finset V} {lo hi : ℕ}
    (hT : IsTotal ends G R lo hi) {v : V} (hv : v ∉ R) :
    ∀ t, lo ≤ t → t ≤ hi → edgesBetween ends (G t) {v} R = edgesBetween ends (G lo) {v} R := by
  unfold edgesBetween
  apply filter_const ends G hT
  rintro e h ⟨h1, h2⟩
  simp only [Finset.mem_singleton] at h
  rcases h with h | h
  · exact hv (h.1 ▸ h1)
  · exact hv (h.2 ▸ h2)

lemma between_add_le (ends : E → V × V) (F : Finset E) (T : Finset V) {v : V} (hv : v ∉ T) :
    (edgesIn ends F T).card + (edgesBetween ends F {v} T).card ≤
      (edgesIn ends F (insert v T)).card := by
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro e
    simp only [edgesIn, edgesBetween, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
      Finset.mem_insert]
    tauto
  · rw [Finset.disjoint_left]
    intro e
    simp only [edgesIn, edgesBetween, Finset.mem_filter, Finset.mem_singleton]
    rintro ⟨_, h1, h2⟩ ⟨_, h | h⟩
    · exact hv (h.1 ▸ h1)
    · exact hv (h.2 ▸ h2)

lemma total_all (ends : E → V × V) (G : ℕ → Finset E) (α : ℕ) :
    ∀ ℓ q, IsTotal ends G (hierS ends G α ℓ q) (winLo ℓ q) (winHi ℓ q) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro q t h1 h2 e he
    simp only [winLo, winHi, pow_zero, mul_one] at h1 h2
    have : t = q := by omega
    subst this
    simp only [hierS, leafSet]
    constructor
    · exact Finset.mem_biUnion.2 ⟨e, he, by simp⟩
    · exact Finset.mem_biUnion.2 ⟨e, he, by simp⟩
  | succ ℓ ih =>
    intro q t h1 h2 e he
    rw [hierS]
    have hsub := subset_closure ends G α (winLo (ℓ + 1) q) (winHi (ℓ + 1) q)
      (hierS ends G α ℓ (2 * q) ∪ hierS ends G α ℓ (2 * q + 1))
    simp only [winLo, winHi, pow_succ] at h1 h2
    by_cases ht : t < (2 * q + 1) * 2 ^ ℓ
    · have := ih (2 * q) t (by simp only [winLo]; nlinarith) (by simp only [winHi]; exact ht) e he
      exact ⟨hsub (Finset.mem_union_left _ this.1), hsub (Finset.mem_union_left _ this.2)⟩
    · have := ih (2 * q + 1) t (by simp only [winLo]; omega)
        (by simp only [winHi]; nlinarith) e he
      exact ⟨hsub (Finset.mem_union_right _ this.1), hsub (Finset.mem_union_right _ this.2)⟩

lemma closure_NI (ends : E → V × V) (G : ℕ → Finset E) (α lo hi : ℕ) (S₀ : Finset V)
    (hT : IsTotal ends G (DynEdgeOrient.closure ends G α lo hi S₀) lo hi) :
    IsNearlyIsolated ends G α (DynEdgeOrient.closure ends G α lo hi S₀) lo hi := by
  intro v hv t h1 h2
  obtain ⟨t0, ht0, hc⟩ := (closure_closed ends G α lo hi S₀).2 v hv
  rw [Finset.mem_Icc] at ht0
  rw [between_const ends G hT hv t h1 h2]
  rw [between_const ends G hT hv t0 ht0.1 ht0.2] at hc
  exact hc

lemma leaf_NI (ends : E → V × V) (hends : ∀ e, (ends e).1 ≠ (ends e).2) (α K : ℕ)
    (G : ℕ → Finset E) (hdyn : IsDynamic G (2 ^ K)) (harb : ArbPreserving ends G (2 ^ K) α)
    (q : ℕ) (hq : q < 2 ^ K) :
    IsNearlyIsolated ends G α (hierS ends G α 0 q) (winLo 0 q) (winHi 0 q) := by
  have hT := total_all ends G α 0 q
  intro v hv t h1 h2
  simp only [winLo, winHi, pow_zero, mul_one] at h1 h2 hT
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 (hdyn q hq)
  have hS : hierS ends G α 0 q = {(ends e).1, (ends e).2} := by
    simp only [hierS, leafSet, he, Finset.singleton_biUnion]
  have hmem : e ∈ symmDiff (G q) (G (q + 1)) := by rw [he]; exact Finset.mem_singleton_self e
  -- a time `s ∈ {q, q+1}` where `e` is present
  obtain ⟨s, hs1, hs2, hes⟩ : ∃ s, q ≤ s ∧ s ≤ q + 1 ∧ e ∈ G s := by
    rcases Finset.mem_symmDiff.1 hmem with h | h
    · exact ⟨q, le_refl _, by omega, h.1⟩
    · exact ⟨q + 1, by omega, le_refl _, h.1⟩
  rw [between_const ends G hT hv t h1 h2, ← between_const ends G hT hv s hs1 hs2]
  have hadd := between_add_le ends (G s) (hierS ends G α 0 q) hv
  have harbs := harb s (by omega) (insert v (hierS ends G α 0 q))
  have hcard : (insert v (hierS ends G α 0 q)).card = 3 := by
    rw [Finset.card_insert_of_notMem hv, hS, Finset.card_pair (hends e)]
  have hin : 1 ≤ (edgesIn ends (G s) (hierS ends G α 0 q)).card := by
    apply Finset.card_pos.2
    refine ⟨e, ?_⟩
    simp only [edgesIn, Finset.mem_filter, hS, Finset.mem_insert, Finset.mem_singleton]
    simp [hes]
  rw [hcard] at harbs
  omega

theorem special (ends : E → V × V) (hends : ∀ e, (ends e).1 ≠ (ends e).2) (α K : ℕ)
    (G : ℕ → Finset E) (hdyn : IsDynamic G (2 ^ K)) (harb : ArbPreserving ends G (2 ^ K) α) :
    IsSpecial ends G α K := by
  intro ℓ hℓ q hq
  refine ⟨total_all ends G α ℓ q, ?_⟩
  cases ℓ with
  | zero => exact leaf_NI ends hends α K G hdyn harb q (by simpa using hq)
  | succ m =>
    have hT := total_all ends G α (m + 1) q
    rw [hierS] at hT ⊢
    exact closure_NI ends G α _ _ _ hT


lemma tail_head_ends (ends : E → V × V) (σ : E → Bool) (e : E) :
    ((ends e).1 = tail ends σ e ∧ (ends e).2 = head ends σ e) ∨
    ((ends e).1 = head ends σ e ∧ (ends e).2 = tail ends σ e) := by
  unfold tail head
  cases σ e <;> simp

/-- The generic counting bound. -/
lemma count_bound (ends : E → V × V) (F : Finset E) (σ : E → Bool) (α : ℕ)
    (S P Q : Finset V) (hPS : P ⊆ S)
    (hdeg : ∀ v ∈ S, outDegIn ends F S σ v ≤ 5 * α - 2)
    (hNI : ∀ x, x ∉ P → (edgesBetween ends F {x} P).card < 2 * α) :
    dirCount ends F σ P (S \ P) ≤
      (5 * α - 2) * (P ∩ Q).card + 2 * α * (S \ (P ∪ Q)).card +
        (edgesBetween ends F (P \ (P ∩ Q)) (Q \ (P ∩ Q))).card := by
  set D1 := (edgesIn ends F S).filter (fun e => tail ends σ e ∈ P ∩ Q)
  set D2 := edgesBetween ends F (P \ (P ∩ Q)) (Q \ (P ∩ Q))
  set D3 := F.filter (fun e => tail ends σ e ∈ P ∧ head ends σ e ∈ S \ (P ∪ Q))
  have hsub : F.filter (fun e => tail ends σ e ∈ P ∧ head ends σ e ∈ S \ P) ⊆ D1 ∪ D2 ∪ D3 := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_sdiff] at he
    obtain ⟨heF, ht, hh, hnp⟩ := he
    simp only [D1, D2, D3, Finset.mem_union, Finset.mem_filter, edgesIn, edgesBetween,
      Finset.mem_sdiff, Finset.mem_inter]
    have hts := hPS ht
    by_cases hq : tail ends σ e ∈ Q
    · left; left
      refine ⟨⟨heF, ?_⟩, ht, hq⟩
      rcases tail_head_ends ends σ e with h | h <;> rw [h.1, h.2] <;> tauto
    · by_cases hq' : head ends σ e ∈ Q
      · left; right
        refine ⟨heF, ?_⟩
        rcases tail_head_ends ends σ e with h | h <;> rw [h.1, h.2] <;> tauto
      · right
        exact ⟨heF, ht, hh, by tauto⟩
  have h1 : D1.card ≤ (5 * α - 2) * (P ∩ Q).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := D1) (f := fun e => tail ends σ e) (t := P ∩ Q)
      (fun e he => (Finset.mem_filter.1 he).2)]
    rw [mul_comm]
    apply Finset.sum_le_card_nsmul
    intro v hv
    have := hdeg v (hPS (Finset.mem_inter.1 hv).1)
    refine le_trans (Finset.card_le_card ?_) this
    intro e he
    simp only [D1, Finset.mem_filter] at he
    simp only [outDegIn, outDeg, Finset.mem_filter] at *
    exact ⟨he.1.1, he.2⟩
  have h3 : D3.card ≤ 2 * α * (S \ (P ∪ Q)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := D3) (f := fun e => head ends σ e) (t := S \ (P ∪ Q))
      (fun e he => (Finset.mem_filter.1 he).2.2)]
    rw [mul_comm]
    apply Finset.sum_le_card_nsmul
    intro x hx
    have hxP : x ∉ P := by
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx; tauto
    refine le_trans (Finset.card_le_card ?_) (hNI x hxP).le
    intro e he
    simp only [D3, Finset.mem_filter] at he
    obtain ⟨⟨heF, ht, -⟩, hx'⟩ := he
    simp only [edgesBetween, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨heF, ?_⟩
    rcases tail_head_ends ends σ e with h | h <;> rw [h.1, h.2] <;> subst hx' <;> tauto
  unfold dirCount
  calc _ ≤ (D1 ∪ D2 ∪ D3).card := Finset.card_le_card hsub
    _ ≤ (D1 ∪ D2).card + D3.card := Finset.card_union_le _ _
    _ ≤ D1.card + D2.card + D3.card := by gcongr; exact Finset.card_union_le _ _
    _ ≤ _ := by omega

lemma between_comm (ends : E → V × V) (F : Finset E) (A B : Finset V) :
    edgesBetween ends F A B = edgesBetween ends F B A := by
  ext e; simp only [edgesBetween, Finset.mem_filter]; tauto

lemma Y_le (α y : ℕ) : (5 * α - 2) * y ≤ 5 * (α * y) := by
  rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem parts (ends : E → V × V) (hends : ∀ e, (ends e).1 ≠ (ends e).2) (α K : ℕ)
    (G : ℕ → Finset E) (hdyn : IsDynamic G (2 ^ K)) (harb : ArbPreserving ends G (2 ^ K) α)
    (m q : ℕ) (hm : m + 1 ≤ K) (hq : q < 2 ^ (K - (m + 1))) :
    (∀ σ : E → Bool,
      (∀ v ∈ hierS ends G α (m + 1) q,
        outDegIn ends (G (winLo (m + 1) q)) (hierS ends G α (m + 1) q) σ v ≤ 5 * α - 2) →
      dirCount ends (G (winLo (m + 1) q)) σ (child₁ ends G α (m + 1) q)
          (hierS ends G α (m + 1) q \ child₁ ends G α (m + 1) q) ≤
        5 * Gamma ends G α (m + 1) q) ∧
    (∀ σ : E → Bool,
      (∀ v ∈ hierS ends G α (m + 1) q,
        outDegIn ends (G (winMid (m + 1) q)) (hierS ends G α (m + 1) q) σ v ≤ 5 * α - 2) →
      dirCount ends (G (winMid (m + 1) q)) σ (child₂ ends G α (m + 1) q)
          (hierS ends G α (m + 1) q \ child₂ ends G α (m + 1) q) ≤
        5 * Gamma ends G α (m + 1) q) := by
  have hc1 : child₁ ends G α (m + 1) q = hierS ends G α m (2 * q) := by simp [child₁]
  have hc2 : child₂ ends G α (m + 1) q = hierS ends G α m (2 * q + 1) := by simp [child₂]
  have hSub := subset_closure ends G α (winLo (m + 1) q) (winHi (m + 1) q)
      (hierS ends G α m (2 * q) ∪ hierS ends G α m (2 * q + 1))
  have hS : hierS ends G α (m + 1) q = DynEdgeOrient.closure ends G α (winLo (m + 1) q)
      (winHi (m + 1) q) (hierS ends G α m (2 * q) ∪ hierS ends G α m (2 * q + 1)) := by
    rw [hierS]
  have hP1 : child₁ ends G α (m + 1) q ⊆ hierS ends G α (m + 1) q := by
    rw [hc1, hS]; exact Finset.union_subset_left hSub
  have hP2 : child₂ ends G α (m + 1) q ⊆ hierS ends G α (m + 1) q := by
    rw [hc2, hS]; exact Finset.union_subset_right hSub
  have hpow : 2 ^ (K - m) = 2 * 2 ^ (K - (m + 1)) := by
    rw [← pow_succ']; congr 1; omega
  have hsp := special ends hends α K G hdyn harb
  have hsp1 := hsp m (by omega) (2 * q) (by omega)
  have hsp2 := hsp m (by omega) (2 * q + 1) (by omega)
  have hlo : winLo m (2 * q) = winLo (m + 1) q := by
    simp only [winLo, pow_succ]; ring
  have hmid1 : winHi m (2 * q) = winMid (m + 1) q := by
    simp [winHi, winMid]
  have hmid2 : winLo m (2 * q + 1) = winMid (m + 1) q := by
    simp [winLo, winMid]
  have hmidge : winLo (m + 1) q ≤ winMid (m + 1) q := by
    rw [← hlo, ← hmid1]; simp only [winLo, winHi]; nlinarith [Nat.one_le_two_pow (n := m)]
  constructor
  · intro σ hdeg
    have hNI : ∀ x, x ∉ child₁ ends G α (m + 1) q →
        (edgesBetween ends (G (winLo (m + 1) q)) {x} (child₁ ends G α (m + 1) q)).card < 2 * α := by
      intro x hx
      rw [hc1] at hx ⊢
      exact hsp1.2 x hx _ hlo.le (by omega)
    have := count_bound ends (G (winLo (m + 1) q)) σ α _ _ (child₂ ends G α (m + 1) q) hP1 hdeg hNI
    have hy := Y_le α (Yset ends G α (m + 1) q).card
    unfold Gamma crossAB Aset Bset Yset Xset
    unfold Yset at hy
    nlinarith
  · intro σ hdeg
    have hNI : ∀ x, x ∉ child₂ ends G α (m + 1) q →
        (edgesBetween ends (G (winMid (m + 1) q)) {x} (child₂ ends G α (m + 1) q)).card < 2 * α := by
      intro x hx
      rw [hc2] at hx ⊢
      exact hsp2.2 x hx _ hmid2.le (by rw [← hmid2]; simp only [winLo, winHi]; exact Nat.mul_le_mul_right _ (by omega))
    have := count_bound ends (G (winMid (m + 1) q)) σ α _ _ (child₁ ends G α (m + 1) q) hP2 hdeg hNI
    -- the crossing edges do not change during the first child's window
    have hconst : edgesBetween ends (G (winMid (m + 1) q))
        (child₂ ends G α (m + 1) q \ (child₂ ends G α (m + 1) q ∩ child₁ ends G α (m + 1) q))
        (child₁ ends G α (m + 1) q \ (child₂ ends G α (m + 1) q ∩ child₁ ends G α (m + 1) q)) =
        edgesBetween ends (G (winLo (m + 1) q)) (Aset ends G α (m + 1) q)
          (Bset ends G α (m + 1) q) := by
      rw [between_comm]
      have hT := hsp1.1
      unfold edgesBetween Aset Bset Yset
      rw [Finset.inter_comm (child₂ ends G α (m + 1) q)]
      have key := filter_const ends G hT
        (fun e => ((ends e).1 ∈ child₁ ends G α (m + 1) q \
              (child₁ ends G α (m + 1) q ∩ child₂ ends G α (m + 1) q) ∧
            (ends e).2 ∈ child₂ ends G α (m + 1) q \
              (child₁ ends G α (m + 1) q ∩ child₂ ends G α (m + 1) q)) ∨
          ((ends e).1 ∈ child₂ ends G α (m + 1) q \
              (child₁ ends G α (m + 1) q ∩ child₂ ends G α (m + 1) q) ∧
            (ends e).2 ∈ child₁ ends G α (m + 1) q \
              (child₁ ends G α (m + 1) q ∩ child₂ ends G α (m + 1) q)))
        (by
          intro e h hin
          rw [← hc1] at hin
          simp only [Finset.mem_sdiff, Finset.mem_inter] at h
          tauto)
        (winMid (m + 1) q) (by rw [hlo]; exact hmidge) hmid1.ge
      rw [key, hlo]
    rw [hconst, Finset.inter_comm, Finset.union_comm] at this
    have hy := Y_le α (Yset ends G α (m + 1) q).card
    unfold Gamma crossAB Xset
    unfold Yset at hy ⊢
    nlinarith

end Sol_DEO_5_4

open DynEdgeOrient in
theorem solution :
    ∃ C : ℝ, ∀ (V E : Type*) [Fintype V] [DecidableEq V] [DecidableEq E]
      (ends : E → V × V) (_ : ∀ e, (ends e).1 ≠ (ends e).2) (α K : ℕ) (G : ℕ → Finset E),
      IsDynamic G (2 ^ K) → ArbPreserving ends G (2 ^ K) α →
      ∀ ℓ q, 1 ≤ ℓ → ℓ ≤ K → q < 2 ^ (K - ℓ) →
        (∀ σ : E → Bool,
          (∀ v ∈ hierS ends G α ℓ q,
            outDegIn ends (G (winLo ℓ q)) (hierS ends G α ℓ q) σ v ≤ 5 * α - 2) →
          (dirCount ends (G (winLo ℓ q)) σ (child₁ ends G α ℓ q)
              (hierS ends G α ℓ q \ child₁ ends G α ℓ q) : ℝ) ≤
            C * Gamma ends G α ℓ q) ∧
        (∀ σ : E → Bool,
          (∀ v ∈ hierS ends G α ℓ q,
            outDegIn ends (G (winMid ℓ q)) (hierS ends G α ℓ q) σ v ≤ 5 * α - 2) →
          (dirCount ends (G (winMid ℓ q)) σ (child₂ ends G α ℓ q)
              (hierS ends G α ℓ q \ child₂ ends G α ℓ q) : ℝ) ≤
            C * Gamma ends G α ℓ q) := by
  refine ⟨5, ?_⟩
  intro V E _ _ _ ends hends α K G hdyn harb ℓ q h1 hK hq
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨hA, hB⟩ := Sol_DEO_5_4.parts ends hends α K G hdyn harb m q hK hq
  constructor
  · intro σ hσ
    exact_mod_cast hA σ hσ
  · intro σ hσ
    exact_mod_cast hB σ hσ
