-- Prove2me | solution 1 for OnlineSteinitz.Reduction.router_finite_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:41:08.928501+00:00
-- url     : https://prove2.me/submissions/7f736d69-fef6-499e-82c1-e27175be9697

import Definitions.hex_5c.hex_a3.Def_OnlineSteinitz_Reduction_Analysis

open scoped BigOperators
namespace OnlineSteinitz.Reduction
namespace RMeasAux

theorem leftSize_lt {m : ℕ} (h : ¬ m ≤ 1) : leftSize m < m := by unfold leftSize; omega
theorem rightSize_lt {m : ℕ} (h : ¬ m ≤ 1) : rightSize m < m := by unfold rightSize; omega
theorem left_add_right (m : ℕ) : leftSize m + rightSize m = m := by unfold leftSize rightSize; omega

theorem internalRaw_succ {fuel a m : ℕ} (h : ¬ m ≤ 1) :
    internalRaw (fuel + 1) a m = {(a, m)} ∪ internalRaw fuel a (leftSize m) ∪
      internalRaw fuel (a + leftSize m) (rightSize m) := by
  rw [internalRaw, if_neg h]

theorem mem_internalRaw {fuel a m b m' : ℕ} (h : (b, m') ∈ internalRaw fuel a m) :
    a ≤ b ∧ b + m' ≤ a + m ∧ m' ≤ m ∧ (m' = m → b = a) ∧ 2 ≤ m' := by
  induction fuel generalizing a m with
  | zero => simp [internalRaw] at h
  | succ f ih =>
    by_cases hm : m ≤ 1
    · simp [internalRaw, hm] at h
    · rw [internalRaw_succ hm] at h
      simp only [Finset.mem_union, Finset.mem_singleton, Prod.mk.injEq] at h
      have h1 := leftSize_lt hm
      have h2 := rightSize_lt hm
      have h3 := left_add_right m
      rcases h with (⟨rfl, rfl⟩ | h) | h
      · refine ⟨by omega, by omega, by omega, fun _ => rfl, by omega⟩
      · have := ih h
        refine ⟨by omega, by omega, by omega, fun _ => by omega, by omega⟩
      · have := ih h
        refine ⟨by omega, by omega, by omega, fun _ => by omega, by omega⟩

theorem self_mem_internalRaw {fuel a m : ℕ} (h : ¬ m ≤ 1) :
    (a, m) ∈ internalRaw (fuel + 1) a m := by
  rw [internalRaw_succ h]; simp

theorem left_sub {fuel a m : ℕ} (h : ¬ m ≤ 1) :
    internalRaw fuel a (leftSize m) ⊆ internalRaw (fuel + 1) a m := by
  rw [internalRaw_succ h]; intro p hp; simp [hp]

theorem right_sub {fuel a m : ℕ} (h : ¬ m ≤ 1) :
    internalRaw fuel (a + leftSize m) (rightSize m) ⊆ internalRaw (fuel + 1) a m := by
  rw [internalRaw_succ h]; intro p hp; simp [hp]

theorem nodeKey_fst {T a m : ℕ} (h : a ≤ T) : (nodeKey T a m).1.val = a := by
  simp [nodeKey, Fin.val_ofNat, Nat.mod_eq_of_lt (show a < T + 1 by omega)]

theorem nodeKey_snd {T a m : ℕ} (h : m ≤ T) : (nodeKey T a m).2.val = m := by
  simp [nodeKey, Fin.val_ofNat, Nat.mod_eq_of_lt (show m < T + 1 by omega)]

theorem descend_frame {T : ℕ} {E Ω : Type*} (rules : Node T → Signer E Ω)
    (tapes : Node T → Ω) (x : E) : ∀ (fuel a m : ℕ) (H : Node T → List (Visit E)) (w : Node T),
    (∀ p ∈ internalRaw fuel a m, nodeKey T p.1 p.2 ≠ w) →
    (descend rules tapes fuel a m H x).2 w = H w := by
  intro fuel
  induction fuel with
  | zero => intro a m H w _; simp [descend]
  | succ f ih =>
    intro a m H w hw
    by_cases hm : m ≤ 1
    · simp [descend, hm]
    · have hne : nodeKey T a m ≠ w := hw (a, m) (self_mem_internalRaw hm)
      simp only [descend, hm, if_false]
      split
      · rw [ih _ _ _ _ (fun p hp => hw p (left_sub hm hp))]
        exact Function.update_of_ne hne.symm _ _
      · rw [ih _ _ _ _ (fun p hp => hw p (right_sub hm hp))]
        exact Function.update_of_ne hne.symm _ _

section FMsec
variable {α : Type*} [MeasurableSpace α]

/-- Finite range and measurable fibers. -/
def FM {β : Type*} (f : α → β) : Prop :=
  (Set.range f).Finite ∧ ∀ b, MeasurableSet (f ⁻¹' {b})

theorem FM.preimage {β : Type*} {f : α → β} (hf : FM f) (S : Set β) :
    MeasurableSet (f ⁻¹' S) := by
  have : f ⁻¹' S = ⋃ b ∈ S ∩ Set.range f, f ⁻¹' {b} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨f a, ⟨h, a, rfl⟩, rfl⟩, fun ⟨b, ⟨hb, _⟩, hab⟩ => hab ▸ hb⟩
  rw [this]
  exact (hf.1.subset Set.inter_subset_right).measurableSet_biUnion (fun b _ => hf.2 b)

theorem FM.comp {β γ : Type*} {f : α → β} (hf : FM f) (g : β → γ) :
    FM (fun a => g (f a)) := by
  refine ⟨(hf.1.image g).subset ?_, fun c => hf.preimage (g ⁻¹' {c})⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨f a, ⟨a, rfl⟩, rfl⟩

theorem FM.pair {β γ : Type*} {f : α → β} {g : α → γ} (hf : FM f) (hg : FM g) :
    FM (fun a => (f a, g a)) := by
  refine ⟨(hf.1.prod hg.1).subset ?_, fun p => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, ⟨a, rfl⟩⟩
  · have : (fun a => (f a, g a)) ⁻¹' {p} = f ⁻¹' {p.1} ∩ g ⁻¹' {p.2} := by
      ext a
      simp [Prod.ext_iff]
    rw [this]
    exact (hf.2 _).inter (hg.2 _)

theorem FM.const {β : Type*} (c : β) : FM (fun _ : α => c) := by
  refine ⟨(Set.finite_singleton c).subset ?_, fun b => ?_⟩
  · rintro _ ⟨a, rfl⟩; rfl
  · by_cases h : c = b
    · subst h; simp
    · have : (fun _ : α => c) ⁻¹' {b} = ∅ := by ext a; simp [h]
      rw [this]; exact MeasurableSet.empty

theorem FM.ite {β : Type*} {c : α → Bool} {f g : α → β} (hc : FM c) (hf : FM f) (hg : FM g) :
    FM (fun a => if c a = true then f a else g a) :=
  (hc.pair (hf.pair hg)).comp (fun p => if p.1 = true then p.2.1 else p.2.2)

end FMsec

theorem FM.signer {ι Ω E : Type*} [MeasurableSpace Ω] (u : ι) (rule : Signer E Ω)
    (hr : MeasurableSigner rule) {H : (ι → Ω) → ProposalHistory E} {X : (ι → Ω) → E}
    (hH : FM H) (hX : FM X) : FM (fun η => rule (η u) (H η) (X η)) := by
  refine ⟨Set.toFinite _, fun b => ?_⟩
  have hP := hH.pair hX
  have : (fun η : ι → Ω => rule (η u) (H η) (X η)) ⁻¹' {b} =
      ⋃ p ∈ Set.range (fun η => (H η, X η)),
        (fun η => (H η, X η)) ⁻¹' {p} ∩ {η | rule (η u) p.1 p.2 = b} := by
    ext η
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_setOf_eq, Set.mem_range, exists_prop]
    constructor
    · intro h; exact ⟨_, ⟨η, rfl⟩, rfl, h⟩
    · rintro ⟨p, _, hp, h⟩; rw [← hp] at h; exact h
  rw [this]
  refine hP.1.measurableSet_biUnion (fun p _ => (hP.2 p).inter ?_)
  exact ((hr p.1 p.2).comp (measurable_pi_apply u)) (measurableSet_singleton b)

theorem descend_FM {T : ℕ} {E Ω : Type*} [MeasurableSpace Ω] (rules : Node T → Signer E Ω)
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (rules u)) (x : E) :
    ∀ (fuel a m : ℕ) (Hf : (Node T → Ω) → Node T → List (Visit E)), FM Hf →
      internalRaw fuel a m ⊆ internalRaw T 0 T →
      FM (fun η => descend rules η fuel a m (Hf η) x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro a m Hf hHf _
    simp only [descend]
    exact hHf.comp (fun H => (a, H))
  | succ f ih =>
    intro a m Hf hHf hsub
    by_cases hm : m ≤ 1
    · simp only [descend, hm, if_true]
      exact hHf.comp (fun H => (a, H))
    simp only [descend, hm, if_false]
    have hk : nodeKey T a m ∈ internalNodes T :=
      Finset.mem_image_of_mem _ (hsub (self_mem_internalRaw hm))
    have hε : FM (fun η : Node T → Ω => rules (nodeKey T a m) (η (nodeKey T a m))
        (proposedHistory (Hf η (nodeKey T a m))) x) :=
      FM.signer (nodeKey T a m) (rules (nodeKey T a m)) (hr _ hk)
        (hHf.comp (fun H => proposedHistory (H (nodeKey T a m)))) (FM.const x)
    have hP := hHf.pair hε
    have hc := hP.comp (fun p => quotaSign m (p.1 (nodeKey T a m)) p.2)
    have hN := hP.comp (fun p => Function.update p.1 (nodeKey T a m)
      (p.1 (nodeKey T a m) ++ [⟨x, p.2, quotaSign m (p.1 (nodeKey T a m)) p.2⟩]))
    exact FM.ite hc (ih _ _ _ hN ((left_sub hm).trans hsub))
      (ih _ _ _ hN ((right_sub hm).trans hsub))

theorem foldl_FM {T : ℕ} {E Ω : Type*} [MeasurableSpace Ω] (rules : Node T → Signer E Ω)
    (hr : ∀ u ∈ internalNodes T, MeasurableSigner (rules u)) :
    ∀ (xs : List E) (R : (Node T → Ω) → Run T E), FM R →
      FM (fun η => xs.foldl (place rules η) (R η)) := by
  intro xs
  induction xs with
  | nil => intro R hR; exact hR
  | cons x xs ih =>
    intro R hR
    simp only [List.foldl_cons]
    apply ih
    have hD := descend_FM rules hr x T 0 T (fun η => (R η).localHistory)
      (hR.comp (fun r => r.localHistory)) (fun _ h => h)
    exact (hD.pair hR).comp (fun p => (⟨p.1.2, p.2.placed ++ [(p.1.1, x)]⟩ : Run T E))

end RMeasAux

theorem router_finite_measurable_aux {T : ℕ} {E Ω : Type*} [MeasurableSpace Ω]
    (rules : Node T → Signer E Ω) (hr : ∀ u ∈ internalNodes T, MeasurableSigner (rules u))
    (xs : List E) :
    (Set.range (fun η : Node T → Ω => execute rules η xs)).Finite ∧
      ∀ r : Run T E, MeasurableSet {η : Node T → Ω | execute rules η xs = r} := by
  have h := RMeasAux.foldl_FM rules hr xs (fun _ => emptyRun T E) (RMeasAux.FM.const _)
  exact ⟨h.1, fun r => h.2 r⟩

end OnlineSteinitz.Reduction

open OnlineSteinitz.Reduction in
theorem solution {T : ℕ} {E Ω : Type*} [MeasurableSpace Ω]
    (rules : Node T → Signer E Ω) (hr : ∀ u ∈ internalNodes T, MeasurableSigner (rules u))
    (xs : List E) :
    (Set.range (fun η : Node T → Ω => execute rules η xs)).Finite ∧
      ∀ r : Run T E, MeasurableSet {η : Node T → Ω | execute rules η xs = r} :=
  router_finite_measurable_aux rules hr xs
