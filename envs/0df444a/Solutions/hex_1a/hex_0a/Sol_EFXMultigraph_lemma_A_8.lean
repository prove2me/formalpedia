-- Prove2me | solution 1 for EFXMultigraph.lemma_A_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:06:26.197109+00:00
-- url     : https://prove2.me/submissions/cc459a75-dca3-4233-91c2-4da4c2d976e9

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false


namespace EFXMultigraph
namespace PkgA

section Cancel
variable {G : Type*} [DecidableEq G]

theorem canc_union {v : Finset G → ℝ} (hc : IsCancelable v) {S T : Finset G} (hST : v S ≤ v T) :
    ∀ U : Finset G, Disjoint U (S ∪ T) → v (S ∪ U) ≤ v (T ∪ U) := by
  intro U
  refine Finset.induction_on U ?_ ?_
  · intro _; simpa using hST
  · intro a U ha ih hU
    have hU' : Disjoint U (S ∪ T) := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hU
    have h1 := ih hU'
    have haST : a ∉ S ∪ T := fun h => Finset.disjoint_left.mp hU (Finset.mem_insert_self _ _) h
    have hnot : a ∉ (S ∪ U) ∪ (T ∪ U) := by
      simp only [Finset.mem_union, not_or] at haST ⊢
      exact ⟨⟨haST.1, ha⟩, haST.2, ha⟩
    rw [Finset.union_insert, Finset.union_insert]
    by_contra hlt
    have hlt := lt_of_not_ge hlt
    exact absurd (hc (S ∪ U) (T ∪ U) a hnot hlt) (not_lt.mpr h1)

theorem canc_strict {v : Finset G → ℝ} (hc : IsCancelable v) {S T U : Finset G}
    (hU : Disjoint U (S ∪ T)) (h : v (S ∪ U) < v (T ∪ U)) : v S < v T := by
  by_contra h'
  have h' := le_of_not_gt h'
  have := canc_union hc h' U (by rw [Finset.union_comm]; exact hU)
  linarith

theorem exch {v : Finset G → ℝ} (hc : IsCancelable v) {a b : G} {U : Finset G}
    (hab : v {a} ≤ v {b}) (ha : a ∉ U) (hb : b ∉ U) : v (insert a U) ≤ v (insert b U) := by
  have hd : Disjoint U ({a} ∪ {b}) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · exact ha hx
    · exact hb hx
  have := canc_union hc hab U hd
  rw [Finset.insert_eq a U, Finset.insert_eq b U]
  exact this

/-- removing the larger of two goods gives no more value -/
theorem exch_erase {v : Finset G → ℝ} (hc : IsCancelable v) {a b : G} {A : Finset G}
    (hab : v {a} ≤ v {b}) (ha : a ∈ A) (hb : b ∈ A) : v (A.erase b) ≤ v (A.erase a) := by
  by_cases h : a = b
  · subst h; exact le_rfl
  have e1 : A.erase b = insert a ((A.erase a).erase b) := by
    rw [Finset.erase_right_comm, Finset.insert_erase]
    exact Finset.mem_erase.mpr ⟨h, ha⟩
  have e2 : A.erase a = insert b ((A.erase a).erase b) := by
    rw [Finset.insert_erase]
    exact Finset.mem_erase.mpr ⟨Ne.symm h, hb⟩
  calc v (A.erase b) = v (insert a ((A.erase a).erase b)) := congrArg v e1
    _ ≤ v (insert b ((A.erase a).erase b)) := exch hc hab (by simp) (by simp)
    _ = v (A.erase a) := congrArg v e2.symm

/-- no two partitions of the same set with both parts strictly better -/
theorem no_strict_dom {v : Finset G → ℝ} (hc : IsCancelable v) {A₁ A₂ B₁ B₂ : Finset G}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (hsame : A₁ ∪ A₂ = B₁ ∪ B₂) :
    ¬ (v B₁ < v A₁ ∧ v B₂ < v A₂) := by
  rintro ⟨h1, h2⟩
  have memA : ∀ x, x ∈ B₁ ∪ B₂ → x ∈ A₁ ∨ x ∈ A₂ := by
    intro x hx; rw [← hsame] at hx; exact Finset.mem_union.mp hx
  have memB : ∀ x, x ∈ A₁ ∪ A₂ → x ∈ B₁ ∨ x ∈ B₂ := by
    intro x hx; rw [hsame] at hx; exact Finset.mem_union.mp hx
  set a := A₁ ∩ B₁
  set b := A₁ ∩ B₂
  set c := A₂ ∩ B₁
  set d := A₂ ∩ B₂
  have eB1 : B₁ = c ∪ a := by
    ext x; simp only [c, a, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memA x (Finset.mem_union_left _ hx) with h | h <;> tauto
    · tauto
  have eA1 : A₁ = b ∪ a := by
    ext x; simp only [b, a, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memB x (Finset.mem_union_left _ hx) with h | h <;> tauto
    · tauto
  have eB2 : B₂ = b ∪ d := by
    ext x; simp only [b, d, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memA x (Finset.mem_union_right _ hx) with h | h <;> tauto
    · tauto
  have eA2 : A₂ = c ∪ d := by
    ext x; simp only [c, d, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hx; rcases memB x (Finset.mem_union_right _ hx) with h | h <;> tauto
    · tauto
  have dA := Finset.disjoint_left.mp hA
  have dB := Finset.disjoint_left.mp hB
  have hcb : v c < v b := by
    rw [eB1, eA1] at h1
    refine canc_strict hc ?_ h1
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [a, b, c, Finset.mem_union, Finset.mem_inter] at hx hx'
    rcases hx' with h | h
    · exact dA hx.1 h.1
    · exact dB hx.2 h.2
  have hbc : v b < v c := by
    rw [eB2, eA2] at h2
    have h2' : v (b ∪ d) < v (c ∪ d) := h2
    refine canc_strict hc ?_ h2'
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [b, c, d, Finset.mem_union, Finset.mem_inter] at hx hx'
    rcases hx' with h | h
    · exact dA h.1 hx.1
    · exact dB h.2 hx.2
  linarith

theorem real_one (a1 a2 b1 b2 : ℝ) (h1 : ¬ (b1 < a1 ∧ b2 < a2)) (h2 : ¬ (b1 < a2 ∧ b2 < a1)) :
    min b1 b2 < min a1 a2 → max a1 a2 ≤ max b1 b2 := by
  intro h
  by_contra hc
  have hc := lt_of_not_ge hc
  rcases min_lt_iff.mp h with hb | hb <;> rw [lt_min_iff] at hb <;>
    rcases max_choice a1 a2 with hm | hm <;> rw [hm] at hc <;> rw [max_lt_iff] at hc
  · exact h2 ⟨hb.2, hc.2⟩
  · exact h1 ⟨hb.1, hc.2⟩
  · exact h1 ⟨hc.1, hb.2⟩
  · exact h2 ⟨hc.1, hb.1⟩

theorem lemmaA4_core {v : Finset G → ℝ} (hc : IsCancelable v) (A₁ A₂ B₁ B₂ : Finset G)
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (hsame : A₁ ∪ A₂ = B₁ ∪ B₂) :
    (min (v B₁) (v B₂) < min (v A₁) (v A₂) → max (v A₁) (v A₂) ≤ max (v B₁) (v B₂)) ∧
    (|v B₁ - v B₂| ≤ |v A₁ - v A₂| →
      min (v A₁) (v A₂) ≤ min (v B₁) (v B₂) ∧ max (v B₁) (v B₂) ≤ max (v A₁) (v A₂)) := by
  have n1 := no_strict_dom hc hA hB hsame
  have n2 := no_strict_dom hc hA.symm hB (by rw [Finset.union_comm]; exact hsame)
  have n3 := no_strict_dom hc hB hA hsame.symm
  have n4 := no_strict_dom hc hB.symm hA (by rw [Finset.union_comm]; exact hsame.symm)
  have r1 := real_one (v A₁) (v A₂) (v B₁) (v B₂) n1 n2
  have r2 := real_one (v B₁) (v B₂) (v A₁) (v A₂) n3 n4
  refine ⟨r1, fun h => ?_⟩
  have h : max (v B₁) (v B₂) - min (v B₁) (v B₂) ≤ max (v A₁) (v A₂) - min (v A₁) (v A₂) := by
    rw [max_sub_min_eq_abs, max_sub_min_eq_abs, abs_sub_comm (v B₂), abs_sub_comm (v A₂)]; exact h
  have m1 : min (v A₁) (v A₂) ≤ min (v B₁) (v B₂) := by
    by_contra hc'
    have hc' := lt_of_not_ge hc'
    have := r1 hc'
    linarith
  refine ⟨m1, ?_⟩
  rcases lt_or_eq_of_le m1 with hl | he
  · exact r2 hl
  · linarith

end Cancel

section ModPRBasics
variable {G : Type*} [DecidableEq G]

theorem step_data {v : Finset G → ℝ} {P P' : Finset G × Finset G} (h : ModPRStep v P P') :
    (∃ g ∈ P.2, v P.1 < v (P.2.erase g) ∧ P' = (insert g P.1, P.2.erase g)) ∨
    (∃ g ∈ P.1, v P.2 < v (P.1.erase g) ∧ P' = (P.1.erase g, insert g P.2)) := by
  rcases h with ⟨_, g, hg, _, hlt, he⟩ | ⟨_, g, hg, _, hlt, he⟩
  · exact Or.inl ⟨g, hg, hlt, he⟩
  · exact Or.inr ⟨g, hg, hlt, he⟩

theorem step_swap {v : Finset G → ℝ} {P P' : Finset G × Finset G} (h : ModPRStep v P P') :
    ModPRStep v P.swap P'.swap := by
  rcases h with ⟨h1, g, hg, hmax, hlt, he⟩ | ⟨h1, g, hg, hmax, hlt, he⟩
  · right; exact ⟨h1, g, hg, hmax, hlt, by subst he; rfl⟩
  · left; exact ⟨h1, g, hg, hmax, hlt, by subst he; rfl⟩

theorem exec_swap {v : Finset G → ℝ} {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (h : ModPRExec v σ len) : ModPRExec v (fun s => (σ s).swap) len :=
  fun s hs => step_swap (h s hs)

theorem move_part {L H : Finset G} {g : G} (hg : g ∈ H) (hd : Disjoint L H) :
    Disjoint (insert g L) (H.erase g) ∧ insert g L ∪ H.erase g = L ∪ H := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_insert_left]
    exact ⟨by simp, hd.mono_right (Finset.erase_subset _ _)⟩
  · ext x
    by_cases hx : x = g
    · subst hx; simp [hg]
    · simp [hx]

theorem step_part {v : Finset G → ℝ} {P P' : Finset G × Finset G} (h : ModPRStep v P P')
    (hd : Disjoint P.1 P.2) : Disjoint P'.1 P'.2 ∧ P'.1 ∪ P'.2 = P.1 ∪ P.2 := by
  rcases step_data h with ⟨g, hg, _, rfl⟩ | ⟨g, hg, _, rfl⟩
  · exact move_part hg hd
  · obtain ⟨h1, h2⟩ := move_part hg hd.symm
    exact ⟨h1.symm, by rw [Finset.union_comm, h2, Finset.union_comm]⟩

theorem exec_part {v : Finset G → ℝ} {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (h : ModPRExec v σ len) (hd : Disjoint (σ 0).1 (σ 0).2) :
    ∀ s, s ≤ len → Disjoint (σ s).1 (σ s).2 ∧ (σ s).1 ∪ (σ s).2 = (σ 0).1 ∪ (σ 0).2 := by
  intro s
  induction s with
  | zero => intro _; exact ⟨hd, rfl⟩
  | succ s ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := step_part (h s (by omega)) h1
    exact ⟨h3, h4.trans h2⟩

theorem run_part {v : Finset G → ℝ} {σ : ℕ → Finset G × Finset G} {len : ℕ}
    {P Q : Finset G × Finset G} (h : ModPRRun v σ len P Q) (hd : Disjoint P.1 P.2) :
    Disjoint Q.1 Q.2 ∧ Q.1 ∪ Q.2 = P.1 ∪ P.2 := by
  obtain ⟨h0, hl, hex, _⟩ := h
  subst h0; subst hl
  exact exec_part hex hd len le_rfl

theorem step_strict2 {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) {L H : Finset G} {g : G}
    (hlt : v L < v (H.erase g)) : v L < v H :=
  lt_of_lt_of_le hlt (hmono _ _ (Finset.erase_subset _ _))

theorem move_A5 {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {L H : Finset G} {g : G} (hg : g ∈ H) (hd : Disjoint L H) (hlt : v L < v (H.erase g)) :
    v (insert g L) ≤ v H ∧ v (H.erase g) ≤ v H ∧ v L ≤ v (insert g L) := by
  refine ⟨?_, hmono _ _ (Finset.erase_subset _ _), hmono _ _ (Finset.subset_insert _ _)⟩
  by_contra hc'
  have hc' := lt_of_not_ge hc'
  have hgn : g ∉ L ∪ H.erase g := by
    simp only [Finset.mem_union, Finset.mem_erase, not_or]
    exact ⟨fun h => Finset.disjoint_left.mp hd h hg, by simp⟩
  have e : insert g (H.erase g) = H := Finset.insert_erase hg
  have := hc L (H.erase g) g hgn (by rw [e]; exact hc')
  linarith

theorem step_A5 {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {P P' : Finset G × Finset G} (h : ModPRStep v P P') (hd : Disjoint P.1 P.2) :
    max (v P'.1) (v P'.2) ≤ max (v P.1) (v P.2) ∧ min (v P.1) (v P.2) ≤ min (v P'.1) (v P'.2) := by
  rcases step_data h with ⟨g, hg, hlt, rfl⟩ | ⟨g, hg, hlt, rfl⟩
  · obtain ⟨a1, a2, a3⟩ := move_A5 hmono hc hg hd hlt
    refine ⟨max_le (a1.trans (le_max_right _ _)) (a2.trans (le_max_right _ _)), ?_⟩
    exact le_min ((min_le_left _ _).trans a3) ((min_le_left _ _).trans hlt.le)
  · obtain ⟨a1, a2, a3⟩ := move_A5 hmono hc hg hd.symm hlt
    refine ⟨max_le (a2.trans (le_max_left _ _)) (a1.trans (le_max_left _ _)), ?_⟩
    exact le_min ((min_le_right _ _).trans hlt.le) ((min_le_right _ _).trans a3)

theorem exec_A5 {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (h : ModPRExec v σ len) (hd : Disjoint (σ 0).1 (σ 0).2) :
    ∀ s, s ≤ len → max (v (σ s).1) (v (σ s).2) ≤ max (v (σ 0).1) (v (σ 0).2) ∧
      min (v (σ 0).1) (v (σ 0).2) ≤ min (v (σ s).1) (v (σ s).2) := by
  intro s
  induction s with
  | zero => intro _; exact ⟨le_rfl, le_rfl⟩
  | succ s ih =>
    intro hs
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hd' := (exec_part h hd s (by omega)).1
    obtain ⟨h3, h4⟩ := step_A5 hmono hc (h s (by omega)) hd'
    exact ⟨h3.trans h1, h2.trans h4⟩

theorem imb_eq (v : Finset G → ℝ) (P : Finset G × Finset G) :
    imbalance v P = max (v P.1) (v P.2) - min (v P.1) (v P.2) := by
  unfold imbalance
  rw [max_sub_min_eq_abs, abs_sub_comm]

theorem run_A5 {v : Finset G → ℝ} (hmono : IsMonotoneValuation v) (hc : IsCancelable v)
    {σ : ℕ → Finset G × Finset G} {len : ℕ} {P Q : Finset G × Finset G}
    (h : ModPRRun v σ len P Q) (hd : Disjoint P.1 P.2) :
    max (v Q.1) (v Q.2) ≤ max (v P.1) (v P.2) ∧ min (v P.1) (v P.2) ≤ min (v Q.1) (v Q.2) ∧
      imbalance v Q ≤ imbalance v P := by
  obtain ⟨h0, hl, hex, _⟩ := h
  subst h0; subst hl
  obtain ⟨a, b⟩ := exec_A5 hmono hc hex hd len le_rfl
  refine ⟨a, b, ?_⟩
  rw [imb_eq, imb_eq]; linarith

theorem A4_pair {v : Finset G → ℝ} (hc : IsCancelable v) {A B : Finset G × Finset G}
    (hA : Disjoint A.1 A.2) (hB : Disjoint B.1 B.2) (hsame : A.1 ∪ A.2 = B.1 ∪ B.2)
    (h : imbalance v B ≤ imbalance v A) :
    min (v A.1) (v A.2) ≤ min (v B.1) (v B.2) ∧ max (v B.1) (v B.2) ≤ max (v A.1) (v A.2) :=
  (lemmaA4_core hc A.1 A.2 B.1 B.2 hA hB hsame).2 h

theorem pair_minmax (v : Finset G → ℝ) {a b : Finset G} {P : Finset G × Finset G}
    (h : (a, b) = P ∨ (b, a) = P) :
    min (v a) (v b) = min (v P.1) (v P.2) ∧ max (v a) (v b) = max (v P.1) (v P.2) := by
  rcases h with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨min_comm _ _, max_comm _ _⟩

theorem pair_efx (v : Finset G → ℝ) {a b : Finset G} {P : Finset G × Finset G}
    (h : (a, b) = P ∨ (b, a) = P) (he : EFXFeasiblePair v P.1 P.2) : EFXFeasiblePair v a b := by
  rcases h with rfl | rfl
  · exact he
  · exact ⟨he.2, he.1⟩

end ModPRBasics

section A6
variable {G : Type*} [DecidableEq G]

def A6Inv (vi vj : Finset G → ℝ) (E : Finset G) (Z Y : Finset G × Finset G) : Prop :=
  (Disjoint Y.1 Y.2 ∧ Y.1 ∪ Y.2 = E) ∧ (Disjoint Z.1 Z.2 ∧ Z.1 ∪ Z.2 = E) ∧
    EFXFeasiblePair vj Y.1 Y.2 ∧ EFXFeasiblePair vi Z.1 Z.2 ∧ imbalance vj Y ≤ imbalance vj Z

theorem A6_of_runs {vi vj : Finset G → ℝ} (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj)
    {E : Finset G} {Z Y : Finset G × Finset G} (hZ : Disjoint Z.1 Z.2 ∧ Z.1 ∪ Z.2 = E)
    (hZe : EFXFeasiblePair vi Z.1 Z.2) {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (hrun : ModPRRun vj σ len Z Y) : A6Inv vi vj E Z Y := by
  obtain ⟨d, u⟩ := run_part hrun hZ.1
  refine ⟨⟨d, u.trans hZ.2⟩, hZ, hrun.2.2.2, hZe, (run_A5 hmj hcj hrun hZ.1).2.2⟩

theorem A6_core {vi vj : Finset G → ℝ} (hmi : IsMonotoneValuation vi) (hci : IsCancelable vi)
    (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj) {E : Finset G} {T : Alg5Trace G}
    (hT : Alg5Run vi vj E T) : ∀ t, 1 ≤ t → t ≤ T.k + 1 → A6Inv vi vj E (T.Z t) (T.Y t) := by
  obtain ⟨hz1, hy1, hz, hy, h0, hfin⟩ := hT
  have hE : Disjoint (E, (∅ : Finset G)).1 (E, (∅ : Finset G)).2 := by simp
  have base : A6Inv vi vj E (T.Z 1) (T.Y 1) := by
    obtain ⟨d, u⟩ := run_part hz1 hE
    exact A6_of_runs hmj hcj ⟨d, by simpa using u⟩ hz1.2.2.2 hy1
  -- Z (t+1) from Y t
  have zstep : ∀ t, 1 ≤ t → t ≤ T.k → A6Inv vi vj E (T.Z t) (T.Y t) →
      Disjoint (T.Z (t+1)).1 (T.Z (t+1)).2 ∧ (T.Z (t+1)).1 ∪ (T.Z (t+1)).2 = E := by
    intro t h1 h2 hinv
    obtain ⟨_, hr⟩ := hz t h1 h2
    obtain ⟨d, u⟩ := run_part hr hinv.1.1
    exact ⟨d, u.trans hinv.1.2⟩
  have upto : ∀ r, r + 1 ≤ max T.k 1 → A6Inv vi vj E (T.Z (r+1)) (T.Y (r+1)) := by
    intro r
    induction r with
    | zero => intro _; exact base
    | succ r ih =>
      intro hr
      have hk : r + 2 ≤ T.k := by
        rcases le_total T.k 1 with h | h
        · rw [max_eq_right h] at hr; omega
        · rw [max_eq_left h] at hr; omega
      have hinv := ih (by omega)
      have hZ := zstep (r+1) (by omega) (by omega) hinv
      obtain ⟨_, hr2⟩ := hy (r+1) (by omega) (by omega)
      exact A6_of_runs hmj hcj hZ (hz (r+1) (by omega) (by omega)).2.2.2.2 hr2
  intro t h1 h2
  by_cases ht : t ≤ max T.k 1
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
    exact upto r ht
  · have hk1 : 1 ≤ T.k := by
      by_contra hk; have hk := lt_of_not_ge hk
      have : max T.k 1 = 1 := max_eq_right (by omega)
      omega
    have htk : t = T.k + 1 := by
      have : max T.k 1 = T.k := max_eq_left hk1
      omega
    subst htk
    have hinvk := upto (T.k - 1) (by rw [max_eq_left hk1]; omega)
    rw [show T.k - 1 + 1 = T.k by omega] at hinvk
    have hZ := zstep T.k hk1 le_rfl hinvk
    have hZe : EFXFeasiblePair vi (T.Z (T.k+1)).1 (T.Z (T.k+1)).2 := (hz T.k hk1 le_rfl).2.2.2.2
    rcases hfin hk1 with ⟨himb, hYe⟩ | ⟨_, hr, _⟩
    · rw [hYe]
      exact ⟨hinvk.1, hZ, hinvk.2.2.1, hZe, himb⟩
    · exact A6_of_runs hmj hcj hZ hZe hr

/-- the termination inequality for agent `i` -/
theorem A7_term {vi vj : Finset G → ℝ} (hmi : IsMonotoneValuation vi) (hci : IsCancelable vi)
    (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj) {E : Finset G} {T : Alg5Trace G}
    (hT : Alg5Run vi vj E T) : imbalance vi (T.Z (T.k+1)) ≤ imbalance vi (T.Y (T.k+1)) := by
  have hA6 := A6_core hmi hci hmj hcj hT
  obtain ⟨_, _, hz, _, h0, hfin⟩ := hT
  rcases Nat.eq_zero_or_pos T.k with hk | hk
  · rw [hk]; exact le_of_not_gt (h0 hk)
  · rcases hfin hk with ⟨_, hYe⟩ | ⟨_, _, hn⟩
    · rw [hYe]
      have hinv := hA6 T.k hk (by omega)
      exact (run_A5 hmi hci (hz T.k hk le_rfl).2 hinv.1.1).2.2
    · exact le_of_not_gt hn

theorem A7_core {vi vj : Finset G → ℝ} (hmi : IsMonotoneValuation vi) (hci : IsCancelable vi)
    (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj) {E : Finset G} {T : Alg5Trace G}
    (hT : Alg5Run vi vj E T) (aij bij aji bji : Finset G) (hout : Alg5Output vi vj T aij bij aji bji) :
    EFXFeasiblePair vi aji bji ∧ EFXFeasiblePair vj aij bij ∧
    (max (vi aji) (vi bji) ≤ vi aij ∧ min (vi aji) (vi bji) ≤ max (vi aji) (vi bji) ∧
      vi bij ≤ min (vi aji) (vi bji)) ∧
    (max (vj aij) (vj bij) ≤ vj aji ∧ min (vj aij) (vj bij) ≤ max (vj aij) (vj bij) ∧
      vj bji ≤ min (vj aij) (vj bij)) := by
  have hinv := A6_core hmi hci hmj hcj hT (T.k+1) (by omega) le_rfl
  have hterm := A7_term hmi hci hmj hcj hT
  obtain ⟨hY, hbi, hZ, hbj⟩ := hout
  obtain ⟨⟨dY, uY⟩, ⟨dZ, uZ⟩, eY, eZ, imbj⟩ := hinv
  have hsame : (T.Y (T.k+1)).1 ∪ (T.Y (T.k+1)).2 = (T.Z (T.k+1)).1 ∪ (T.Z (T.k+1)).2 :=
    uY.trans uZ.symm
  -- agent i : Y spread more
  obtain ⟨mi, Mi⟩ := A4_pair (v := vi) hci dY dZ hsame hterm
  -- agent j : Z spread more
  obtain ⟨mj, Mj⟩ := A4_pair (v := vj) hcj dZ dY hsame.symm imbj
  obtain ⟨yi1, yi2⟩ := pair_minmax vi hY
  obtain ⟨zi1, zi2⟩ := pair_minmax vi hZ
  obtain ⟨yj1, yj2⟩ := pair_minmax vj hY
  obtain ⟨zj1, zj2⟩ := pair_minmax vj hZ
  rw [max_eq_left hbi] at yi2
  rw [min_eq_right hbi] at yi1
  rw [max_eq_left hbj] at zj2
  rw [min_eq_right hbj] at zj1
  refine ⟨pair_efx vi hZ eZ, pair_efx vj hY eY, ⟨?_, min_le_max, ?_⟩, ⟨?_, min_le_max, ?_⟩⟩
  · rw [zi2, yi2]; exact Mi
  · rw [zi1, yi1]; exact mi
  · rw [yj2, zj2]; exact Mj
  · rw [yj1, zj1]; exact mj

end A6

section A8
variable {G : Type*} [DecidableEq G]

theorem imb_swap (v : Finset G → ℝ) (P : Finset G × Finset G) :
    imbalance v P.swap = imbalance v P := by
  unfold imbalance; exact abs_sub_comm _ _

/-- if no step of an execution moves a good into the first bundle, the execution only moves
goods out of the first bundle -/
theorem onedir_shape {vi : Finset G → ℝ} {σ : ℕ → Finset G × Finset G} {len : ℕ}
    (hex : ModPRExec vi σ len)
    (hno : ∀ s, s < len → ∀ g ∈ (σ s).2, σ (s+1) ≠ (insert g (σ s).1, (σ s).2.erase g)) :
    ∀ s, s ≤ len → ∃ S ⊆ (σ 0).1, σ s = ((σ 0).1 \ S, (σ 0).2 ∪ S) := by
  intro s
  induction s with
  | zero => intro _; exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ s ih =>
    intro hs
    obtain ⟨S, hS, he⟩ := ih (by omega)
    rcases step_data (hex s (by omega)) with ⟨g, hg, _, hq⟩ | ⟨g, hg, _, hq⟩
    · exact absurd hq (hno s (by omega) g hg)
    · rw [he] at hg hq
      have hg' := Finset.mem_sdiff.mp hg
      refine ⟨insert g S, Finset.insert_subset hg'.1 hS, ?_⟩
      rw [hq, Finset.sdiff_insert, Finset.union_insert]

theorem onedir_imb {vj : Finset G → ℝ} (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj)
    {Y : Finset G × Finset G} (hd : Disjoint Y.1 Y.2) (hefx : EFXFeasiblePair vj Y.1 Y.2)
    {S : Finset G} (hS : S ⊆ Y.1) :
    imbalance vj Y ≤ imbalance vj (Y.1 \ S, Y.2 ∪ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
  · simp
  have h1 : vj (Y.1 \ S) ≤ vj Y.2 := by
    have hne := hefx.2
    simp only [StronglyEnviesBundle, not_exists, not_and, not_lt] at hne
    refine le_trans (hmj _ _ ?_) (hne g (hS hg))
    intro z hz
    rw [Finset.mem_sdiff] at hz
    exact Finset.mem_erase.mpr ⟨fun h => hz.2 (h ▸ hg), hz.1⟩
  have h2 : vj Y.1 ≤ vj (Y.2 ∪ S) := by
    have := canc_union hcj h1 S (by
      rw [Finset.disjoint_left]; intro z hz hz'
      rcases Finset.mem_union.mp hz' with h | h
      · exact (Finset.mem_sdiff.mp h).2 hz
      · exact Finset.disjoint_left.mp hd (hS hz) h)
    rwa [Finset.sdiff_union_of_subset hS] at this
  have h3 : vj Y.2 ≤ vj (Y.2 ∪ S) := hmj _ _ Finset.subset_union_left
  have h4 : vj (Y.1 \ S) ≤ vj Y.1 := hmj _ _ Finset.sdiff_subset
  rw [imb_eq, imb_eq]
  simp only
  have a : max (vj (Y.1 \ S)) (vj (Y.2 ∪ S)) = vj (Y.2 ∪ S) := max_eq_right (h1.trans h3)
  have b : min (vj (Y.1 \ S)) (vj (Y.2 ∪ S)) = vj (Y.1 \ S) := min_eq_left (h1.trans h3)
  rw [a, b]
  have c : max (vj Y.1) (vj Y.2) ≤ vj (Y.2 ∪ S) := max_le h2 h3
  have d : vj (Y.1 \ S) ≤ min (vj Y.1) (vj Y.2) := le_min h4 h1
  linarith

/-- Lemma A.8 core: if `PR(Y, v_i)` strictly lowers the `j`-imbalance of an EFX-feasible pair
for `v_j`, it transfers goods in both directions. -/
theorem A8_core {vi vj : Finset G → ℝ} (hmj : IsMonotoneValuation vj) (hcj : IsCancelable vj)
    {σ : ℕ → Finset G × Finset G} {len : ℕ} {Y Z : Finset G × Finset G}
    (hrun : ModPRRun vi σ len Y Z) (hd : Disjoint Y.1 Y.2) (hefx : EFXFeasiblePair vj Y.1 Y.2)
    (hlt : imbalance vj Z < imbalance vj Y) :
    (∃ s, s < len ∧ ∃ g ∈ (σ s).2, σ (s + 1) = (insert g (σ s).1, (σ s).2.erase g)) ∧
    (∃ s, s < len ∧ ∃ g ∈ (σ s).1, σ (s + 1) = ((σ s).1.erase g, insert g (σ s).2)) := by
  obtain ⟨h0, hl, hex, _⟩ := hrun
  constructor
  · by_contra hc
    have hno : ∀ s, s < len → ∀ g ∈ (σ s).2, σ (s+1) ≠ (insert g (σ s).1, (σ s).2.erase g) :=
      fun s hs g hg he => hc ⟨s, hs, g, hg, he⟩
    obtain ⟨S, hS, he⟩ := onedir_shape hex hno len le_rfl
    rw [hl, h0] at he
    rw [h0] at hS
    have := onedir_imb hmj hcj hd hefx hS
    rw [← he] at this
    linarith
  · by_contra hc
    let τ : ℕ → Finset G × Finset G := fun s => (σ s).swap
    have hexτ : ModPRExec vi τ len := exec_swap hex
    have hno : ∀ s, s < len → ∀ g ∈ (τ s).2, τ (s+1) ≠ (insert g (τ s).1, (τ s).2.erase g) := by
      intro s hs g hg he
      apply hc
      refine ⟨s, hs, g, hg, ?_⟩
      have : (τ (s+1)).swap = (insert g (τ s).1, (τ s).2.erase g).swap := by rw [he]
      simpa [τ] using this
    obtain ⟨S, hS, he⟩ := onedir_shape hexτ hno len le_rfl
    have hτ0 : τ 0 = Y.swap := by simp [τ, h0]
    have hτl : τ len = Z.swap := by simp [τ, hl]
    rw [hτl, hτ0] at he
    rw [hτ0] at hS
    have := onedir_imb hmj hcj hd.symm ⟨hefx.2, hefx.1⟩ hS
    rw [← he, imb_swap, imb_swap] at this
    linarith

end A8

end PkgA
end EFXMultigraph

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (i j : Fin n)
    (hij : i ≠ j) (T : Alg5Trace (Fin m)) (hT : Alg5Run (I.v i) (I.v j) (I.graph.Eij i j) T)
    (t : ℕ) (ht : 1 ≤ t) (htk : t + 1 < T.k) :
    (∃ s, s < T.zLen (t + 1) ∧ ∃ g ∈ (T.zExec (t + 1) s).2,
      T.zExec (t + 1) (s + 1) = (insert g (T.zExec (t + 1) s).1, (T.zExec (t + 1) s).2.erase g)) ∧
    (∃ s, s < T.zLen (t + 1) ∧ ∃ g ∈ (T.zExec (t + 1) s).1,
      T.zExec (t + 1) (s + 1) = ((T.zExec (t + 1) s).1.erase g, insert g (T.zExec (t + 1) s).2)) := by
  have hinv := PkgA.A6_core (I.mono i) (hI i) (I.mono j) (hI j) hT t ht (by omega)
  obtain ⟨_, _, hz, hy, _, _⟩ := hT
  have hrun := (hz t ht (by omega)).2
  have hj := (hy t ht (by omega)).1
  exact PkgA.A8_core (I.mono j) (hI j) hrun hinv.1.1 hinv.2.2.1 hj
