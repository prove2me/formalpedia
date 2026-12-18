-- Prove2me | solution 1 for EFXMultigraph.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:02:53.623458+00:00
-- url     : https://prove2.me/submissions/899fb800-2d03-4a4f-a636-1bcaa7997ad1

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

end PkgA
end EFXMultigraph

open EFXMultigraph in
theorem solution {m : ℕ} (v : Finset (Fin m) → ℝ) (hnn : IsNonnegValuation v)
    (hmono : IsMonotoneValuation v) (hcanc : IsCancelable v) (B₁ B₂ A₁ A₂ : Finset (Fin m))
    (hdisj : Disjoint B₁ B₂) (hPR : ModPR v (B₁, B₂) (A₁, A₂)) :
    max (v A₁) (v A₂) ≤ max (v B₁) (v B₂) ∧ |v A₁ - v A₂| ≤ |v B₁ - v B₂| := by
  obtain ⟨σ, len, h0, hl, hex, hterm⟩ := hPR
  have hrun : ModPRRun v σ len (B₁, B₂) (A₁, A₂) := ⟨h0, hl, hex, hterm⟩
  obtain ⟨a, _, c⟩ := PkgA.run_A5 hmono hcanc hrun hdisj
  exact ⟨a, c⟩
