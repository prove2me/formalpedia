-- Prove2me | solution 1 for PhyloCSP.Supplement.theorem_9_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:17:09.741478+00:00
-- url     : https://prove2.me/submissions/d77bdad7-b68a-4184-aada-cce3ede52588

import Mathlib
import Definitions.hex_8a.hex_ac.Def_PhyloCSP_fraisseRel
import Definitions.hex_a8.hex_24.Def_PhyloCSP_IsConvexOrder
import Definitions.hex_ca.hex_59.Def_PhyloCSP_AutF
import Definitions.hex_22.hex_37.Def_PhyloCSP_RankRelations
import Theorems.hex_cd.hex_e4.Thm_PhyloCSP_lemma_9_2
import Theorems.hex_79.hex_b7.Thm_PhyloCSP_lemma_9_4
import Theorems.hex_92.hex_ef.Thm_PhyloCSP_corollary_8_2
import Theorems.hex_e4.hex_6a.Thm_PhyloCSP_deFinetti_contractable
import Theorems.hex_c0.hex_e9.Thm_PhyloCSP_rank_enum_invariant

set_option autoImplicit false


namespace PhyloCSP.T95Aux

open PhyloCSP

def zs (x : Z) : Finset ℚ := x

/-- ultrametric "closeness": larger means closer. -/
def mm (u v : Z) : WithTop ℚ := (symmDiff (zs u) (zs v)).min

lemma mm_comm (u v : Z) : mm u v = mm v u := by
  unfold mm; rw [symmDiff_comm]

lemma mm_self (u : Z) : mm u u = ⊤ := by
  simp [mm]

lemma mm_eq_top_iff (u v : Z) : mm u v = ⊤ ↔ u = v := by
  unfold mm
  rw [Finset.min_eq_top, ← Finset.bot_eq_empty, symmDiff_eq_bot]
  exact Iff.rfl

lemma lt_mm_iff (u v : Z) (q : ℚ) :
    (q : WithTop ℚ) < mm u v ↔ ∀ a ∈ symmDiff (zs u) (zs v), q < a := by
  unfold mm
  constructor
  · intro h a ha
    have := Finset.min_le ha
    exact_mod_cast lt_of_lt_of_le h this
  · intro h
    rcases (symmDiff (zs u) (zs v)).eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    · obtain ⟨a, ha⟩ := Finset.min_of_nonempty hne
      rw [ha]; exact_mod_cast h a (Finset.mem_of_min ha)

lemma le_mm_iff (u v : Z) (q : ℚ) :
    (q : WithTop ℚ) ≤ mm u v ↔ ∀ a ∈ symmDiff (zs u) (zs v), q ≤ a := by
  unfold mm
  constructor
  · intro h a ha
    have := Finset.min_le ha
    exact_mod_cast le_trans h this
  · intro h
    rcases (symmDiff (zs u) (zs v)).eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    · obtain ⟨a, ha⟩ := Finset.min_of_nonempty hne
      rw [ha]; exact_mod_cast h a (Finset.mem_of_min ha)

lemma mem_symmDiff_iff (u v : Finset ℚ) (a : ℚ) : a ∈ symmDiff u v ↔ (a ∈ u ↔ ¬ a ∈ v) := by
  rw [Finset.mem_symmDiff]; tauto

lemma mm_ultra (u v w : Z) : min (mm u v) (mm v w) ≤ mm u w := by
  rcases (symmDiff (zs u) (zs w)).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · simp [mm, he]
  · obtain ⟨b, hb⟩ := Finset.min_of_nonempty ⟨a, ha⟩
    have hbm : b ∈ symmDiff (zs u) (zs w) := Finset.mem_of_min hb
    have : mm u w = b := hb
    rw [this]
    by_contra hlt
    push Not at hlt
    have h1 : (b : WithTop ℚ) < mm u v := lt_of_lt_of_le hlt (min_le_left _ _)
    have h2 : (b : WithTop ℚ) < mm v w := lt_of_lt_of_le hlt (min_le_right _ _)
    have hb1 : b ∉ symmDiff (zs u) (zs v) := fun hm => by
      have := Finset.min_le hm; exact absurd (lt_of_lt_of_le h1 this) (lt_irrefl _)
    have hb2 : b ∉ symmDiff (zs v) (zs w) := fun hm => by
      have := Finset.min_le hm; exact absurd (lt_of_lt_of_le h2 this) (lt_irrefl _)
    rw [mem_symmDiff_iff] at hbm hb1 hb2
    tauto

lemma mm_iso {u v w : Z} (h : mm u v < mm v w) : mm u w = mm u v := by
  apply le_antisymm
  · have := mm_ultra u w v
    rw [mm_comm w v] at this
    by_contra hc; push Not at hc
    have : mm u v < min (mm u w) (mm v w) := lt_min hc h
    exact absurd (lt_of_lt_of_le this (by simpa [mm_comm] using mm_ultra u w v)) (lt_irrefl _)
  · have := mm_ultra u v w
    rwa [min_eq_left h.le] at this

/-- below the first difference the two sets agree. -/
lemma filter_eq_of_le_mm (u v : Z) (t : WithTop ℚ) (ht : t ≤ mm u v) :
    (zs u).filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < t) =
      (zs v).filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < t) := by
  ext a
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hu, hat⟩
    refine ⟨?_, hat⟩
    by_contra hv
    have hm : a ∈ symmDiff (zs u) (zs v) := by rw [mem_symmDiff_iff]; tauto
    have := Finset.min_le hm
    exact absurd (lt_of_lt_of_le hat (le_trans ht this)) (lt_irrefl _)
  · rintro ⟨hv, hat⟩
    refine ⟨?_, hat⟩
    by_contra hu
    have hm : a ∈ symmDiff (zs u) (zs v) := by rw [mem_symmDiff_iff]; tauto
    have := Finset.min_le hm
    exact absurd (lt_of_lt_of_le hat (le_trans ht this)) (lt_irrefl _)

lemma leafJoin_eq (A B : Z) :
    leafJoin (zs A) (zs B) = (mm A B, (zs A).filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < mm A B)) := rfl

lemma fr_iff' (A B E : Z) :
    (A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ VtxLt (leafJoin (zs B) (zs E)) (leafJoin (zs A) (zs B)) ∧
      leafJoin (zs A) (zs B) = leafJoin (zs A) (zs E)) ↔
      (A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ mm A B = mm A E ∧ mm A B < mm B E) := by
  rw [leafJoin_eq, leafJoin_eq, leafJoin_eq]
  simp only [VtxLt, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, ⟨hlt, _⟩, heq, _⟩
    exact ⟨h1, h2, h3, heq, hlt⟩
  · rintro ⟨h1, h2, h3, heq, hlt⟩
    refine ⟨h1, h2, h3, ⟨hlt, ?_⟩, heq, ?_⟩
    · rw [Finset.filter_filter]
      have e1 : (zs B).filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < mm B E ∧
          ((a : ℚ) : WithTop ℚ) < mm A B) =
          (zs B).filter (fun a : ℚ => ((a : ℚ) : WithTop ℚ) < mm A B) := by
        apply Finset.filter_congr
        intro a _
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨lt_trans h hlt, h⟩
      rw [e1]
      exact (filter_eq_of_le_mm A B _ le_rfl).symm
    · rw [heq]

lemma fr_iff (A B E : Z) :
    fraisseRel A B E = true ↔
      A ≠ B ∧ A ≠ E ∧ B ≠ E ∧ mm A B = mm A E ∧ mm A B < mm B E := by
  unfold fraisseRel
  rw [decide_eq_true_iff]
  exact fr_iff' A B E

lemma mm_lt_top_of_ne {u v : Z} (h : u ≠ v) : mm u v < ⊤ :=
  lt_top_iff_ne_top.2 (fun h' => h ((mm_eq_top_iff u v).1 h'))

/-- `x` is on the side of `a` at the branchpoint `a ∨ b`. -/
lemma side_iff {a b : Z} (hab : a ≠ b) (x : Z) :
    (x = a ∨ fraisseRel b x a = true) ↔ mm a b < mm x a := by
  constructor
  · rintro (rfl | h)
    · rw [mm_self]; exact mm_lt_top_of_ne hab
    · rw [fr_iff] at h
      obtain ⟨_, _, _, h4, h5⟩ := h
      rw [mm_comm a b, ← h4]; exact h5
  · intro h
    by_cases hxa : x = a
    · exact Or.inl hxa
    right
    rw [fr_iff]
    have hxb : x ≠ b := by rintro rfl; rw [mm_comm] at h; exact lt_irrefl _ h
    have h' : mm b a < mm a x := by rw [mm_comm b a, mm_comm a x]; exact h
    have e : mm b x = mm b a := mm_iso h'
    refine ⟨fun h' => hxb h'.symm, fun h' => hab h'.symm, hxa, e, ?_⟩
    rw [e, mm_comm b a]; exact h

end PhyloCSP.T95Aux



namespace PhyloCSP.T95Aux

open PhyloCSP

def side (a b x : Z) : Prop := x = a ∨ fraisseRel b x a = true

def orient (K : Set Z) (o : Z → Z → Bool) (a b : Z) : Prop :=
  ∃ x y, x ∈ K ∧ y ∈ K ∧ side a b x ∧ side b a y ∧ o x y = true

lemma side_iff' {a b : Z} (hab : a ≠ b) (x : Z) : side a b x ↔ mm a b < mm x a := side_iff hab x

def ordP (K : Set Z) (o : Z → Z → Bool) (a b : Z) : Prop := a ≠ b ∧ orient K o a b

section
variable (K : Set Z) (o : Z → Z → Bool)
  (hirr : ∀ a, o a a ≠ true)
  (htr : ∀ a b c, o a b = true → o b c = true → o a c = true)
  (htri : ∀ a b, a ≠ b → o a b = true ∨ o b a = true)
  (hNB : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a ≠ b → a ≠ c → b ≠ c → fraisseRel a b c = true →
    ¬ Between (fun u v => o u v = true) a b c)
  (hcone : ∀ a b : Z, a ≠ b → ∃ x ∈ K, side a b x)
include hirr htr

omit hirr htr in
lemma mm_approx {u v x y : Z} (hx : mm u v < mm x u) (hy : mm u v < mm y v) :
    mm x y = mm u v := by
  have h1 : mm v u < mm u x := by rw [mm_comm v u, mm_comm u x]; exact hx
  have h2 : mm v x = mm v u := mm_iso h1
  have h3 : mm x v < mm v y := by
    rw [mm_comm x v, h2, mm_comm v u, mm_comm v y]; exact hy
  rw [mm_iso h3, mm_comm x v, h2, mm_comm]

omit hirr htr in
lemma ne_of_mm_lt_top {u v : Z} (h : mm u v < ⊤) : u ≠ v := by
  rintro rfl; rw [mm_self] at h; exact lt_irrefl _ h

lemma asym {a b : Z} (h1 : o a b = true) (h2 : o b a = true) : False :=
  hirr a (htr a b a h1 h2)

omit hirr htr in
/-- outgroup fact: `x, x'` close to `a`, `y` close to `b`. -/
lemma fr_of_close {a b x x' y : Z} (hab : a ≠ b) (hx : mm a b < mm x a) (hx' : mm a b < mm x' a)
    (hy : mm a b < mm y b) (hne : x ≠ x') : fraisseRel y x x' = true := by
  have hyx : mm y x = mm a b := by rw [mm_comm]; exact mm_approx hx hy
  have hyx' : mm y x' = mm a b := by rw [mm_comm]; exact mm_approx hx' hy
  have hab' : mm a b < ⊤ := mm_lt_top_of_ne hab
  rw [fr_iff]
  refine ⟨ne_of_mm_lt_top (hyx ▸ hab'), ne_of_mm_lt_top (hyx' ▸ hab'), hne, by rw [hyx, hyx'], ?_⟩
  rw [hyx]
  have := mm_ultra x a x'
  rw [mm_comm a x'] at this
  exact lt_of_lt_of_le (lt_min hx hx') this

include htri hNB in
/-- well-definedness of the cone orientation. -/
lemma wd {a b x x' y y' : Z} (hab : a ≠ b) (hxK : x ∈ K) (hx'K : x' ∈ K) (hyK : y ∈ K)
    (hy'K : y' ∈ K) (hx : mm a b < mm x a) (hx' : mm a b < mm x' a) (hy : mm a b < mm y b)
    (hy' : mm a b < mm y' b) (h : o x y = true) : o x' y' = true := by
  have hab' : mm a b < ⊤ := mm_lt_top_of_ne hab
  have nxy : x ≠ y := ne_of_mm_lt_top ((mm_approx hx hy) ▸ hab')
  have nx'y' : x' ≠ y' := ne_of_mm_lt_top ((mm_approx hx' hy') ▸ hab')
  have nxy' : x ≠ y' := ne_of_mm_lt_top ((mm_approx hx hy') ▸ hab')
  have nx'y : x' ≠ y := ne_of_mm_lt_top ((mm_approx hx' hy) ▸ hab')
  have hba : b ≠ a := fun h => hab h.symm
  have hy1 : mm b a < mm y b := by rw [mm_comm]; exact hy
  have hy1' : mm b a < mm y' b := by rw [mm_comm]; exact hy'
  have hx1 : mm b a < mm x a := by rw [mm_comm]; exact hx
  have hx1' : mm b a < mm x' a := by rw [mm_comm]; exact hx'
  by_contra hc
  have h2 : o y' x' = true := by
    rcases htri x' y' nx'y' with h' | h'
    · exact absurd h' hc
    · exact h'
  by_cases e1 : x = x'
  · subst e1
    by_cases e2 : y = y'
    · subst e2; exact asym o hirr htr h h2
    · have hf : fraisseRel x y y' = true := fr_of_close hba hy1 hy1' hx1 e2
      exact hNB x hxK y hyK y' hy'K nxy nxy' e2 hf (Or.inr ⟨h2, h⟩)
  · by_cases e2 : y = y'
    · subst e2
      have hf : fraisseRel y x x' = true := fr_of_close hab hx hx' hy e1
      exact hNB y hyK x hxK x' hx'K (Ne.symm nxy) (Ne.symm nx'y) e1 hf (Or.inl ⟨h, h2⟩)
    · have f1 : fraisseRel y x x' = true := fr_of_close hab hx hx' hy e1
      have f2 : fraisseRel y' x x' = true := fr_of_close hab hx hx' hy' e1
      have f3 : fraisseRel x y y' = true := fr_of_close hba hy1 hy1' hx1 e2
      have f4 : fraisseRel x' y y' = true := fr_of_close hba hy1 hy1' hx1' e2
      rcases htri x x' e1 with hxx | hxx
      · -- y not between x x' ⇒ x' < y
        have hx'y : o x' y = true := by
          rcases htri x' y nx'y with h' | h'
          · exact h'
          · exact absurd (Or.inl ⟨h, h'⟩) (hNB y hyK x hxK x' hx'K (Ne.symm nxy) (Ne.symm nx'y) e1 f1)
        -- y' not between x x' ⇒ y' < x
        have hy'x : o y' x = true := by
          rcases htri y' x (Ne.symm nxy') with h' | h'
          · exact h'
          · exact absurd (Or.inl ⟨h', h2⟩) (hNB y' hy'K x hxK x' hx'K (Ne.symm nxy') (Ne.symm nx'y') e1 f2)
        exact hNB x hxK y hyK y' hy'K nxy nxy' e2 f3 (Or.inr ⟨hy'x, h⟩)
      · -- y' < x' < x < y : x' between y' and y
        have hx'y : o x' y = true := htr _ _ _ hxx h
        exact hNB x' hx'K y hyK y' hy'K nx'y nx'y' e2 f4 (Or.inr ⟨h2, hx'y⟩)

omit hirr htr in
include hcone in
lemma approx (u : Z) (s : Finset Z) (hu : u ∉ s) : ∃ x ∈ K, ∀ v ∈ s, mm u v < mm x u := by
  rcases s.eq_empty_or_nonempty with he | hne
  · subst he
    obtain ⟨w, hw⟩ : ∃ w : Z, w ≠ u := by
      by_cases h : u = (show Z from (∅ : Finset ℚ))
      · refine ⟨(show Z from ({0} : Finset ℚ)), ?_⟩
        rw [h]; exact Finset.singleton_ne_empty (0 : ℚ)
      · exact ⟨_, fun h' => h h'.symm⟩
    obtain ⟨x, hxK, _⟩ := hcone u w (Ne.symm hw)
    exact ⟨x, hxK, by simp⟩
  · obtain ⟨v0, hv0, hmax⟩ := s.exists_max_image (fun v => mm u v) hne
    have huv : u ≠ v0 := fun h => hu (h ▸ hv0)
    obtain ⟨x, hxK, hxs⟩ := hcone u v0 huv
    rw [side_iff' huv] at hxs
    exact ⟨x, hxK, fun v hv => lt_of_le_of_lt (hmax v hv) hxs⟩

include htri hNB in
lemma orient_iff {a b x y : Z} (hab : a ≠ b) (hxK : x ∈ K) (hyK : y ∈ K)
    (hx : mm a b < mm x a) (hy : mm a b < mm y b) : orient K o a b ↔ o x y = true := by
  constructor
  · rintro ⟨x0, y0, hx0K, hy0K, hx0, hy0, h⟩
    rw [side_iff' hab] at hx0
    rw [side_iff' (Ne.symm hab), mm_comm b a] at hy0
    exact wd K o hirr htr htri hNB hab hx0K hxK hy0K hyK hx0 hx hy0 hy h
  · intro h
    refine ⟨x, y, hxK, hyK, (side_iff' hab x).2 hx, ?_, h⟩
    rw [side_iff' (Ne.symm hab), mm_comm b a]; exact hy

include htri hNB hcone in
lemma ordP_total {a b : Z} (hab : a ≠ b) : ordP K o a b ∨ ordP K o b a := by
  obtain ⟨x, hxK, hx⟩ := approx K hcone a {b} (by simpa using hab)
  obtain ⟨y, hyK, hy⟩ := approx K hcone b {a} (by simpa using Ne.symm hab)
  simp only [Finset.mem_singleton, forall_eq] at hx hy
  rw [mm_comm b a] at hy
  have nxy : x ≠ y := ne_of_mm_lt_top ((mm_approx hx hy) ▸ mm_lt_top_of_ne hab)
  rcases htri x y nxy with h | h
  · exact Or.inl ⟨hab, (orient_iff K o hirr htr htri hNB hab hxK hyK hx hy).2 h⟩
  · right
    refine ⟨Ne.symm hab, ?_⟩
    rw [mm_comm a b] at hx hy
    exact (orient_iff K o hirr htr htri hNB (Ne.symm hab) hyK hxK hy hx).2 h

include htri hNB hcone in
lemma ordP_asym {a b : Z} (h1 : ordP K o a b) (h2 : ordP K o b a) : False := by
  obtain ⟨hab, ho1⟩ := h1
  obtain ⟨x, hxK, hx⟩ := approx K hcone a {b} (by simpa using hab)
  obtain ⟨y, hyK, hy⟩ := approx K hcone b {a} (by simpa using Ne.symm hab)
  simp only [Finset.mem_singleton, forall_eq] at hx hy
  have e1 := (orient_iff K o hirr htr htri hNB hab hxK hyK hx (by rw [mm_comm]; exact hy)).1 ho1
  have e2 := (orient_iff K o hirr htr htri hNB (Ne.symm hab) hyK hxK hy
    (by rw [mm_comm]; exact hx)).1 h2.2
  exact asym o hirr htr e1 e2

omit hirr htr in
/-- approximants for three distinct leaves. -/
lemma approx3 (hc : ∀ a b : Z, a ≠ b → ∃ x ∈ K, side a b x) {a b c : Z} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ xa ∈ K, ∃ xb ∈ K, ∃ xc ∈ K,
      mm a b < mm xa a ∧ mm a c < mm xa a ∧ mm a b < mm xb b ∧ mm b c < mm xb b ∧
      mm a c < mm xc c ∧ mm b c < mm xc c := by
  obtain ⟨xa, ha, hxa⟩ := approx K hc a {b, c} (by simp [hab, hac])
  obtain ⟨xb, hb, hxb⟩ := approx K hc b {a, c} (by simp [Ne.symm hab, hbc])
  obtain ⟨xc, hcK, hxc⟩ := approx K hc c {a, b} (by simp [Ne.symm hac, Ne.symm hbc])
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hxa hxb hxc
  refine ⟨xa, ha, xb, hb, xc, hcK, hxa.1, hxa.2, ?_, hxb.2, ?_, ?_⟩
  · rw [mm_comm]; exact hxb.1
  · rw [mm_comm]; exact hxc.1
  · rw [mm_comm]; exact hxc.2

include htri hNB hcone in
lemma ordP_trans {a b c : Z} (h1 : ordP K o a b) (h2 : ordP K o b c) : ordP K o a c := by
  by_cases hac : a = c
  · subst hac; exact (ordP_asym K o hirr htr htri hNB hcone h1 h2).elim
  obtain ⟨hab, ho1⟩ := h1
  obtain ⟨hbc, ho2⟩ := h2
  obtain ⟨xa, ha, xb, hb, xc, hc, h1, h2, h3, h4, h5, h6⟩ := approx3 K hcone hab hac hbc
  have e1 := (orient_iff K o hirr htr htri hNB hab ha hb h1 h3).1 ho1
  have e2 := (orient_iff K o hirr htr htri hNB hbc hb hc h4 h6).1 ho2
  exact ⟨hac, (orient_iff K o hirr htr htri hNB hac ha hc h2 h5).2 (htr _ _ _ e1 e2)⟩

omit hirr htr in
lemma mm_le_of_mem_cluster {a b x : Z} (hab : a ≠ b) (hx : x ∈ clusterSet fraisseRel a b) :
    mm a b ≤ mm x a := by
  rcases hx with rfl | rfl | hx
  · rw [mm_self]; exact le_top
  · rw [mm_comm]
  · by_contra hlt; push Not at hlt
    have hxa : x ≠ a := by rintro rfl; rw [mm_self] at hlt; exact not_top_lt hlt
    have hxb : x ≠ b := by rintro rfl; rw [mm_comm] at hlt; exact lt_irrefl _ hlt
    have hxb' : mm x b = mm x a := mm_iso hlt
    have : fraisseRel x a b = true := by
      rw [fr_iff]; exact ⟨hxa, hxb, hab, hxb'.symm, hlt⟩
    rw [this] at hx; exact Bool.noConfusion hx

include htri hNB hcone in
lemma ordP_convex : IsConvexOrder fraisseRel (ordP K o) := by
  intro a b hab x hx y hy z hxz hzy
  by_contra hz
  have hz' : fraisseRel z a b = true := by
    simp only [clusterSet, Set.mem_ofPred_eq, not_or] at hz
    obtain ⟨_, _, h⟩ := hz
    simpa using h
  rw [fr_iff] at hz'
  obtain ⟨hza, hzb, _, hzab, hzlt⟩ := hz'
  by_cases hxy : x = y
  · subst hxy; exact ordP_asym K o hirr htr htri hNB hcone hxz hzy
  have hxa := mm_le_of_mem_cluster hab hx
  have hya := mm_le_of_mem_cluster hab hy
  have hzx : mm z x = mm z a := mm_iso (lt_of_lt_of_le hzlt (by rw [mm_comm a x]; exact hxa))
  have hzy' : mm z y = mm z a := mm_iso (lt_of_lt_of_le hzlt (by rw [mm_comm a y]; exact hya))
  have hxy' : mm z a < mm x y := by
    have := mm_ultra x a y
    exact lt_of_lt_of_le (lt_of_lt_of_le hzlt (le_min hxa (by rw [mm_comm a y]; exact hya))) this
  have hzx_ne : z ≠ x := hxz.1.symm
  have hzy_ne : z ≠ y := hzy.1
  -- approximants
  obtain ⟨xz, hzK, xx, hxK, xy, hyK, h1, h2, h3, h4, h5, h6⟩ :=
    approx3 K hcone hzx_ne hzy_ne hxy
  -- orientation facts
  have e1 : o xx xz = true := (orient_iff K o hirr htr htri hNB hxz.1 hxK hzK
    (by rw [mm_comm x z]; exact h3) (by rw [mm_comm x z]; exact h1)).1 hxz.2
  have e2 : o xz xy = true := (orient_iff K o hirr htr htri hNB hzy.1 hzK hyK h2 h5).1 hzy.2
  have m1 : mm xz xx = mm z x := mm_approx h1 h3
  have m2 : mm xz xy = mm z y := mm_approx h2 h5
  have m3 : mm xx xy = mm x y := mm_approx h4 h6
  have hfr : fraisseRel xz xx xy = true := by
    rw [fr_iff]
    have t1 : mm z a < ⊤ := lt_of_lt_of_le hzlt le_top
    refine ⟨ne_of_mm_lt_top (by rw [m1, hzx]; exact t1), ne_of_mm_lt_top (by rw [m2, hzy']; exact t1),
      ne_of_mm_lt_top (by rw [m3]; exact mm_lt_top_of_ne hxy), by rw [m1, m2, hzx, hzy'], ?_⟩
    rw [m1, m3, hzx]; exact hxy'
  have nzx : xz ≠ xx := ne_of_mm_lt_top (by rw [m1, hzx]; exact lt_of_lt_of_le hzlt le_top)
  have nzy : xz ≠ xy := ne_of_mm_lt_top (by rw [m2, hzy']; exact lt_of_lt_of_le hzlt le_top)
  have nxy : xx ≠ xy := ne_of_mm_lt_top (by rw [m3]; exact mm_lt_top_of_ne hxy)
  exact hNB xz hzK xx hxK xy hyK nzx nzy nxy hfr (Or.inl ⟨e1, e2⟩)

include htri hNB in
lemma ordP_imp {x y : Z} (hxK : x ∈ K) (hyK : y ∈ K) (h : ordP K o x y) : o x y = true := by
  obtain ⟨hxy, ho⟩ := h
  refine (orient_iff K o hirr htr htri hNB hxy hxK hyK ?_ ?_).1 ho
  · rw [mm_self]; exact mm_lt_top_of_ne hxy
  · rw [mm_self]; exact mm_lt_top_of_ne hxy

end

end PhyloCSP.T95Aux



namespace PhyloCSP.T95Aux

open MeasureTheory Filter Topology
open scoped ENNReal

/-- dyadic cells -/
def dy (k : ℕ) (j : ℤ) : Set ℝ := {x | ⌊x * 2 ^ k⌋ = j}

lemma dy_meas (k : ℕ) (j : ℤ) : MeasurableSet (dy k j) :=
  (measurableSet_singleton j).preimage ((measurable_id.mul_const _).floor)

lemma dy_disj (k : ℕ) : Pairwise (Function.onFun Disjoint (dy k)) := by
  intro j j' h
  exact Set.disjoint_left.2 (fun x hx hx' => h ((show _ = j from hx).symm.trans hx'))

lemma dy_union (k : ℕ) : (⋃ j, dy k j) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨_, rfl⟩

lemma dy_close {k : ℕ} {j : ℤ} {x y : ℝ} (hx : x ∈ dy k j) (hy : y ∈ dy k j) :
    |x - y| < 1 / 2 ^ k := by
  have h := Int.abs_sub_lt_one_of_floor_eq_floor ((show _ = j from hx).trans (show _ = j from hy).symm)
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  rw [← sub_mul, abs_mul, abs_of_pos hp] at h
  rw [lt_div_iff₀ hp]; exact h

lemma cover {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L : Ω → Measure ℝ) (hL : Measurable L) (hLp : ∀ ω, IsProbabilityMeasure (L ω))
    (Y : ℕ → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (hjoint : ∀ (n : ℕ) (A : Fin n → Set ℝ), (∀ i, MeasurableSet (A i)) →
      ∀ B : Set (Measure ℝ), MeasurableSet B →
        P {ω | L ω ∈ B ∧ ∀ i : Fin n, Y i ω ∈ A i} = ∫⁻ ω in {ω | L ω ∈ B}, ∏ i, L ω (A i) ∂P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, L ω {t} ≠ 0 → ∃ i, Y i ω = t := by
  have key : ∀ M : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ, ((M : ℝ≥0∞) + 1)⁻¹ ≤ L ω {t} → ∃ i, Y i ω = t := by
    intro M
    set δ : ℝ≥0∞ := ((M : ℝ≥0∞) + 1)⁻¹ with hδ
    have hδ0 : δ ≠ 0 := by simp [hδ]
    have hδ1 : δ ≤ 1 := by rw [hδ]; exact ENNReal.inv_le_one.2 le_add_self
    let F : ℕ → ℕ → Set Ω := fun n k =>
      ⋃ j : ℤ, {ω | L ω ∈ {μ : Measure ℝ | δ ≤ μ (dy k j)} ∧ ∀ i : Fin n, Y i ω ∈ (dy k j)ᶜ}
    let G : Set Ω := ⋂ n, ⋃ K, ⋂ (k : ℕ) (_ : K ≤ k), F n k
    have hBmeas : ∀ k j, MeasurableSet {μ : Measure ℝ | δ ≤ μ (dy k j)} :=
      fun k j => measurableSet_le measurable_const (Measure.measurable_coe (dy_meas k j))
    -- bound on F
    have hF : ∀ n k, P (F n k) ≤ ((M : ℝ≥0∞) + 1) * (1 - δ) ^ n := by
      intro n k
      refine le_trans (measure_iUnion_le _) ?_
      have h1 : ∀ j : ℤ, P {ω | L ω ∈ {μ : Measure ℝ | δ ≤ μ (dy k j)} ∧
          ∀ i : Fin n, Y i ω ∈ (dy k j)ᶜ} ≤ (1 - δ) ^ n * P {ω | δ ≤ L ω (dy k j)} := by
        intro j
        rw [hjoint n (fun _ => (dy k j)ᶜ) (fun _ => (dy_meas k j).compl) _ (hBmeas k j)]
        rw [← setLIntegral_const]
        apply setLIntegral_mono' ((hBmeas k j).preimage hL)
        intro ω hω
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [prob_compl_eq_one_sub (dy_meas k j)]
        gcongr
        exact hω
      refine le_trans (ENNReal.tsum_le_tsum h1) ?_
      rw [ENNReal.tsum_mul_left, mul_comm]
      gcongr
      -- ∑ P{δ ≤ L(I_j)} ≤ M+1
      have hmeasj : ∀ j : ℤ, MeasurableSet {ω | δ ≤ L ω (dy k j)} :=
        fun j => (hBmeas k j).preimage hL
      calc ∑' j, P {ω | δ ≤ L ω (dy k j)}
          = ∑' j, ∫⁻ ω, Set.indicator {ω | δ ≤ L ω (dy k j)} 1 ω ∂P := by
            congr 1; ext j; rw [lintegral_indicator_one (hmeasj j)]
        _ = ∫⁻ ω, ∑' j, Set.indicator {ω | δ ≤ L ω (dy k j)} 1 ω ∂P := by
            rw [lintegral_tsum]
            intro j; exact (measurable_one.indicator (hmeasj j)).aemeasurable
        _ ≤ ∫⁻ _, ((M : ℝ≥0∞) + 1) ∂P := by
            apply lintegral_mono
            intro ω
            have hsum : δ * ∑' j, Set.indicator {ω | δ ≤ L ω (dy k j)} 1 ω ≤ 1 := by
              rw [← ENNReal.tsum_mul_left]
              calc ∑' j, δ * Set.indicator {ω | δ ≤ L ω (dy k j)} 1 ω
                  ≤ ∑' j, L ω (dy k j) := by
                    apply ENNReal.tsum_le_tsum; intro j
                    by_cases hj : δ ≤ L ω (dy k j)
                    · simp [hj]
                    · simp [Set.indicator_of_notMem (show ω ∉ {ω | δ ≤ L ω (dy k j)} from hj)]
                _ = L ω (⋃ j, dy k j) := (measure_iUnion (dy_disj k) (dy_meas k)).symm
                _ ≤ 1 := prob_le_one
            have hδinv : δ⁻¹ = (M : ℝ≥0∞) + 1 := by rw [hδ, inv_inv]
            rw [← hδinv]
            rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact hsum
        _ = (M : ℝ≥0∞) + 1 := by simp
    -- G is null
    have hG : P G = 0 := by
      have hb : ∀ n, P G ≤ ((M : ℝ≥0∞) + 1) * (1 - δ) ^ n := by
        intro n
        have hmono : Monotone (fun K : ℕ => ⋂ (k : ℕ) (_ : K ≤ k), F n k) := by
          intro K K' hKK' ω hω
          simp only [Set.mem_iInter] at hω ⊢
          intro k hk; exact hω k (le_trans hKK' hk)
        calc P G ≤ P (⋃ K, ⋂ (k : ℕ) (_ : K ≤ k), F n k) := measure_mono (Set.iInter_subset _ n)
          _ = ⨆ K, P (⋂ (k : ℕ) (_ : K ≤ k), F n k) := hmono.measure_iUnion
          _ ≤ ((M : ℝ≥0∞) + 1) * (1 - δ) ^ n := by
            apply iSup_le; intro K
            exact le_trans (measure_mono (Set.iInter₂_subset K (le_refl K)))
              (hF n K)
      have ht : Tendsto (fun n : ℕ => ((M : ℝ≥0∞) + 1) * (1 - δ) ^ n) atTop (𝓝 0) := by
        have h1 : (1 : ℝ≥0∞) - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ0
        have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1)
          (Or.inr (show ((M : ℝ≥0∞) + 1) ≠ ⊤ by simp))
        simpa using this
      exact le_antisymm (ge_of_tendsto' ht hb) bot_le
    -- conclusion
    have hae : ∀ᵐ ω ∂P, ω ∉ G := measure_eq_zero_iff_ae_notMem.1 hG
    filter_upwards [hae] with ω hω t ht
    by_contra hno
    push Not at hno
    apply hω
    simp only [G, F, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    intro n
    -- choose K with 1/2^K < |Y i ω - t| for all i < n
    have hpos : ∀ i : Fin n, ∃ K : ℕ, 1 / (2 : ℝ) ^ K < |Y i ω - t| := by
      intro i
      have h0 : 0 < |Y i ω - t| := abs_pos.2 (sub_ne_zero.2 (hno i))
      obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one h0 (show (1 / 2 : ℝ) < 1 by norm_num)
      exact ⟨K, by rw [one_div_pow] at hK; exact hK⟩
    choose Ki hKi using hpos
    refine ⟨Finset.univ.sup Ki, fun k hk => ⟨⌊t * 2 ^ k⌋, ?_, ?_⟩⟩
    · exact le_trans ht (measure_mono (fun x hx => by
        rw [Set.mem_singleton_iff] at hx; subst hx; rfl))
    · intro i hi
      have hti : t ∈ dy k ⌊t * 2 ^ k⌋ := rfl
      have hc := dy_close hi hti
      have hle : Ki i ≤ k := le_trans (Finset.le_sup (Finset.mem_univ i)) hk
      have : 1 / (2 : ℝ) ^ k ≤ 1 / 2 ^ (Ki i) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hle)
      linarith [hKi i]
  filter_upwards [ae_all_iff.2 key] with ω hω t ht
  obtain ⟨M, hM⟩ := ENNReal.exists_inv_nat_lt ht
  refine hω M t (le_trans ?_ hM.le)
  exact ENNReal.inv_le_inv.2 le_self_add

end PhyloCSP.T95Aux



namespace PhyloCSP.T95Aux

open PhyloCSP MeasureTheory Filter Topology
open scoped ENNReal

instance instInfZ : Infinite Z := inferInstanceAs (Infinite (Finset ℚ))
noncomputable instance instDenZ : Denumerable Z := Denumerable.ofEncodableOfInfinite Z
noncomputable def en : ℕ ≃ Z := (Denumerable.eqv Z).symm

open Classical in
noncomputable def avg (e : ℕ ≃ Z) (o : Z → Z → Bool) (x : Z) (n : ℕ) : ℝ :=
  ((((Finset.range n).filter (fun i => precRel o (e i) x)).card : ℝ) +
    (((Finset.range n).filter (fun i => simRel o (e i) x)).card : ℝ) / 2) / n

noncomputable def clip (c : ℝ) : ℝ := max 0 (min 1 c)

noncomputable def rk (o : Z → Z → Bool) (x : Z) : ℝ :=
  clip (limsup (fun n => avg en o x n) atTop)

def Kt (o : Z → Z → Bool) (t : ℝ) : Set Z := {x | rk o x = t}

open Classical in
noncomputable def ordT (o : Z → Z → Bool) (t : ℝ) (a b : Z) : Bool :=
  if ordP (Kt o t) o a b then true else false

lemma clip_mem (c : ℝ) : clip c ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clip_of_mem {c : ℝ} (h : c ∈ Set.Icc (0 : ℝ) 1) : clip c = c := by
  unfold clip; rw [min_eq_right h.2, max_eq_right h.1]

/-! measurability -/

lemma meas_coord (a b : Z) : Measurable (fun o : Z → Z → Bool => o a b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

lemma meas_true (a b : Z) : Measurable (fun o : Z → Z → Bool => o a b = true) :=
  (meas_coord a b).eq_const true

lemma meas_simRel (x y : Z) : Measurable (fun o : Z → Z → Bool => simRel o x y) := by
  unfold simRel
  exact Measurable.or measurable_const
    (Measurable.forall fun a => Measurable.imp measurable_const ((meas_true a x).iff (meas_true a y)))

lemma meas_precRel (x y : Z) : Measurable (fun o : Z → Z → Bool => precRel o x y) := by
  unfold precRel
  exact (meas_true x y).and (meas_simRel x y).not

lemma meas_card (p : ℕ → (Z → Z → Bool) → Prop) [∀ i o, Decidable (p i o)]
    (hp : ∀ i, Measurable (p i)) (n : ℕ) :
    Measurable (fun o => ((((Finset.range n).filter (fun i => p i o)).card : ℕ) : ℝ)) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact Finset.measurable_sum _ (fun i _ => Measurable.ite (hp i).setOf measurable_const measurable_const)

lemma meas_avg (e : ℕ ≃ Z) (x : Z) (n : ℕ) : Measurable (fun o => avg e o x n) := by
  classical
  unfold avg
  refine Measurable.div_const (Measurable.add ?_ (Measurable.div_const ?_ _)) _
  · exact meas_card (fun i o => precRel o (e i) x) (fun i => meas_precRel _ _) n
  · exact meas_card (fun i o => simRel o (e i) x) (fun i => meas_simRel _ _) n

lemma meas_rk (x : Z) : Measurable (fun o => rk o x) := by
  unfold rk clip
  exact (continuous_const.max (continuous_const.min continuous_id)).measurable.comp
    (Measurable.limsup fun n => meas_avg en x n)

lemma meas_rk' : Measurable (fun o : Z → Z → Bool => fun x => rk o x) :=
  measurable_pi_lambda _ meas_rk

lemma meas_ordT : Measurable (fun o : Z → Z → Bool => fun t a b => ordT o t a b) := by
  classical
  refine measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun a =>
    measurable_pi_lambda _ fun b => ?_
  unfold ordT
  refine Measurable.ite ?_ measurable_const measurable_const
  refine measurableSet_setOfPred.2 ?_
  unfold ordP orient Kt
  simp only [Set.mem_setOf_eq]
  exact measurable_const.and (Measurable.exists fun x => Measurable.exists fun y =>
    ((meas_rk x).eq_const t).and (((meas_rk y).eq_const t).and
      (measurable_const.and (measurable_const.and (meas_true x y)))))

/-! averages -/

lemma avg_nonneg (e : ℕ ≃ Z) (o : Z → Z → Bool) (x : Z) (n : ℕ) : 0 ≤ avg e o x n := by
  unfold avg; positivity

open Classical in
lemma avg_le_one (e : ℕ ≃ Z) (o : Z → Z → Bool) (x : Z) (n : ℕ) : avg e o x n ≤ 1 := by
  unfold avg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [div_le_one (by exact_mod_cast hn)]
  set A := (Finset.range n).filter (fun i => precRel o (e i) x)
  set B := (Finset.range n).filter (fun i => simRel o (e i) x)
  have hd : A ∩ B = ∅ := by
    ext i; simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact h1.2 h2
  have h1 := Finset.card_union_add_card_inter A B
  rw [hd, Finset.card_empty, add_zero] at h1
  have h2 : (A ∪ B).card ≤ n := by
    have hA : A ⊆ Finset.range n := Finset.filter_subset _ _
    have hB : B ⊆ Finset.range n := Finset.filter_subset _ _
    simpa using Finset.card_le_card (Finset.union_subset hA hB)
  have h3 : (A.card : ℝ) + B.card ≤ n := by exact_mod_cast (h1 ▸ h2)
  have h4 : (0 : ℝ) ≤ B.card := by positivity
  linarith

lemma rk_of_tendsto {o : Z → Z → Bool} {x : Z} {c : ℝ}
    (h : Tendsto (fun n => avg en o x n) atTop (𝓝 c)) : rk o x = c ∧ c ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ge_of_tendsto' h (fun n => avg_nonneg _ _ _ _), le_of_tendsto' h (fun n => avg_le_one _ _ _ _)⟩
  refine ⟨?_, hc⟩
  unfold rk; rw [h.limsup_eq, clip_of_mem hc]

open Classical in
lemma tendsto_avg {e : ℕ ≃ Z} {o : Z → Z → Bool} {x : Z} {A B : ℝ}
    (h1 : Tendsto (fun n : ℕ =>
        (((Finset.range n).filter (fun i => precRel o (e i) x)).card : ℝ) / n) atTop (𝓝 A))
    (h2 : Tendsto (fun n : ℕ =>
        (((Finset.range n).filter (fun i => simRel o (e i) x)).card : ℝ) / n) atTop (𝓝 B)) :
    Tendsto (fun n => avg e o x n) atTop (𝓝 (A + B / 2)) := by
  refine (h1.add (h2.div_const 2)).congr (fun n => ?_)
  unfold avg; ring

/-! transport by automorphisms -/

lemma autF_apply {g : Equiv.Perm Z} (hg : g ∈ AutF) (a b c : Z) :
    fraisseRel (g a) (g b) (g c) = fraisseRel a b c := hg a b c

lemma simRel_comp {g : Equiv.Perm Z} (hg : g ∈ AutF) (o : Z → Z → Bool) (x y : Z) :
    simRel (fun a b => o (g a) (g b)) x y ↔ simRel o (g x) (g y) := by
  unfold simRel
  constructor
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · right; intro a' ha'
      have := h (g.symm a') (by rw [← autF_apply hg, Equiv.apply_symm_apply]; exact ha')
      simpa using this
  · rintro (h | h)
    · exact Or.inl (g.injective h)
    · right; intro a ha
      exact h (g a) (by rw [autF_apply hg]; exact ha)

lemma precRel_comp {g : Equiv.Perm Z} (hg : g ∈ AutF) (o : Z → Z → Bool) (x y : Z) :
    precRel (fun a b => o (g a) (g b)) x y ↔ precRel o (g x) (g y) := by
  unfold precRel; rw [simRel_comp hg]

open Classical in
lemma avg_comp {g : Equiv.Perm Z} (hg : g ∈ AutF) (o : Z → Z → Bool) (x : Z) (n : ℕ) :
    avg en (fun a b => o (g a) (g b)) x n = avg (en.trans g) o (g x) n := by
  unfold avg
  have e1 : (Finset.range n).filter (fun i => precRel (fun a b => o (g a) (g b)) (en i) x) =
      (Finset.range n).filter (fun i => precRel o ((en.trans g) i) (g x)) :=
    Finset.filter_congr (fun i _ => by rw [precRel_comp hg, Equiv.trans_apply])
  have e2 : (Finset.range n).filter (fun i => simRel (fun a b => o (g a) (g b)) (en i) x) =
      (Finset.range n).filter (fun i => simRel o ((en.trans g) i) (g x)) :=
    Finset.filter_congr (fun i _ => by rw [simRel_comp hg, Equiv.trans_apply])
  rw [e1, e2]

lemma side_comp {g : Equiv.Perm Z} (hg : g ∈ AutF) (a b x : Z) :
    side a b x ↔ side (g a) (g b) (g x) := by
  unfold side; rw [autF_apply hg, g.injective.eq_iff]

lemma ordP_comp {g : Equiv.Perm Z} (hg : g ∈ AutF) (o : Z → Z → Bool) (K K' : Set Z)
    (hK : ∀ x, x ∈ K' ↔ g x ∈ K) (a b : Z) :
    ordP K' (fun a b => o (g a) (g b)) a b ↔ ordP K o (g a) (g b) := by
  unfold ordP orient
  rw [g.injective.ne_iff]
  constructor
  · rintro ⟨hab, x, y, hx, hy, sx, sy, h⟩
    exact ⟨hab, g x, g y, (hK x).1 hx, (hK y).1 hy, (side_comp hg a b x).1 sx,
      (side_comp hg b a y).1 sy, h⟩
  · rintro ⟨hab, x, y, hx, hy, sx, sy, h⟩
    refine ⟨hab, g.symm x, g.symm y, (hK _).2 (by simpa using hx), (hK _).2 (by simpa using hy),
      (side_comp hg a b _).2 (by simpa using sx), (side_comp hg b a _).2 (by simpa using sy),
      by simpa using h⟩

/-! cone sequences -/

noncomputable def qab (a b : Z) : ℚ := (mm a b).untopD 0

noncomputable def cseq (a b : Z) (m : ℕ) : Z := (show Finset ℚ from symmDiff (zs a) {qab a b + m + 1})

lemma mm_cseq (a b : Z) (m : ℕ) : mm (cseq a b m) a = ((qab a b + m + 1 : ℚ) : WithTop ℚ) := by
  unfold mm cseq
  change (symmDiff (symmDiff (zs a) {qab a b + m + 1}) (zs a)).min = _
  rw [symmDiff_comm, symmDiff_symmDiff_cancel_left]
  simp

lemma cseq_inj (a b : Z) : Function.Injective (cseq a b) := by
  intro m m' h
  have h1 := congrArg (fun s : Z => mm s a) h
  simp only [mm_cseq] at h1
  have : ((m : ℚ)) = m' := by
    have := WithTop.coe_injective h1
    linarith
  exact_mod_cast this

lemma side_cseq {a b : Z} (hab : a ≠ b) (m : ℕ) : side a b (cseq a b m) := by
  rw [side_iff' hab, mm_cseq]
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 (mm_lt_top_of_ne hab).ne
  have hqab : qab a b = q := by unfold qab; rw [← hq, WithTop.untopD_coe]
  rw [← hq, hqab, WithTop.coe_lt_coe]
  have : (0 : ℚ) ≤ m := by positivity
  linarith

/-! finite permutations -/

lemma exists_fin_perm {n : ℕ} (f g : Fin n → Z) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm Z, (∀ i, σ (f i) = g i) ∧ {z | σ z ≠ z}.Finite := by
  classical
  let S : Finset Z := Finset.univ.image f ∪ Finset.univ.image g
  let f' : Fin n → {z // z ∈ S} := fun i => ⟨f i, by simp [S]⟩
  let g' : Fin n → {z // z ∈ S} := fun i => ⟨g i, by simp [S]⟩
  obtain ⟨σS, hσS⟩ := Equiv.Perm.exists_extending_pair f' g'
    (fun i j h => hf (congrArg Subtype.val h)) (fun i j h => hg (congrArg Subtype.val h))
  refine ⟨Equiv.Perm.ofSubtype σS, fun i => ?_, ?_⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_mem σS (show f i ∈ S by simp [S])]
    exact congrArg Subtype.val (hσS i)
  · refine (S.finite_toSet).subset ?_
    intro z hz
    by_contra hzS
    exact hz (Equiv.Perm.ofSubtype_apply_of_not_mem σS hzS)

end PhyloCSP.T95Aux



namespace PhyloCSP.T95Aux

open PhyloCSP MeasureTheory Filter Topology

lemma ord_facts (o : Z → Z → Bool) (h : IsStrictTotalOrder Z (fun a b => o a b = true)) :
    (∀ a, o a a ≠ true) ∧ (∀ a b c, o a b = true → o b c = true → o a c = true) ∧
      (∀ a b, a ≠ b → o a b = true ∨ o b a = true) := by
  refine ⟨fun a => irrefl_of (fun a b => o a b = true) a,
    fun a b c => trans_of (fun a b => o a b = true), fun a b hab => ?_⟩
  rcases trichotomous_of (fun a b => o a b = true) a b with h1 | h1 | h1
  · exact Or.inl h1
  · exact absurd h1 hab
  · exact Or.inr h1

open Classical in
lemma rk_facts (o : Z → Z → Bool)
    (h94 : ∃ A B : Z → ℝ,
      (∀ x, Tendsto (fun n : ℕ =>
        (((Finset.range n).filter (fun i => precRel o (en i) x)).card : ℝ) / n)
        atTop (𝓝 (A x))) ∧
      (∀ x, Tendsto (fun n : ℕ =>
        (((Finset.range n).filter (fun i => simRel o (en i) x)).card : ℝ) / n)
        atTop (𝓝 (B x))) ∧
      ∀ x y : Z, (A x + B x / 2 = A y + B y / 2 ↔ simRel o x y) ∧
        (A x + B x / 2 < A y + B y / 2 ↔ precRel o x y)) :
    ∀ x y : Z, (rk o x = rk o y ↔ simRel o x y) ∧ (rk o x < rk o y ↔ precRel o x y) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := h94
  have hr : ∀ x, rk o x = A x + B x / 2 := fun x => (rk_of_tendsto (tendsto_avg (hA x) (hB x))).1
  intro x y
  rw [hr x, hr y]; exact hAB x y

end PhyloCSP.T95Aux

open PhyloCSP PhyloCSP.T95Aux MeasureTheory Filter Topology

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lt : Ω → Z → Z → Bool) (hmeas : Measurable lt)
    (horder : ∀ ω, IsStrictTotalOrder Z (fun a b => lt ω a b = true))
    (hinv : ∀ g ∈ AutF, P.map (fun ω a b => lt ω (g a) (g b)) = P.map lt) :
    ∃ (lam : (Z → Z → Bool) → Measure ℝ) (r : (Z → Z → Bool) → Z → ℝ)
      (ord : (Z → Z → Bool) → ℝ → Z → Z → Bool),
      Measurable lam ∧ Measurable r ∧ Measurable ord ∧
      (∀ o, IsProbabilityMeasure (lam o) ∧ lam o (Set.Icc 0 1) = 1) ∧
      (∀ o x, r o x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ (n : ℕ) (x : Fin n ↪ Z) (A : Fin n → Set ℝ), (∀ i, MeasurableSet (A i)) →
        ∀ B : Set (Measure ℝ), MeasurableSet B →
          P {ω | lam (lt ω) ∈ B ∧ ∀ i, r (lt ω) (x i) ∈ A i} =
            ∫⁻ ω in {ω | lam (lt ω) ∈ B}, ∏ i, lam (lt ω) (A i) ∂P) ∧
      (∀ᵐ ω ∂P, ∀ x y : Z, x ≠ y →
        (r (lt ω) x < r (lt ω) y ∨
          ∃ t : ℝ, lam (lt ω) {t} ≠ 0 ∧ r (lt ω) x = t ∧ r (lt ω) y = t ∧
            ord (lt ω) t x y = true) →
        lt ω x y = true) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ, lam (lt ω) {t} ≠ 0 →
        IsStrictTotalOrder Z (fun a b => ord (lt ω) t a b = true) ∧
          IsConvexOrder fraisseRel (fun a b => ord (lt ω) t a b = true)) ∧
      (∀ g ∈ AutF, ∀ᵐ ω ∂P,
        lam (fun a b => lt ω (g a) (g b)) = lam (lt ω) ∧
          (∀ x : Z, r (fun a b => lt ω (g a) (g b)) x = r (lt ω) (g x)) ∧
          ∀ t : ℝ, lam (lt ω) {t} ≠ 0 → ∀ a b : Z,
            ord (fun a b => lt ω (g a) (g b)) t a b = ord (lt ω) t (g a) (g b)) := by

  have hmg : ∀ g : Equiv.Perm Z, Measurable (fun ω a b => lt ω (g a) (g b)) := fun g =>
    measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => (meas_coord (g a) (g b)).comp hmeas
  have hX : ∀ x, Measurable (fun ω => rk (lt ω) x) := fun x => (meas_rk x).comp hmeas
  -- rank equivariance
  have S5 : ∀ g ∈ AutF, ∀ᵐ ω ∂P, ∀ x, rk (fun a b => lt ω (g a) (g b)) x = rk (lt ω) (g x) := by
    intro g hg
    filter_upwards [lemma_9_4 P lt hmeas horder hinv en,
      lemma_9_4 P lt hmeas horder hinv (en.trans g),
      rank_enum_invariant P lt hmeas horder hinv en (en.trans g)] with ω h1 h2 h3 x
    obtain ⟨A, B, hA, hB, -⟩ := h1
    obtain ⟨A', B', hA', hB', -⟩ := h2
    have t1 := tendsto_avg (hA (g x)) (hB (g x))
    have t2 := tendsto_avg (hA' (g x)) (hB' (g x))
    have hc := h3 (g x) _ _ t1 t2
    unfold rk
    have : (fun n => avg en (fun a b => lt ω (g a) (g b)) x n) =
        fun n => avg (en.trans g) (lt ω) (g x) n := funext (avg_comp hg (lt ω) x)
    rw [this, t2.limsup_eq, t1.limsup_eq, hc]
  -- invariance of the rank family, exchangeability
  have hinvR : ∀ g ∈ AutF, P.map (fun ω x => rk (lt ω) (g x)) = P.map (fun ω x => rk (lt ω) x) := by
    intro g hg
    calc P.map (fun ω x => rk (lt ω) (g x))
        = P.map (fun ω x => rk (fun a b => lt ω (g a) (g b)) x) :=
          Measure.map_congr ((S5 g hg).mono fun ω h => funext fun x => (h x).symm)
      _ = (P.map (fun ω a b => lt ω (g a) (g b))).map (fun o x => rk o x) :=
          (Measure.map_map meas_rk' (hmg g)).symm
      _ = (P.map lt).map (fun o x => rk o x) := by rw [hinv g hg]
      _ = P.map (fun ω x => rk (lt ω) x) := Measure.map_map meas_rk' hmeas
  have hexch := corollary_8_2 P (fun x ω => rk (lt ω) x) hX hinvR
  have hs0 : Measurable (fun ω x => rk (lt ω) x) := measurable_pi_lambda _ hX
  have hcontr : ∀ (n : ℕ) (k : Fin n → ℕ), StrictMono k →
      P.map (fun ω (i : Fin n) => rk (lt ω) (en (k i))) =
        P.map (fun ω (i : Fin n) => rk (lt ω) (en i)) := by
    intro n k hk
    obtain ⟨σ, hσ, hfin⟩ := exists_fin_perm (fun i : Fin n => en i) (fun i => en (k i))
      (fun i j h => Fin.ext (en.injective h)) (fun i j h => hk.injective (en.injective h))
    have hσ' : ∀ i : Fin n, σ (en i) = en (k i) := fun i => hσ i
    have hproj : Measurable (fun (h : Z → ℝ) (i : Fin n) => h (en i)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    have hs : Measurable (fun ω x => rk (lt ω) (σ x)) := measurable_pi_lambda _ fun x => hX (σ x)
    calc P.map (fun ω (i : Fin n) => rk (lt ω) (en (k i)))
        = (P.map (fun ω x => rk (lt ω) (σ x))).map (fun (h : Z → ℝ) (i : Fin n) => h (en i)) := by
          rw [Measure.map_map hproj hs]
          congr 1; funext ω; funext i
          simp only [Function.comp_apply, hσ']
      _ = (P.map (fun ω x => rk (lt ω) x)).map (fun (h : Z → ℝ) (i : Fin n) => h (en i)) := by
          rw [hexch σ hfin]
      _ = P.map (fun ω (i : Fin n) => rk (lt ω) (en i)) := by
          rw [Measure.map_map hproj hs0]; rfl
  obtain ⟨Λ, hΛm, hΛp, hΛinv, hΛj⟩ :=
    deFinetti_contractable P (fun i ω => rk (lt ω) (en i)) (fun i => hX (en i)) hcontr
  have hseq : Measurable (fun o : Z → Z → Bool => fun i : ℕ => rk o (en i)) :=
    measurable_pi_lambda _ fun i => meas_rk (en i)
  set lam : (Z → Z → Bool) → Measure ℝ := fun o =>
    if Λ (fun i => rk o (en i)) (Set.Icc 0 1) = 1 then Λ (fun i => rk o (en i))
    else Measure.dirac 0 with hlam
  have hlam_meas : Measurable lam := by
    refine Measurable.ite ?_ (hΛm.comp hseq) measurable_const
    exact ((Measure.measurable_coe measurableSet_Icc).comp (hΛm.comp hseq))
      (measurableSet_singleton 1)
  have hlamprob : ∀ o, IsProbabilityMeasure (lam o) ∧ lam o (Set.Icc 0 1) = 1 := by
    intro o
    simp only [hlam]
    split_ifs with h
    · exact ⟨hΛp _, h⟩
    · exact ⟨inferInstance, Measure.dirac_apply_of_mem ⟨le_rfl, zero_le_one⟩⟩
  have hlamae : ∀ᵐ ω ∂P, lam (lt ω) = Λ (fun i => rk (lt ω) (en i)) := by
    have hj := hΛj 1 (fun _ => 0) (fun a b _ => Subsingleton.elim a b) (fun _ => Set.Icc 0 1)
      (fun _ => measurableSet_Icc) Set.univ MeasurableSet.univ
    have hL : {ω | Λ (fun i => rk (lt ω) (en i)) ∈ Set.univ ∧
        ∀ i : Fin 1, rk (lt ω) (en ((fun _ => 0) i)) ∈ Set.Icc (0 : ℝ) 1} = Set.univ := by
      ext ω; simp only [Set.mem_univ, true_and, Set.mem_setOf_eq, iff_true]
      intro i; exact clip_mem _
    rw [hL, measure_univ] at hj
    simp only [Set.mem_univ, Set.setOf_true, Measure.restrict_univ, Finset.univ_unique,
      Finset.prod_singleton] at hj
    have hae := ae_eq_of_ae_le_of_lintegral_le
      (f := fun ω => Λ (fun i => rk (lt ω) (en i)) (Set.Icc 0 1)) (g := fun _ => 1)
      (ae_of_all _ fun ω => by have := hΛp (fun i => rk (lt ω) (en i)); exact prob_le_one)
      (by rw [← hj]; exact ENNReal.one_ne_top) aemeasurable_const
      (by rw [lintegral_const, measure_univ, mul_one, ← hj])
    filter_upwards [hae] with ω hω
    simp only [hlam]; rw [if_pos hω]
  -- bullet 1
  have hjoint : ∀ (n : ℕ) (x : Fin n ↪ Z) (A : Fin n → Set ℝ), (∀ i, MeasurableSet (A i)) →
      ∀ B : Set (Measure ℝ), MeasurableSet B →
        P {ω | lam (lt ω) ∈ B ∧ ∀ i, rk (lt ω) (x i) ∈ A i} =
          ∫⁻ ω in {ω | lam (lt ω) ∈ B}, ∏ i, lam (lt ω) (A i) ∂P := by
    intro n x A hA B hB
    have hj := hΛj n (fun i => en.symm (x i)) (fun i j h => x.injective (en.symm.injective h))
      A hA B hB
    simp only [Equiv.apply_symm_apply] at hj
    have hS : {ω | lam (lt ω) ∈ B ∧ ∀ i, rk (lt ω) (x i) ∈ A i} =ᵐ[P]
        {ω | Λ (fun i => rk (lt ω) (en i)) ∈ B ∧ ∀ i, rk (lt ω) (x i) ∈ A i} := by
      filter_upwards [hlamae] with ω hω
      show (lam (lt ω) ∈ B ∧ _) = (Λ (fun i => rk (lt ω) (en i)) ∈ B ∧ _)
      rw [hω]
    have hS' : {ω | lam (lt ω) ∈ B} =ᵐ[P] {ω | Λ (fun i => rk (lt ω) (en i)) ∈ B} := by
      filter_upwards [hlamae] with ω hω
      show (lam (lt ω) ∈ B) = (Λ (fun i => rk (lt ω) (en i)) ∈ B)
      rw [hω]
    rw [measure_congr hS, hj, setLIntegral_congr hS']
    refine lintegral_congr_ae (ae_restrict_of_ae (hlamae.mono fun ω h => ?_))
    simp only [h]
  -- covering of cones
  have hcov : ∀ᵐ ω ∂P, ∀ a b : Z, a ≠ b → ∀ t : ℝ, lam (lt ω) {t} ≠ 0 →
      ∃ m, rk (lt ω) (cseq a b m) = t := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    have hc := cover P (fun ω => lam (lt ω)) (hlam_meas.comp hmeas) (fun ω => (hlamprob _).1)
      (fun m ω => rk (lt ω) (cseq a b m)) (fun m => hX _)
      (fun n A hA B hB => hjoint n ⟨fun i => cseq a b i, fun i j h => Fin.ext (cseq_inj a b h)⟩
        A hA B hB)
    exact hc.mono fun ω h _ t ht => h t ht
  -- the good event
  have hgood : ∀ᵐ ω ∂P, (∀ x y : Z, x ≠ y →
        (rk (lt ω) x < rk (lt ω) y ∨
          ∃ t : ℝ, lam (lt ω) {t} ≠ 0 ∧ rk (lt ω) x = t ∧ rk (lt ω) y = t ∧
            ordT (lt ω) t x y = true) →
        lt ω x y = true) ∧
      (∀ t : ℝ, lam (lt ω) {t} ≠ 0 →
        IsStrictTotalOrder Z (fun a b => ordT (lt ω) t a b = true) ∧
          IsConvexOrder fraisseRel (fun a b => ordT (lt ω) t a b = true)) := by
    filter_upwards [lemma_9_2 P lt hmeas horder hinv, lemma_9_4 P lt hmeas horder hinv en, hcov]
      with ω h92 h94 hc
    have H := rk_facts (lt ω) h94
    obtain ⟨hirr, htr, htri⟩ := ord_facts (lt ω) (horder ω)
    have hNB : ∀ t : ℝ, ∀ a ∈ Kt (lt ω) t, ∀ b ∈ Kt (lt ω) t, ∀ c ∈ Kt (lt ω) t,
        a ≠ b → a ≠ c → b ≠ c → fraisseRel a b c = true →
        ¬ Between (fun u v => lt ω u v = true) a b c := by
      intro t a ha b hb c hcK hab hac hbc hf
      exact h92.2.2 a b c hab hac hbc ((H a b).1.1 (ha.trans hb.symm))
        ((H a c).1.1 (ha.trans hcK.symm)) hf
    have hcone : ∀ t : ℝ, lam (lt ω) {t} ≠ 0 → ∀ a b : Z, a ≠ b →
        ∃ x ∈ Kt (lt ω) t, side a b x := by
      intro t ht a b hab
      obtain ⟨m, hm⟩ := hc a b hab t ht
      exact ⟨cseq a b m, hm, side_cseq hab m⟩
    have hordT : ∀ t, (fun a b => ordT (lt ω) t a b = true) = ordP (Kt (lt ω) t) (lt ω) := by
      intro t; funext a b; simp [ordT]
    refine ⟨?_, ?_⟩
    · intro x y hxy h
      rcases h with h | ⟨t, ht, hx, hy, ho⟩
      · exact ((H x y).2.1 h).1
      · have ho' : ordP (Kt (lt ω) t) (lt ω) x y := by
          have := congrFun (congrFun (hordT t) x) y
          rw [← this]; exact ho
        exact ordP_imp (Kt (lt ω) t) (lt ω) hirr htr htri (hNB t) hx hy ho'
    · intro t ht
      rw [hordT t]
      refine ⟨{ trichotomous := ?_, irrefl := ?_, trans := ?_ },
        ordP_convex (Kt (lt ω) t) (lt ω) hirr htr htri (hNB t) (hcone t ht)⟩
      · intro a b h1 h2
        by_contra hab
        rcases ordP_total (Kt (lt ω) t) (lt ω) hirr htr htri (hNB t) (hcone t ht) hab with h | h
        · exact h1 h
        · exact h2 h
      · intro a h; exact h.1 rfl
      · intro a b c h1 h2
        exact ordP_trans (Kt (lt ω) t) (lt ω) hirr htr htri (hNB t) (hcone t ht) h1 h2
  refine ⟨lam, rk, ordT, hlam_meas, meas_rk', meas_ordT, hlamprob, fun o x => clip_mem _, hjoint,
    hgood.mono fun ω h => h.1, hgood.mono fun ω h => h.2, ?_⟩
  intro g hg
  have hk : Function.Injective (fun i => en.symm (g (en i))) :=
    fun i j h => en.injective (g.injective (en.symm.injective h))
  filter_upwards [S5 g hg, hΛinv _ hk] with ω h5 hinvΛ
  simp only [Equiv.apply_symm_apply] at hinvΛ
  refine ⟨?_, h5, ?_⟩
  · have e : (fun i => rk (fun a b => lt ω (g a) (g b)) (en i)) = fun i => rk (lt ω) (g (en i)) :=
      funext fun i => h5 (en i)
    simp only [hlam]; rw [e, hinvΛ]
  · intro t _ a b
    have hiff : ordP (Kt (fun a b => lt ω (g a) (g b)) t) (fun a b => lt ω (g a) (g b)) a b ↔
        ordP (Kt (lt ω) t) (lt ω) (g a) (g b) :=
      ordP_comp hg (lt ω) _ _ (fun x => by simp only [Kt, Set.mem_setOf_eq, h5 x]) a b
    unfold ordT
    by_cases hcase : ordP (Kt (lt ω) t) (lt ω) (g a) (g b)
    · rw [if_pos hcase, if_pos (hiff.2 hcase)]
    · rw [if_neg hcase, if_neg (fun h => hcase (hiff.1 h))]
