-- Prove2me | solution 1 for AHU.Sorting.theorem_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T15:39:41.969559+00:00
-- url     : https://prove2.me/submissions/0f432c1e-d6e3-4f29-833b-f167aecc4660

import Mathlib
import Definitions.hex_db.hex_81.Def_AHU_Sorting_DecisionTree
import Definitions.hex_1f.hex_7a.Def_AHU_Sorting_Selects
import Definitions.hex_e1.hex_71.Def_AHU_Sorting_Rp

namespace AHU.Sorting

variable {n : ℕ} {p : List (Comparison n)}

/-- An input following `p` is strictly increasing along every `Rp` edge. -/
theorem respect_inj {α : Type} [LinearOrder α] (a : Fin n → α) (hinj : Function.Injective a)
    (hfol : Follows a p) {i j : Fin n} (h : Rp p i j) : a i < a j := by
  obtain ⟨hne, hmem⟩ := h
  rcases hmem with h1 | h2
  · have hh := hfol ⟨i, j, true⟩ h1
    exact hh.mpr rfl
  · have hh := hfol ⟨j, i, false⟩ h2
    have hni : ¬ (a j < a i) := fun hlt => by
      have h2 := hh.mp hlt
      simp at h2
    rcases lt_trichotomy (a i) (a j) with hlt | heq | hgt
    · exact hlt
    · exfalso; exact hne (hinj heq)
    · exact absurd hgt hni

theorem respectU_inj {α : Type} [LinearOrder α] (a : Fin n → α) (hinj : Function.Injective a)
    (hfol : Follows a p) {i j : Fin n} (h : Relation.TransGen (Rp p) i j) : a i < a j := by
  induction h with
  | single h => exact respect_inj a hinj hfol h
  | tail _ h ih => exact lt_trans ih (respect_inj a hinj hfol h)

variable {m : Fin n} {k : ℕ}
/-- `RpPlus` is acyclic and antisymmetric given `PathDetermines`. -/
theorem acyclic (hdet : PathDetermines p m k) : ∀ {i j : Fin n}, RpPlus p i j → ¬ RpPlus p j i := by
  intro i j hij hji
  obtain ⟨⟨α, inst, a, hinj, hfol⟩, -⟩ := hdet
  letI := inst
  have h1 : a i < a j := respectU_inj a hinj hfol hij
  have h2 : a j < a i := respectU_inj a hinj hfol hji
  exact (lt_asymm h1 h2).elim

/-- The reflexive-transitive closure `r` of `RpPlus`, as a partial order. -/
def rOf (hdet : PathDetermines p m k) (x y : Fin n) : Prop :=
  x = y ∨ RpPlus p x y

instance instR (hdet : PathDetermines p m k) : IsPartialOrder (Fin n) (rOf hdet) where
  refl := fun x => Or.inl rfl
  trans := by
    intro a b c hab hbc
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (Relation.TransGen.trans hab hbc)
  antisymm := by
    intro a b hab hba
    rcases hab with rfl | hab
    · rfl
    rcases hba with rfl | hba
    · rfl
    · exfalso; exact acyclic hdet hab hba

def rExtAllBelow (hdet : PathDetermines p m k) (a b : Fin n) : Prop :=
  rOf hdet a b ∨ ((∃ i, ¬ rOf hdet i m ∧ ¬ rOf hdet m i ∧ rOf hdet a i) ∧ rOf hdet m b)

theorem instRExtAllBelow (hdet : PathDetermines p m k) :
    IsPartialOrder (Fin n) (rExtAllBelow hdet) := by
  haveI := instR hdet
  refine { refl := ?_, trans := ?_, antisymm := ?_ }
  · intro z
    exact Or.inl (Std.Refl.refl z)
  · intro a b c hab hbc
    rcases hab with hab | ⟨⟨i₁, hi₁, h1⟩, hm⟩
    · rcases hbc with hbc | ⟨⟨i₂, hi₂, h2⟩, hm2⟩
      · exact Or.inl (IsTrans.trans a b c hab hbc)
      · exact Or.inr ⟨⟨i₂, hi₂, h2.1, IsTrans.trans a b i₂ hab h2.2⟩, hm2⟩
    · rcases hbc with hbc | ⟨⟨i₂, hi₂, h2⟩, hm2⟩
      · exact Or.inr ⟨⟨i₁, hi₁, h1⟩, IsTrans.trans m b c hm hbc⟩
      · exact Or.inr ⟨⟨i₁, hi₁, h1⟩, hm2⟩
  · intro a b hab hba
    rcases hab with hab | ⟨⟨i₁, hi₁1, hi₁2, ha1⟩, ha2⟩ <;> rcases hba with hba | ⟨⟨i₂, hi₂1, hi₂2, hb1⟩, hb2⟩
    · exact Std.Antisymm.antisymm a b hab hba
    · exfalso
      exact hi₂2 (IsTrans.trans m a i₂ hb2 (IsTrans.trans a b i₂ hab hb1))
    · exfalso
      exact hi₁2 (IsTrans.trans m b i₁ ha2 (IsTrans.trans b a i₁ hba ha1))
    · exfalso
      exact hi₁2 (IsTrans.trans m a i₁ hb2 ha1)

def rExtAllAbove (hdet : PathDetermines p m k) (a b : Fin n) : Prop :=
  rOf hdet a b ∨ (rOf hdet a m ∧ ∃ i, ¬ rOf hdet i m ∧ ¬ rOf hdet m i ∧ rOf hdet i b)

theorem instRExtAllAbove (hdet : PathDetermines p m k) :
    IsPartialOrder (Fin n) (rExtAllAbove hdet) := by
  haveI := instR hdet
  refine { refl := ?_, trans := ?_, antisymm := ?_ }
  · intro z
    exact Or.inl (Std.Refl.refl z)
  · intro a b c hab hbc
    rcases hab with hab | ⟨ha1, i₁, hi₁1, hi₁2, ha2⟩
    · rcases hbc with hbc | ⟨hb1, i₂, hi₂, hb2⟩
      · exact Or.inl (IsTrans.trans a b c hab hbc)
      · exact Or.inr ⟨IsTrans.trans a b m hab hb1, i₂, hi₂, hb2.1, hb2.2⟩
    · rcases hbc with hbc | ⟨hb1, i₂, hi₂, hb2⟩
      · exact Or.inr ⟨ha1, i₁, hi₁1, hi₁2, IsTrans.trans i₁ b c ha2 hbc⟩
      · exact Or.inr ⟨ha1, i₂, hi₂, hb2.1, hb2.2⟩
  · intro a b hab hba
    rcases hab with hab | ⟨ha1, i₁, hi₁1, hi₁2, ha2⟩ <;> rcases hba with hba | ⟨hb1, i₂, hi₂1, hi₂2, hb2⟩
    · exact Std.Antisymm.antisymm a b hab hba
    · exfalso
      exact hi₂1 (IsTrans.trans i₂ b m (IsTrans.trans i₂ a b hb2 hab) hb1)
    · exfalso
      exact hi₁1 (IsTrans.trans i₁ a m (IsTrans.trans i₁ b a ha2 hba) ha1)
    · exfalso
      exact hi₁1 (IsTrans.trans i₁ b m ha2 hb1)

/-- Rank in a linear order `s`: `#{j | s j i}`. -/
noncomputable def rankOf {s : Fin n → Fin n → Prop} (i : Fin n) : ℕ :=
  @Finset.card _ (@Finset.filter _ (fun j => s j i) (fun j => Classical.propDecidable _) Finset.univ)

theorem rank_lt {s : Fin n → Fin n → Prop} [IsLinearOrder (Fin n) s]
    {x y : Fin n} (hxy : s x y) (hne : x ≠ y) : rankOf (s := s) x < rankOf (s := s) y := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro z hz
    simp only [rankOf, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact IsTrans.trans z x y hz hxy
  · intro heq
    have hy : y ∈ Finset.univ.filter (fun j => s j y) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Std.Refl.refl y
    rw [← heq] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hne (Std.Antisymm.antisymm x y hxy hy)

theorem rank_inj {s : Fin n → Fin n → Prop} [IsLinearOrder (Fin n) s] :
    Function.Injective (rankOf (s := s)) := by
  intro x y hxy
  by_contra hne
  rcases Std.Total.total (r := s) x y with h | h
  · have := rank_lt h hne
    omega
  · have := rank_lt h (Ne.symm hne)
    omega

theorem rank_reflect {s : Fin n → Fin n → Prop} [IsLinearOrder (Fin n) s]
    {x y : Fin n} (h : rankOf (s := s) x < rankOf (s := s) y) : s x y ∧ x ≠ y := by
  constructor
  · rcases Std.Total.total (r := s) x y with hh | hh
    · exact hh
    · by_cases hxy : x = y
      · subst hxy; omega
      · have hlt := rank_lt hh (Ne.symm hxy)
        omega
  · intro he
    subst he; omega

/-- The rank input into `ℕ` (with its linear order) follows `p`, is injective,
and its `i`-th rank is `rankOf i + 1`. -/
theorem rankInput {s : Fin n → Fin n → Prop} [IsLinearOrder (Fin n) s] (hdet : PathDetermines p m k)
    (hm : ∀ x y, rOf hdet x y → s x y) :
    ∃ (a : Fin n → ℕ), Function.Injective a ∧ Follows a p ∧
      ∀ i, IsKthSmallest a i (rankOf (s := s) i) := by
  classical
  refine ⟨rankOf (s := s), rank_inj, ?_, ?_⟩
  · intro c hc
    constructor
    · intro hlt
      -- hlt : rank c.i < rank c.j. Show c.less = true.
      by_contra hless
      have hfl : c.less = false := by
        cases hl : c.less with
        | false => rfl
        | true => exact absurd hl hless
      -- ⟨c.j, c.i, false⟩ ∈ p, and it gives Rp p c.j c.i? No:
      -- Rp p x y holds via ⟨y,x,false⟩∈p. With x=c.i, y=c.j: ⟨c.j,c.i,false⟩∈p gives Rp p c.i c.j.
      -- That yields rank c.i < rank c.j — consistent, not contradictory.
      -- Wait. Follows for c=⟨j,i,false⟩: (a j < a i ↔ false=true) i.e. ¬ a j < a i.
      -- Here general c with less=false: need ¬(a c.i < a c.j). hlt says a c.i < a c.j. Contradiction needs:
      -- from hc (c∈p, less=false) get Rp p c.j c.i, i.e. rank c.j < rank c.i, contradicting hlt.
      -- Rp p c.j c.i via ⟨c.i, c.j, true⟩? No. Via first disjunct ⟨c.j,c.i,true⟩? No (less=false).
      -- Rp p x y via second disjunct ⟨y,x,false⟩: x=c.j, y=c.i gives ⟨c.i,c.j,false⟩=c. Yes!
      have hrp : Rp p c.j c.i := by
        refine ⟨?_, Or.inr ?_⟩
        · intro he
          rw [he] at hlt
          exact absurd hlt (lt_irrefl _)
        · rw [← hfl]
          exact hc
      have hle : s c.j c.i := hm c.j c.i (Or.inr (Relation.TransGen.single hrp))
      have hne : c.j ≠ c.i := by
        intro he; rw [he] at hlt; exact absurd hlt (lt_irrefl _)
      have hlt2 := rank_lt hle hne
      omega
    · intro hl
      -- hl : c.less = true, ⟨c.i,c.j,true⟩ ∈ p gives Rp p c.i c.j, hence rank c.i < rank c.j.
      have hrp : Rp p c.i c.j := by
        refine ⟨?_, Or.inl ?_⟩
        · intro he
          obtain ⟨⟨α, inst, a₀, hinj, hfol⟩, -⟩ := hdet
          letI := inst
          have hc2 : (⟨c.j, c.j, true⟩ : Comparison n) ∈ p := by
            have hceq : (⟨c.j, c.j, true⟩ : Comparison n) = c := by
              cases c with
              | mk ci cj cl => simp at he hl ⊢; exact ⟨he.symm, hl⟩
            rw [hceq]; exact hc
          have hh := hfol ⟨c.j, c.j, true⟩ hc2
          have h2 := hh.mpr rfl
          exact (lt_asymm h2 h2).elim
        · rw [← hl]
          exact hc
      have hle : s c.i c.j := hm c.i c.j (Or.inr (Relation.TransGen.single hrp))
      have hne : c.i ≠ c.j := by
        intro he
        obtain ⟨⟨α, inst, a₀, hinj, hfol⟩, -⟩ := hdet
        letI := inst
        have hc2 : (⟨c.j, c.j, true⟩ : Comparison n) ∈ p := by
          have hceq : (⟨c.j, c.j, true⟩ : Comparison n) = c := by
            cases c with
            | mk ci cj cl => simp at he hl ⊢; exact ⟨he.symm, hl⟩
          rw [hceq]; exact hc
        have hh := hfol ⟨c.j, c.j, true⟩ hc2
        have h2 := hh.mpr rfl
        exact (lt_asymm h2 h2).elim
      exact rank_lt hle hne
  · intro i
    -- filter (rank · < rank i) = filter (s · i) minus {i} (which is not < itself)
    have hset : Finset.univ.filter (fun j => rankOf (s := s) j < rankOf (s := s) i) =
        Finset.univ.filter (fun j => s j i ∧ j ≠ i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hlt
        obtain ⟨hs, hne⟩ := rank_reflect hlt
        exact ⟨hs, hne⟩
      · rintro ⟨hs, hne⟩
        exact rank_lt hs hne
    have hcard : (Finset.univ.filter (fun j => s j i)).card =
        (Finset.univ.filter (fun j => s j i ∧ j ≠ i)).card + 1 := by
      have hmem : i ∈ Finset.univ.filter (fun j => s j i) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Std.Refl.refl i
      have hdisj : Finset.univ.filter (fun j => s j i ∧ j ≠ i) ⊆
          Finset.univ.filter (fun j => s j i) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact hz.1
      have hunion : Finset.univ.filter (fun j => s j i) =
          insert i (Finset.univ.filter (fun j => s j i ∧ j ≠ i)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hz
          by_cases hzi : z = i
          · exact Or.inl hzi
          · exact Or.inr ⟨hz, hzi⟩
        · rintro (hzi | ⟨hz, -⟩)
          · rw [hzi]
            exact Std.Refl.refl i
          · exact hz
      rw [hunion, Finset.card_insert_of_notMem (by simp)]
    unfold IsKthSmallest
    rw [hset]
    have hrank : rankOf (s := s) i = (Finset.univ.filter (fun j => s j i)).card := rfl
    -- goal: filter≠.card + 1 = rankOf i + 1;  hcard: filter.card = filter≠.card + 1;  hrank: rankOf i = filter.card
    rw [hrank]
    exact hcard.symm

attribute [local instance] Classical.propDecidable

theorem notRpPlus_self (hdet : PathDetermines p m k) : ¬ RpPlus p m m :=
  fun h => acyclic hdet h h

/-- A linear extension `s` of `rExtAllBelow` puts exactly the `¬RpPlus m ·` elements below `m`. -/
theorem filter_below {s : Fin n → Fin n → Prop} [IsLinearOrder (Fin n) s]
    (hdet : PathDetermines p m k)
    (hm : ∀ x y, rExtAllBelow hdet x y → s x y) :
    Finset.univ.filter (fun j => s j m) = Finset.univ.filter (fun j => ¬ RpPlus p m j) := by
  classical
  haveI := instR hdet
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hsjm hrpmj
    have hsmj : s m j := hm m j (Or.inl (Or.inr hrpmj))
    have hmj : m = j := Std.Antisymm.antisymm m j hsmj hsjm
    subst hmj
    exact notRpPlus_self hdet hrpmj
  · intro hnrp
    by_cases hjm : j = m
    · subst hjm; exact Std.Refl.refl j
    by_cases hrpjm : RpPlus p j m
    · exact hm j m (Or.inl (Or.inr hrpjm))
    · -- incomparable: force j ≤ m via witness j
      have h1 : ¬ rOf hdet j m := by
        rintro (rfl | h); exact hjm rfl; exact hrpjm h
      have h2 : ¬ rOf hdet m j := by
        rintro (h | h)
        · exact hjm h.symm
        · exact hnrp h
      refine hm j m (Or.inr ⟨⟨j, h1, h2, Std.Refl.refl j⟩, Std.Refl.refl m⟩)

/-- A linear extension `s` of `rExtAllAbove` puts exactly `D = {j | RpPlus j m ∨ j = m}` below `m`. -/
theorem filter_above {s : Fin n → Fin n → Prop} [IsLinearOrder (Fin n) s]
    (hdet : PathDetermines p m k)
    (hm : ∀ x y, rExtAllAbove hdet x y → s x y) :
    Finset.univ.filter (fun j => s j m) =
      Finset.univ.filter (fun j => RpPlus p j m ∨ j = m) := by
  classical
  haveI := instR hdet
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hsjm
    by_contra hcon
    push_neg at hcon
    obtain ⟨hnrpjm, hjm⟩ := hcon
    by_cases hrpmj : RpPlus p m j
    · have hsmj : s m j := hm m j (Or.inl (Or.inr hrpmj))
      have hmj : m = j := Std.Antisymm.antisymm m j hsmj hsjm
      exact hjm hmj.symm
    · have h1 : ¬ rOf hdet j m := by
        rintro (rfl | h)
        · exact hjm rfl
        · exact hnrpjm h
      have h2 : ¬ rOf hdet m j := by
        rintro (h | h)
        · exact hjm h.symm
        · exact hrpmj h
      have hsmj : s m j := hm m j (Or.inr ⟨Std.Refl.refl m, j, h1, h2, Std.Refl.refl j⟩)
      have hmj : m = j := Std.Antisymm.antisymm m j hsmj hsjm
      exact hjm hmj.symm
  · rintro (hrp | rfl)
    · exact hm j m (Or.inl (Or.inr hrp))
    · exact Std.Refl.refl j

theorem lemma_3_3_aux {n : ℕ} {β : Type} (T : DecisionTree n β) (p : List (Comparison n))
    (hp : ∃ (q : List (Comparison n)) (out : β), T.IsLeafPath (p ++ q) out)
    (m : Fin n) (k : ℕ) (hdet : PathDetermines p m k) :
    ∀ i : Fin n, i ≠ m → RpPlus p i m ∨ RpPlus p m i := by
  intro i him
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  haveI := instR hdet
  -- Extension 1: all incomparables below m.
  haveI hPO1 : IsPartialOrder (Fin n) (rExtAllBelow hdet) := instRExtAllBelow hdet
  obtain ⟨s1, hs1lin, hs1ext⟩ := extend_partialOrder (rExtAllBelow hdet)
  haveI := hs1lin
  have hm1 : ∀ x y, rOf hdet x y → s1 x y :=
    fun x y hxy => hs1ext x y (Or.inl hxy)
  obtain ⟨a1, hinj1, hfol1, hk1⟩ := rankInput hdet hm1
  have hk1m : IsKthSmallest a1 m (rankOf (s := s1) m) := hk1 m
  have hdet2 := hdet.2 (α := ℕ) a1 hinj1 hfol1
  have hkeq1 : rankOf (s := s1) m = k := by
    unfold IsKthSmallest at hk1m hdet2
    omega
  -- Extension 2: all incomparables above m.
  haveI hPO2 : IsPartialOrder (Fin n) (rExtAllAbove hdet) := instRExtAllAbove hdet
  obtain ⟨s2, hs2lin, hs2ext⟩ := extend_partialOrder (rExtAllAbove hdet)
  haveI := hs2lin
  have hm2 : ∀ x y, rOf hdet x y → s2 x y :=
    fun x y hxy => hs2ext x y (Or.inl hxy)
  obtain ⟨a2, hinj2, hfol2, hk2⟩ := rankInput hdet hm2
  have hk2m : IsKthSmallest a2 m (rankOf (s := s2) m) := hk2 m
  have hdet3 := hdet.2 (α := ℕ) a2 hinj2 hfol2
  have hkeq2 : rankOf (s := s2) m = k := by
    unfold IsKthSmallest at hk2m hdet3
    omega
  -- Counts: rank s1 m = |B|, rank s2 m = |D|, D ⊊ B since i ∈ B \ D.
  have hB : rankOf (s := s1) m =
      (Finset.univ.filter (fun j => ¬ RpPlus p m j)).card := by
    unfold rankOf
    rw [filter_below hdet (fun x y hxy => hs1ext x y hxy)]
  have hD : rankOf (s := s2) m =
      (Finset.univ.filter (fun j => RpPlus p j m ∨ j = m)).card := by
    unfold rankOf
    rw [filter_above hdet (fun x y hxy => hs2ext x y hxy)]
  have hsub : Finset.univ.filter (fun j => RpPlus p j m ∨ j = m) ⊆
      Finset.univ.filter (fun j => ¬ RpPlus p m j) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rcases hz with hz | rfl
    · exact fun hzm => acyclic hdet hzm hz
    · exact notRpPlus_self hdet
  have hssub : Finset.univ.filter (fun j => RpPlus p j m ∨ j = m) ⊂
      Finset.univ.filter (fun j => ¬ RpPlus p m j) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    have hiB : i ∈ Finset.univ.filter (fun j => ¬ RpPlus p m j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h2
    rw [← heq] at hiB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiB
    rcases hiB with hiB | hiB
    · exact h1 hiB
    · exact him hiB
  have hcardlt := Finset.card_lt_card hssub
  omega


theorem follows_pathOn {n : ℕ} {β : Type} {α : Type} [LinearOrder α] (a : Fin n → α) :
    ∀ (T : DecisionTree n β), Follows a (T.pathOn a)
  | .leaf _ => by intro c hc; simp [DecisionTree.pathOn] at hc
  | .node i j l r => by
      intro c hc
      simp only [DecisionTree.pathOn] at hc
      by_cases h : a i < a j
      · rw [if_pos h] at hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp [Follows, h]
        · exact follows_pathOn a l c hc
      · rw [if_neg h] at hc
        rcases List.mem_cons.mp hc with rfl | hc
        · show (a i < a j ↔ (false : Bool) = true)
          simp [h]
        · exact follows_pathOn a r c hc

theorem eval_eq_of_follows {n : ℕ} {β : Type} {α : Type} [LinearOrder α] (a : Fin n → α) :
    ∀ (T : DecisionTree n β) (p : List (Comparison n)) (out : β),
      T.IsLeafPath p out → Follows a p → T.eval a = out
  | .leaf _, _, _, .leaf _, _ => rfl
  | .node i j l r, _, _, .left _ _ _ _ _ _ hp, hf => by
      have hlt : a i < a j := by
        have h1 := hf ⟨i, j, true⟩ (List.mem_cons_self)
        simpa using h1
      simp only [DecisionTree.eval, if_pos hlt]
      exact eval_eq_of_follows a l _ _ hp (fun c hc => hf c (List.mem_cons_of_mem _ hc))
  | .node i j l r, _, _, .right _ _ _ _ _ _ hp, hf => by
      have hlt : ¬ a i < a j := by
        have h1 := hf ⟨i, j, false⟩ (List.mem_cons_self)
        simpa using h1
      simp only [DecisionTree.eval, if_neg hlt]
      exact eval_eq_of_follows a r _ _ hp (fun c hc => hf c (List.mem_cons_of_mem _ hc))

theorem rp_comp_mem {n : ℕ} {p : List (Comparison n)} {i j : Fin n} (h : Rp p i j) :
    ∃ c ∈ p, (c.i = i ∧ c.j = j) ∨ (c.i = j ∧ c.j = i) := by
  rcases h.2 with h1 | h1
  · exact ⟨⟨i, j, true⟩, h1, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨j, i, false⟩, h1, Or.inr ⟨rfl, rfl⟩⟩

/-- First step of a TransGen chain incident to the start vertex. -/
theorem transGen_first {α : Type} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    ∃ x, r a x ∧ (x = b ∨ Relation.TransGen r x b) := by
  induction h with
  | single h => exact ⟨_, h, Or.inl rfl⟩
  | tail _ hlast ih =>
      obtain ⟨x, hx, hx2⟩ := ih
      exact ⟨x, hx, hx2.elim (fun he => Or.inr (he ▸ Relation.TransGen.single hlast)) (fun ht => Or.inr (ht.tail hlast))⟩

/-- For `i ≠ m`, there is a comparison in `p` with `i` as one endpoint and the other endpoint ≠ i
(automatically, since Rp steps have distinct endpoints one of which is i). -/
theorem exists_incident {n : ℕ} {p : List (Comparison n)} {m i : Fin n} (him : i ≠ m)
    (h : RpPlus p i m ∨ RpPlus p m i) :
    ∃ c ∈ p, c.i = i ∨ c.j = i := by
  rcases h with h | h
  · obtain ⟨x, hx, _⟩ := transGen_first h
    obtain ⟨c, hc, hinc⟩ := rp_comp_mem hx
    exact ⟨c, hc, hinc.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.2)⟩
  · -- chain m -> ... -> i : take last step into i
    induction h with
    | single hstep =>
        obtain ⟨c, hc, hinc⟩ := rp_comp_mem hstep
        refine ⟨c, hc, ?_⟩
        rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr h2
        · exact Or.inl h1
    | tail _ hlast ih =>
        obtain ⟨c, hc, hinc⟩ := rp_comp_mem hlast
        refine ⟨c, hc, ?_⟩
        rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr h2
        · exact Or.inl h1

/-- Last step of a TransGen chain. -/
theorem transGen_last {α : Type} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    ∃ y, r y b ∧ (a = y ∨ Relation.TransGen r a y) := by
  induction h with
  | single h => exact ⟨_, h, Or.inl rfl⟩
  | tail hab hlast _ => exact ⟨_, hlast, Or.inr hab⟩

/-- Directed step data for each `i ≠ m`, from Lemma 3.3 comparability. -/
theorem exists_directed_step {n : ℕ} {p : List (Comparison n)} {m : Fin n}
    (hcomp : ∀ i : Fin n, i ≠ m → RpPlus p i m ∨ RpPlus p m i)
    (i : Fin n) (him : i ≠ m) :
    ∃ (a b : Fin n) (c : Comparison n), c ∈ p ∧
      ((c = ⟨a, b, true⟩ ∨ c = ⟨b, a, false⟩) ∧
        ((a = i ∧ RpPlus p i m) ∨ (b = i ∧ (m = a ∨ RpPlus p m a)))) := by
  rcases hcomp i him with h | h
  · obtain ⟨x, hx, _⟩ := transGen_first h
    rcases hx.2 with h1 | h1
    · exact ⟨i, x, ⟨i, x, true⟩, h1, Or.inl rfl, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨i, x, ⟨x, i, false⟩, h1, Or.inr rfl, Or.inl ⟨rfl, h⟩⟩
  · obtain ⟨y, hy, hym⟩ := transGen_last h
    rcases hy.2 with h1 | h1
    · exact ⟨y, i, ⟨y, i, true⟩, h1, Or.inl rfl, Or.inr ⟨rfl, hym⟩⟩
    · exact ⟨y, i, ⟨i, y, false⟩, h1, Or.inr rfl, Or.inr ⟨rfl, hym⟩⟩

/-- Tail of the directed edge recorded by a comparison. -/
def tailOf {n : ℕ} (c : Comparison n) : Fin n := if c.less then c.i else c.j
/-- Head of the directed edge recorded by a comparison. -/
def headOf {n : ℕ} (c : Comparison n) : Fin n := if c.less then c.j else c.i

theorem tailOf_mk_true {n : ℕ} (a b : Fin n) : tailOf (⟨a, b, true⟩ : Comparison n) = a := rfl
theorem headOf_mk_true {n : ℕ} (a b : Fin n) : headOf (⟨a, b, true⟩ : Comparison n) = b := rfl
theorem tailOf_mk_false {n : ℕ} (a b : Fin n) : tailOf (⟨b, a, false⟩ : Comparison n) = a := rfl
theorem headOf_mk_false {n : ℕ} (a b : Fin n) : headOf (⟨b, a, false⟩ : Comparison n) = b := rfl

/-- **Theorem 3.10** (Aho–Hopcroft–Ullman 1974, p. 101), corrected to reachable leaves. -/
theorem theorem_3_10 {n : ℕ} (T : DecisionTree n (Fin n)) (k : ℕ) (hT : Selects T k)
    (p : List (Comparison n)) (m : Fin n) (hp : T.IsLeafPath p m) (hreach : T.Reachable p) :
    n - 1 ≤ p.length := by
  classical
  have hdet : PathDetermines p m k := by
    constructor
    · obtain ⟨α, inst, a, hinj, hpath⟩ := hreach
      refine ⟨α, inst, a, hinj, ?_⟩
      rw [← hpath]
      exact follows_pathOn a T
    · intro α _ a hinj hfoll
      have hev : T.eval a = m := eval_eq_of_follows a T p m hp hfoll
      have hsel := hT α a hinj
      rwa [hev] at hsel
  have hcomp : ∀ i : Fin n, i ≠ m → RpPlus p i m ∨ RpPlus p m i :=
    lemma_3_3_aux T p ⟨[], m, by simpa using hp⟩ m k hdet
  have hacyc : ∀ {x y : Fin n}, RpPlus p x y → ¬ RpPlus p y x := fun h => acyclic hdet h
  -- Choice on subtype {i // i ≠ m}
  have hex : ∀ i : {i : Fin n // i ≠ m},
      ∃ (a b : Fin n) (c : Comparison n), c ∈ p ∧
        ((c = ⟨a, b, true⟩ ∨ c = ⟨b, a, false⟩) ∧
          ((a = i.1 ∧ RpPlus p i.1 m) ∨ (b = i.1 ∧ (m = a ∨ RpPlus p m a)))) := by
    rintro ⟨i, him⟩
    exact exists_directed_step hcomp i him
  choose A B C hC using hex
  -- tailOf/headOf of chosen comparison
  have htail : ∀ i, tailOf (C i) = A i ∧ headOf (C i) = B i := by
    intro i
    obtain ⟨_, hform, _⟩ := hC i
    rcases hform with hform | hform <;> rw [hform]
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have hinj : Function.Injective (fun i : {i : Fin n // i ≠ m} => C i) := by
    intro i j hij
    obtain ⟨_, _, hcase_i⟩ := hC i
    obtain ⟨_, _, hcase_j⟩ := hC j
    have hij' : C i = C j := hij
    have hAi : A i = tailOf (C i) := (htail i).1.symm
    have hAj : A j = tailOf (C j) := (htail j).1.symm
    have hBi : B i = headOf (C i) := (htail i).2.symm
    have hBj : B j = headOf (C j) := (htail j).2.symm
    have hAeq : A i = A j := by rw [hAi, hAj, hij']
    have hBeq : B i = B j := by rw [hBi, hBj, hij']
    apply Subtype.ext
    rcases hcase_i with ⟨hai, hplusi⟩ | ⟨hbi, hm_i⟩ <;>
    rcases hcase_j with ⟨haj, hplusj⟩ | ⟨hbj, hm_j⟩
    · rw [← hai, ← haj, hAeq]
    · -- i tail, j head: A i = i.val, A j = A i, hm_j : m = A j ∨ RpPlus p m (A j)
      exfalso
      rcases hm_j with hm | hm
      · exact i.2 (hai.symm.trans (hAeq.trans hm.symm))
      · have hie : (i.1 : Fin n) = A j := hai.symm.trans hAeq
        rw [hie] at hplusi
        exact hacyc hm hplusi
    · exfalso
      rcases hm_i with hm | hm
      · exact j.2 (haj.symm.trans (hAeq.symm.trans hm.symm))
      · have hje : (j.1 : Fin n) = A i := haj.symm.trans hAeq.symm
        rw [hje] at hplusj
        exact hacyc hm hplusj
    · rw [← hbi, ← hbj, hBeq]
  -- Counting: card subtype = n-1 ≤ card p.toFinset ≤ p.length
  have hsub_card : Fintype.card {i : Fin n // i ≠ m} = n - 1 := by
    have h1 : (Finset.univ.filter (fun i : Fin n => i ≠ m)).card = n - 1 := by
      have hfe : (Finset.univ.filter (fun i : Fin n => i ≠ m)) = Finset.univ.erase m := by
        ext x
        simp [Finset.mem_erase]
      rw [hfe, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_subtype]
    exact h1
  have hle1 : Fintype.card {i : Fin n // i ≠ m} ≤ p.toFinset.card := by
    classical
    have hmaps : Set.MapsTo (fun i : {i : Fin n // i ≠ m} => C i) (↑(Finset.univ : Finset {i : Fin n // i ≠ m})) (↑p.toFinset) := by
      intro i _
      simp only [Finset.mem_coe, List.mem_toFinset]
      exact (hC i).1
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := p.toFinset)
      (fun i : {i : Fin n // i ≠ m} => C i) hmaps (hinj.injOn)
    simpa using this
  have hle2 : p.toFinset.card ≤ p.length := List.toFinset_card_le p
  omega

end AHU.Sorting

theorem solution {n : ℕ} (T : AHU.Sorting.DecisionTree n (Fin n)) (k : ℕ)
    (hT : AHU.Sorting.Selects T k) (p : List (AHU.Sorting.Comparison n)) (m : Fin n)
    (hp : T.IsLeafPath p m) (hreach : T.Reachable p) : n - 1 ≤ p.length :=
  AHU.Sorting.theorem_3_10 T k hT p m hp hreach
