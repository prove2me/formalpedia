-- Prove2me | solution 1 for AuctionMatroidInt.remark_5_12
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:03:13.341993+00:00
-- url     : https://prove2.me/submissions/d04dcc1d-7d5c-4c21-91f1-e0f3f4ce243a

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_ba.hex_dc.Def_AuctionMatroidInt_QueryTree
import Definitions.hex_38.hex_0b.Def_AuctionMatroidInt_IsMaxBase
import Definitions.hex_29.hex_a8.Def_AuctionMatroidInt_maxBaseWeight
import Definitions.hex_62.hex_98.Def_AuctionMatroidInt_roundUp
import Definitions.hex_55.hex_a7.Def_CombOpt_MatroidPolytope_weight
import Definitions.hex_ae.hex_23.Def_AuctionMatroidInt_Loopless
import Definitions.hex_6b.hex_0e.Def_AuctionMatroidInt_Alg3RoundStart
import Definitions.hex_1f.hex_6b.Def_AuctionMatroidInt_potential
import Theorems.hex_90.hex_39.Thm_AuctionMatroidInt_lemma_5_4
import Theorems.hex_57.hex_7f.Thm_AuctionMatroidInt_lemma_5_5
import Theorems.hex_cb.hex_88.Thm_AuctionMatroidInt_lemma_5_7
import Definitions.hex_c0.hex_9c.Def_AuctionMatroidInt_IsAlg3Output
import Definitions.hex_4a.hex_27.Def_CombOpt_MatroidPolytope_rank
import Definitions.hex_8a.hex_e2.Def_AuctionMatroidInt_maxCommonCard
import Definitions.hex_43.hex_7b.Def_CombOpt_MatroidPolytope_IsMaxWeightIndep

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Basic

open CombOpt.MatroidPolytope

variable {α : Type*} [DecidableEq α]

/-- Any independent subset of `A` extends to a basis of `A`. -/
lemma exists_basis_extend [Fintype α] (I : Finset α → Prop) (A J : Finset α) (hJ : I J)
    (hJA : J ⊆ A) : ∃ B, IsBasisOf I A B ∧ J ⊆ B := by
  classical
  let C : Finset (Finset α) := A.powerset.filter (fun J' => J ⊆ J' ∧ I J')
  have hne : C.Nonempty := ⟨J, by simp [C, hJA, hJ]⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image C Finset.card hne
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hB
  refine ⟨B, ⟨hB.1, hB.2.2, ?_⟩, hB.2.1⟩
  intro J' hBJ' hJ'A hJ'
  have : J' ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hJ'A, hB.2.1.trans hBJ', hJ'⟩
  have := hmax J' this
  exact (Finset.eq_of_subset_of_card_le hBJ' this).symm

end AuctionMatroidInt.Dev.Basic
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Conv

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.Conv
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L51

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma maxBaseWeight_le (I : Finset α → Prop) (hne : ∃ B, IsBasisOf I Finset.univ B) (q : α → ℝ)
    (c : ℝ) (h : ∀ B, IsBasisOf I Finset.univ B → weight q B ≤ c) : maxBaseWeight I q ≤ c := by
  unfold maxBaseWeight
  split_ifs with hn
  · exact Finset.sup'_le _ _ (fun b hb => h b (by simpa using hb))
  · exfalso; apply hn
    obtain ⟨B, hB⟩ := hne
    exact ⟨B, by simpa using hB⟩

end AuctionMatroidInt.Dev.L51

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv
  AuctionMatroidInt.Dev.L51

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Alg3

open CombOpt.MatroidPolytope AuctionMatroidInt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The price/set invariant of Observation 5.2 (a). -/
def Inv (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) : Prop :=
  I₂ X ∧ ∀ e ∈ X, ε * w e ≤ π e ∧ π e < w e

lemma roundUp_pos_iff (ε u : ℝ) (hε : 0 < ε) : 0 < roundUp ε u ↔ 0 < u := by
  unfold roundUp
  split_ifs with h
  · simp only [h, iff_true]; exact zpow_pos (by linarith) _
  · simp [h]

lemma pbar_swap (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) (hI : ¬ I₂ (insert e X)) (f : α) (hf : f ∈ fundCircuitErase I₂ X e)
    (hmin : ∀ g ∈ fundCircuitErase I₂ X e, π f ≤ π g) : pbar I₂ X π e = π f := by
  unfold pbar
  have hne : (fundCircuitErase I₂ X e).Nonempty := ⟨f, hf⟩
  rw [if_neg he, if_neg hI, dif_pos hne]
  exact le_antisymm (Finset.inf'_le _ hf) (Finset.le_inf' _ _ hmin)

lemma pbar_ins (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) (hI : I₂ (insert e X)) : pbar I₂ X π e = 0 := by
  unfold pbar
  rw [if_neg he, if_pos hI]

lemma price_notin (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) : price ε w I₂ X π e = pbar I₂ X π e + ε * w e := by
  unfold price; rw [if_neg he]

open Classical in
/-- All facts about an executed step (Lines 7-14). -/
lemma exec_facts (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₂ : Finset α → Prop)
    (e : α) (s s' : Alg3State α) (hX : Inv ε w I₂ s.X s.π) (he : e ∉ s.X)
    (hex : Alg3Exec ε w I₂ e s s') :
    I₂ s'.X ∧ e ∈ s'.X ∧ s'.π e = price ε w I₂ s.X s.π e ∧ (∀ x, x ≠ e → s'.π x = s.π x) ∧
      s'.X ⊆ insert e s.X ∧ ε * w e ≤ price ε w I₂ s.X s.π e ∧
      weight s'.π s'.X = weight s.π s.X + ε * w e := by
  obtain ⟨hY, hπ, hrest⟩ := hex
  have hπe : s'.π e = price ε w I₂ s.X s.π e := by rw [hπ]; simp
  have hπx : ∀ x, x ≠ e → s'.π x = s.π x := by intro x hx; rw [hπ]; simp [hx]
  by_cases hI : I₂ (insert e s.X)
  · rw [if_pos hI] at hrest
    have hp : price ε w I₂ s.X s.π e = ε * w e := by
      rw [price_notin ε w I₂ _ _ _ he, pbar_ins ε w I₂ _ _ _ he hI]; ring
    refine ⟨hrest ▸ hI, hrest ▸ Finset.mem_insert_self _ _, hπe, hπx, hrest ▸ le_rfl,
      hp ▸ le_rfl, ?_⟩
    rw [hrest]
    unfold weight
    rw [Finset.sum_insert he, hπe, hp]
    rw [Finset.sum_congr rfl (fun x hx => hπx x (fun h => he (h ▸ hx)))]
    ring
  · rw [if_neg hI] at hrest
    obtain ⟨f, hf, hmin, hX'⟩ := hrest
    have hfX : f ∈ s.X := (Finset.mem_filter.mp hf).1
    have hfe : f ≠ e := fun h => he (h ▸ hfX)
    have hp : price ε w I₂ s.X s.π e = s.π f + ε * w e := by
      rw [price_notin ε w I₂ _ _ _ he, pbar_swap ε w I₂ _ _ _ he hI f hf hmin]
    have hfI : I₂ ((insert e s.X).erase f) := (Finset.mem_filter.mp hf).2
    have hpf := (hX.2 f hfX).1
    have hwf := hw f
    refine ⟨hX' ▸ hfI, hX' ▸ Finset.mem_erase.mpr ⟨hfe.symm, Finset.mem_insert_self _ _⟩, hπe, hπx,
      hX' ▸ Finset.erase_subset _ _, ?_, ?_⟩
    · rw [hp]; nlinarith
    · rw [hX', Finset.erase_insert_of_ne hfe.symm]
      unfold weight
      have hne : e ∉ s.X.erase f := fun h => he (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hne, hπe, hp]
      rw [Finset.sum_congr rfl (fun x hx => hπx x (fun h => he (h ▸ Finset.mem_of_mem_erase hx)))]
      rw [Finset.sum_erase_eq_sub hfX]
      ring

open Classical in
lemma step_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (Xs : Finset α) (πs : α → ℝ) (e : α) (s s' : Alg3State α)
    (hX : Inv ε w I₂ s.X s.π) (he : e ∉ s.X) (hstep : Alg3Step ε w I₁ I₂ Xs πs e s s') :
    Inv ε w I₂ s'.X s'.π ∧ s'.X ⊆ insert e s.X := by
  rcases hstep with ⟨hc, hex⟩ | ⟨_, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exec_facts ε hε w hw I₂ e s s' hX he hex
    have hq : 0 < roundUp ε (w e - price ε w I₂ s.X s.π e) := by
      have := hc.2.1
      rw [← hc.1] at this
      exact this
    have hlt := (roundUp_pos_iff ε _ hε).mp hq
    refine ⟨⟨h1, fun x hx => ?_⟩, h5⟩
    by_cases hxe : x = e
    · subst hxe
      rw [h3]; exact ⟨h6, by linarith⟩
    · have := h5 hx
      have hxs : x ∈ s.X := by
        rcases Finset.mem_insert.mp this with h | h
        · exact absurd h hxe
        · exact h
      rw [h4 x hxe]; exact hX.2 x hxs
  · exact ⟨hX, Finset.subset_insert _ _⟩

lemma scan_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (Xs : Finset α) (πs : α → ℝ) (l : List α) (s s'' : Alg3State α)
    (hscan : Alg3Scan ε w I₁ I₂ Xs πs l s s'') :
    l.Nodup → (∀ e ∈ l, e ∉ s.X) → Inv ε w I₂ s.X s.π →
      Inv ε w I₂ s''.X s''.π ∧ s''.X ⊆ s.X ∪ l.toFinset := by
  induction hscan with
  | nil s => intro _ _ h; exact ⟨h, Finset.subset_union_left⟩
  | cons e l s s' s'' hstep hrest ih =>
    intro hnd hnot hinv
    have hnd' := List.nodup_cons.mp hnd
    have he : e ∉ s.X := hnot e (List.mem_cons_self)
    obtain ⟨hinv', hsub⟩ := step_inv ε hε w hw I₁ I₂ Xs πs e s s' hinv he hstep
    have hnot' : ∀ x ∈ l, x ∉ s'.X := by
      intro x hx hxX
      rcases Finset.mem_insert.mp (hsub hxX) with h | h
      · exact hnd'.1 (h ▸ hx)
      · exact hnot x (List.mem_cons_of_mem _ hx) h
    obtain ⟨h1, h2⟩ := ih hnd'.2 hnot' hinv'
    refine ⟨h1, fun x hx => ?_⟩
    rcases Finset.mem_union.mp (h2 hx) with h | h
    · rcases Finset.mem_insert.mp (hsub h) with rfl | h'
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ (by simp at h ⊢; exact Or.inr h)

lemma roundStart_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₂ : IsMatroid I₂) (X : Finset α) (π : α → ℝ)
    (h : Alg3RoundStart ε w I₁ I₂ X π) : Inv ε w I₂ X π := by
  induction h with
  | init π₀ => exact ⟨hI₂.1.1, by simp⟩
  | next X π s' _ hround ih =>
    obtain ⟨l, hnd, hmem, hscan⟩ := hround
    exact (scan_inv ε hε w hw I₁ I₂ X π l _ _ hscan hnd
      (fun e he => (hmem e).mp he) ih).1

lemma partial_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₂ : IsMatroid I₂) (Xs : Finset α) (πs : α → ℝ)
    (hstart : Alg3RoundStart ε w I₁ I₂ Xs πs) (l : List α) (s : Alg3State α)
    (hs : Alg3Partial ε w I₁ I₂ Xs πs l s) :
    Inv ε w I₂ s.X s.π ∧ s.X ⊆ Xs ∪ l.toFinset := by
  obtain ⟨hnd, hnot, hscan⟩ := hs
  exact scan_inv ε hε w hw I₁ I₂ Xs πs l _ _ hscan hnd hnot
    (roundStart_inv ε hε w hw I₁ I₂ hI₂ Xs πs hstart)

end AuctionMatroidInt.Dev.Alg3

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L55

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.L51

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.L55

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.L55
  AuctionMatroidInt.Dev.L51

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Span

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.L55

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.Span

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.Span

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L54

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.Span
  AuctionMatroidInt.Dev.L51

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma scan_append (ε : ℝ) (w : α → ℝ) (I₁ I₂ : Finset α → Prop) (Xs : Finset α) (πs : α → ℝ)
    (l1 l2 : List α) (a b c : Alg3State α) (h1 : Alg3Scan ε w I₁ I₂ Xs πs l1 a b)
    (h2 : Alg3Scan ε w I₁ I₂ Xs πs l2 b c) : Alg3Scan ε w I₁ I₂ Xs πs (l1 ++ l2) a c := by
  induction h1 with
  | nil s => simpa using h2
  | cons e l s s' s'' hstep hrest ih =>
    exact Alg3Scan.cons e _ s s' c hstep (ih h2)

end AuctionMatroidInt.Dev.L54

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.L54

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L56

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.Span
  AuctionMatroidInt.Dev.L51 AuctionMatroidInt.Dev.L54

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma partial_snoc (ε : ℝ) (w : α → ℝ) (I₁ I₂ : Finset α → Prop) (Xs : Finset α) (πs : α → ℝ)
    (pre : List α) (e : α) (s s' : Alg3State α) (hp : Alg3Partial ε w I₁ I₂ Xs πs pre s)
    (hstep : Alg3Step ε w I₁ I₂ Xs πs e s s') (hnd : (pre ++ [e]).Nodup) (heXs : e ∉ Xs) :
    Alg3Partial ε w I₁ I₂ Xs πs (pre ++ [e]) s' := by
  obtain ⟨hn, hm, hsc⟩ := hp
  refine ⟨hnd, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hm x h
    · rw [List.mem_singleton] at h; exact h ▸ heXs
  · exact scan_append ε w I₁ I₂ Xs πs pre [e] _ s s' hsc
      (Alg3Scan.cons e [] s s' s' hstep (Alg3Scan.nil s'))

end AuctionMatroidInt.Dev.L56

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.L54
  AuctionMatroidInt.Dev.L56 AuctionMatroidInt.Dev.L51 AuctionMatroidInt.Dev.Span

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L57

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.Span
  AuctionMatroidInt.Dev.L51 AuctionMatroidInt.Dev.L54 AuctionMatroidInt.Dev.L56
  AuctionMatroidInt.Dev.L55

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma roundUp_le (ε u : ℝ) (hε : 0 < ε) : roundUp ε u ≤ (1 + ε) * max u 0 := by
  unfold roundUp
  split_ifs with h
  · have h1 : (1 : ℝ) < 1 + ε := by linarith
    have hpos : (0 : ℝ) < 1 + ε := by linarith
    have hx := Int.ceil_lt_add_one (Real.logb (1 + ε) u)
    calc (1 + ε) ^ (⌈Real.logb (1 + ε) u⌉ : ℤ)
        = (1 + ε) ^ ((⌈Real.logb (1 + ε) u⌉ : ℤ) : ℝ) := (Real.rpow_intCast _ _).symm
      _ ≤ (1 + ε) ^ (Real.logb (1 + ε) u + 1) :=
          Real.rpow_le_rpow_of_exponent_le h1.le hx.le
      _ = (1 + ε) ^ (Real.logb (1 + ε) u) * (1 + ε) := by
          rw [Real.rpow_add hpos, Real.rpow_one]
      _ = u * (1 + ε) := by rw [Real.rpow_logb hpos h1.ne' h]
      _ = (1 + ε) * max u 0 := by rw [max_eq_left h.le]; ring
  · have : 0 ≤ (1 + ε) * max u 0 := by positivity
    simpa using this

/-- Bookkeeping of `π(X)` and `Y` along a scan. -/
def R (ε : ℝ) (w : α → ℝ) (Xs : Finset α) (πs : α → ℝ) (pre : List α) (s : Alg3State α) : Prop :=
  Xs ⊆ s.Y ∧ s.Y ⊆ Xs ∪ pre.toFinset ∧
    weight s.π s.X = weight πs Xs + ε * weight w (s.Y \ Xs)

open Classical in
lemma scan_R (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (hI₂ : IsMatroid I₂) (Xs : Finset α) (πs : α → ℝ) (hst : Alg3RoundStart ε w I₁ I₂ Xs πs)
    (l : List α) (s s'' : Alg3State α) (hscan : Alg3Scan ε w I₁ I₂ Xs πs l s s'') :
    ∀ pre : List α, Alg3Partial ε w I₁ I₂ Xs πs pre s → (pre ++ l).Nodup →
      (∀ e ∈ l, e ∉ Xs) → R ε w Xs πs pre s → R ε w Xs πs (pre ++ l) s'' := by
  induction hscan with
  | nil s => intro pre _ _ _ hR; simpa using hR
  | cons e l s s' s'' hstep hrest ih =>
    intro pre hpart hnd hnot hR
    obtain ⟨hinv, hsub⟩ := partial_inv ε hε w hw I₁ I₂ hI₂ Xs πs hst pre s hpart
    have hnd' : (pre ++ e :: l).Nodup := hnd
    have hel : e ∉ pre := by
      intro h
      have := List.nodup_append.mp hnd'
      exact this.2.2 e h e (List.mem_cons_self) rfl
    have heXs : e ∉ Xs := hnot e (List.mem_cons_self)
    have heX : e ∉ s.X := by
      intro h
      rcases Finset.mem_union.mp (hsub h) with h' | h'
      · exact heXs h'
      · exact hel (List.mem_toFinset.mp h')
    have hnd1 : (pre ++ [e]).Nodup := by
      have := List.nodup_append.mp (show ((pre ++ [e]) ++ l).Nodup by simpa using hnd')
      exact this.1
    have hpart' := partial_snoc ε w I₁ I₂ Xs πs pre e s s' hpart hstep hnd1 heXs
    obtain ⟨hR1, hR2, hR3⟩ := hR
    have hR' : R ε w Xs πs (pre ++ [e]) s' := by
      rcases hstep with ⟨hc, hex⟩ | ⟨_, rfl⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exec_facts ε hε w hw I₂ e s s' hinv heX hex
        have heY : e ∉ s.Y := by
          intro h
          rcases Finset.mem_union.mp (hR2 h) with h' | h'
          · exact heXs h'
          · exact hel (List.mem_toFinset.mp h')
        have hY : s'.Y = insert e s.Y := hex.1
        refine ⟨?_, ?_, ?_⟩
        · rw [hY]; exact hR1.trans (Finset.subset_insert _ _)
        · rw [hY]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_union_right _ (by simp)
          · rcases Finset.mem_union.mp (hR2 hx) with h | h
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ (by simp at h ⊢; tauto)
        · rw [h7, hR3, hY]
          have : insert e s.Y \ Xs = insert e (s.Y \ Xs) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨h | h, h'⟩
              · exact Or.inl h
              · exact Or.inr ⟨h, h'⟩
            · rintro (h | ⟨h, h'⟩)
              · exact ⟨Or.inl h, h ▸ heXs⟩
              · exact ⟨Or.inr h, h'⟩
          rw [this]
          unfold weight
          rw [Finset.sum_insert (fun h => heY (Finset.mem_sdiff.mp h).1)]
          ring
      · refine ⟨hR1, hR2.trans ?_, hR3⟩
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (by simp at h ⊢; tauto)
    have := ih (pre ++ [e]) hpart' (by simpa using hnd')
      (fun x hx => hnot x (List.mem_cons_of_mem _ hx)) hR'
    simpa using this

end AuctionMatroidInt.Dev.L57

namespace AuctionMatroidInt.Dev.L57

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.L55

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.L57

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.L54
  AuctionMatroidInt.Dev.L56 AuctionMatroidInt.Dev.L57 AuctionMatroidInt.Dev.L55
  AuctionMatroidInt.Dev.L51

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Gap

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.Span
  AuctionMatroidInt.Dev.L51 AuctionMatroidInt.Dev.L54 AuctionMatroidInt.Dev.L56
  AuctionMatroidInt.Dev.L55 AuctionMatroidInt.Dev.L57

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma round_delta (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (hI₂ : IsMatroid I₂) (Xs : Finset α) (πs : α → ℝ) (hst : Alg3RoundStart ε w I₁ I₂ Xs πs)
    (s' : Alg3State α) (hround : Alg3Round ε w I₁ I₂ Xs πs s') :
    weight s'.π s'.X = weight πs Xs + ε * weight w (s'.Y \ Xs) := by
  obtain ⟨l, hnd, hmem, hscan⟩ := hround
  have hR0 : R ε w Xs πs [] ⟨Xs, Xs, πs⟩ :=
    ⟨Finset.Subset.refl _, by simp, by simp [weight]⟩
  have hpart0 : Alg3Partial ε w I₁ I₂ Xs πs [] ⟨Xs, Xs, πs⟩ :=
    ⟨List.nodup_nil, by simp, Alg3Scan.nil _⟩
  have hR := scan_R ε hε w hw I₁ I₂ hI₂ Xs πs hst l _ _ hscan [] hpart0 (by simpa using hnd)
    (fun e he => (hmem e).mp he) hR0
  exact hR.2.2

lemma round_delta_nonneg (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₂ : IsMatroid I₂) (Xs : Finset α) (πs : α → ℝ)
    (hst : Alg3RoundStart ε w I₁ I₂ Xs πs) (s' : Alg3State α)
    (hround : Alg3Round ε w I₁ I₂ Xs πs s') :
    weight πs Xs ≤ weight s'.π s'.X := by
  rw [round_delta ε hε w hw I₁ I₂ hI₂ Xs πs hst s' hround]
  have : 0 ≤ weight w (s'.Y \ Xs) :=
    Finset.sum_nonneg (fun x _ => (hw x).le)
  nlinarith

lemma run_start (ε : ℝ) (w : α → ℝ) (I₁ I₂ : Finset α → Prop) (T : ℕ) (Xt : ℕ → Finset α)
    (πt : ℕ → α → ℝ) (h0 : Xt 0 = ∅)
    (hr : ∀ t < T, ∃ s' : Alg3State α, Alg3Round ε w I₁ I₂ (Xt t) (πt t) s' ∧
      s'.X = Xt (t + 1) ∧ s'.π = πt (t + 1)) :
    ∀ t ≤ T, Alg3RoundStart ε w I₁ I₂ (Xt t) (πt t) := by
  intro t
  induction t with
  | zero => intro _; rw [h0]; exact Alg3RoundStart.init _
  | succ t ih =>
    intro ht
    obtain ⟨s', hs1, hs2, hs3⟩ := hr t (by omega)
    have := Alg3RoundStart.next (Xt t) (πt t) s' (ih (by omega)) hs1
    rw [hs2, hs3] at this
    exact this

lemma gap_core (ε : ℝ) (hε : 0 < ε) (hε3 : ε < 1 / 3) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₁ : IsMatroid I₁) (hI₂ : IsMatroid I₂) (hL₁ : Loopless I₁)
    (hL₂ : Loopless I₂) (T : ℕ) (Xt : ℕ → Finset α) (πt : ℕ → α → ℝ) (h0 : Xt 0 = ∅)
    (hr : ∀ t < T, ∃ s' : Alg3State α, Alg3Round ε w I₁ I₂ (Xt t) (πt t) s' ∧
      s'.X = Xt (t + 1) ∧ s'.π = πt (t + 1))
    (opt : ℝ) (hopt : 0 < opt) (hY₀ : ∃ Y₀, I₁ Y₀ ∧ I₂ Y₀ ∧ weight w Y₀ = opt)
    (G : ℝ) (hG : 0 < G) (hU0 : potential ε w I₁ I₂ ∅ (πt 0) ≤ G * opt)
    (hX : ∀ t ≤ T, weight w (Xt t) < (1 - 3 * ε) * opt) :
    (T : ℝ) * Real.log (1 + ε) ≤ Real.log G + 2 * (1 + ε) / ε - Real.log ε := by
  have hε1 : ε < 1 := by linarith
  have hc : (0 : ℝ) < 1 + ε := by linarith
  have hstart := run_start ε w I₁ I₂ T Xt πt h0 hr
  obtain ⟨Y₀, hY₁, hY₂, hYw⟩ := hY₀
  set U : ℕ → ℝ := fun t => potential ε w I₁ I₂ (Xt t) (πt t) with hU
  set P : ℕ → ℝ := fun t => weight (πt t) (Xt t) with hP
  have hP0 : P 0 = 0 := by simp [hP, h0, weight]
  have h_step : ∀ t < T, U (t + 1) ≤ U t / (1 + ε) + ε * weight w (Xt t) +
      2 * (P (t + 1) - P t) := by
    intro t ht
    obtain ⟨s', hs1, hs2, hs3⟩ := hr t ht
    have := AuctionMatroidInt.lemma_5_7 ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ (Xt t) (πt t)
      (hstart t ht.le) s' hs1
    rw [hs2, hs3] at this
    exact this
  have h_mono : ∀ t < T, P t ≤ P (t + 1) := by
    intro t ht
    obtain ⟨s', hs1, hs2, hs3⟩ := hr t ht
    have := round_delta_nonneg ε hε w hw I₁ I₂ hI₂ (Xt t) (πt t) (hstart t ht.le) s' hs1
    rw [hs2, hs3] at this
    exact this
  have h_lb : ∀ t ≤ T, (1 - ε) * opt ≤ U t := by
    intro t ht
    have hpart : Alg3Partial ε w I₁ I₂ (Xt t) (πt t) [] ⟨Xt t, Xt t, πt t⟩ :=
      ⟨List.nodup_nil, by simp, Alg3Scan.nil _⟩
    have := AuctionMatroidInt.lemma_5_5 ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ (Xt t) (πt t)
      (hstart t ht) [] ⟨Xt t, Xt t, πt t⟩ hpart Y₀ hY₁ hY₂
    rw [hYw] at this
    exact this
  have h_PT : P T ≤ opt := by
    have hinv := roundStart_inv ε hε w hw I₁ I₂ hI₂ (Xt T) (πt T) (hstart T le_rfl)
    have h1 : P T ≤ weight w (Xt T) :=
      Finset.sum_le_sum (fun x hx => (hinv.2 x hx).2.le)
    have := hX T le_rfl
    nlinarith
  set g : ℕ → ℝ := fun t => U t - (1 - 2 * ε) * opt with hg
  have hg_lb : ∀ t ≤ T, ε * opt ≤ g t := by
    intro t ht
    have := h_lb t ht
    simp only [hg]; nlinarith
  have hg_step : ∀ t < T, g (t + 1) ≤ g t / (1 + ε) + 2 * (P (t + 1) - P t) := by
    intro t ht
    have h1 := h_step t ht
    have h2 := hX t ht.le
    have h3 : ε * weight w (Xt t) ≤ ε * ((1 - 3 * ε) * opt) :=
      mul_le_mul_of_nonneg_left h2.le hε.le
    have h4 : ε * ((1 - 3 * ε) * opt) ≤ (1 - 2 * ε) * opt - (1 - 2 * ε) * opt / (1 + ε) := by
      have : (1 - 2 * ε) * opt - (1 - 2 * ε) * opt / (1 + ε) = (1 - 2 * ε) * opt * ε / (1 + ε) := by
        field_simp; ring
      rw [this, le_div_iff₀ hc]
      nlinarith [mul_pos hopt (mul_pos hε hε), mul_pos (mul_pos hopt hε) (mul_pos hε hε)]
    simp only [hg]
    have h5 : U t / (1 + ε) - (1 - 2 * ε) * opt / (1 + ε) = (U t - (1 - 2 * ε) * opt) / (1 + ε) := by
      ring
    linarith
  set K : ℝ := 2 * (1 + ε) / (ε * opt) with hK
  have hKpos : 0 < K := by positivity
  have hg_exp : ∀ t ≤ T, g t ≤ g 0 * ((1 + ε) ^ t)⁻¹ * Real.exp (K * P t) := by
    intro t
    induction t with
    | zero => intro _; simp [hP0]
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      have hmono := h_mono t (by omega)
      have hdP : 0 ≤ P (t + 1) - P t := by linarith
      have hgt := hg_lb t (by omega)
      have hstep := hg_step t (by omega)
      have h2 : 2 * (P (t + 1) - P t) ≤ g t / (1 + ε) * (K * (P (t + 1) - P t)) := by
        have : g t / (1 + ε) * (K * (P (t + 1) - P t)) = g t * (2 / (ε * opt)) * (P (t + 1) - P t) := by
          simp only [hK]; field_simp
        rw [this]
        have hεo : 0 < ε * opt := mul_pos hε hopt
        have : 2 ≤ g t * (2 / (ε * opt)) := by
          rw [mul_div_assoc', le_div_iff₀ hεo]; nlinarith
        nlinarith
      have h3 : g (t + 1) ≤ g t / (1 + ε) * Real.exp (K * (P (t + 1) - P t)) := by
        have := Real.add_one_le_exp (K * (P (t + 1) - P t))
        have hgt0 : 0 ≤ g t / (1 + ε) := div_nonneg (by nlinarith [mul_pos hε hopt]) hc.le
        nlinarith [mul_le_mul_of_nonneg_left this hgt0]
      have h4 : g t / (1 + ε) * Real.exp (K * (P (t + 1) - P t)) ≤
          g 0 * ((1 + ε) ^ (t + 1))⁻¹ * Real.exp (K * P (t + 1)) := by
        have : g 0 * ((1 + ε) ^ (t + 1))⁻¹ * Real.exp (K * P (t + 1)) =
            (g 0 * ((1 + ε) ^ t)⁻¹ * Real.exp (K * P t)) / (1 + ε) *
              Real.exp (K * (P (t + 1) - P t)) := by
          rw [pow_succ, mul_inv, show K * P (t + 1) = K * P t + K * (P (t + 1) - P t) by ring,
            Real.exp_add]
          field_simp
        rw [this]
        have := Real.exp_pos (K * (P (t + 1) - P t))
        have := div_le_div_of_nonneg_right ih' hc.le
        exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      linarith
  -- combine
  have hg0 : g 0 ≤ G * opt := by
    have : U 0 ≤ G * opt := by simp only [hU, h0]; simpa [h0] using hU0
    simp only [hg]; nlinarith
  have hfin : ε * opt ≤ G * opt * ((1 + ε) ^ T)⁻¹ * Real.exp (2 * (1 + ε) / ε) := by
    have h1 := (hg_lb T le_rfl).trans (hg_exp T le_rfl)
    have hKP : K * P T ≤ 2 * (1 + ε) / ε := by
      have : K * opt = 2 * (1 + ε) / ε := by simp only [hK]; field_simp
      rw [← this]; exact mul_le_mul_of_nonneg_left h_PT hKpos.le
    have h2 : Real.exp (K * P T) ≤ Real.exp (2 * (1 + ε) / ε) := Real.exp_le_exp.mpr hKP
    have hg0' : 0 ≤ g 0 := by have := hg_lb 0 (Nat.zero_le _); nlinarith [mul_pos hε hopt]
    have hinv : 0 ≤ ((1 + ε) ^ T)⁻¹ := by positivity
    calc ε * opt ≤ g 0 * ((1 + ε) ^ T)⁻¹ * Real.exp (K * P T) := h1
      _ ≤ G * opt * ((1 + ε) ^ T)⁻¹ * Real.exp (2 * (1 + ε) / ε) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hg0 hinv) h2 (Real.exp_pos _).le
        positivity
  have hfin' : ε ≤ G * ((1 + ε) ^ T)⁻¹ * Real.exp (2 * (1 + ε) / ε) := by
    have : ε * opt ≤ (G * ((1 + ε) ^ T)⁻¹ * Real.exp (2 * (1 + ε) / ε)) * opt := by
      calc ε * opt ≤ _ := hfin
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hopt
  have hlog := Real.log_le_log hε hfin'
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hG.ne' (by positivity),
    Real.log_inv, Real.log_pow, Real.log_exp] at hlog
  linarith

lemma arith_final (ε : ℝ) (hε : 0 < ε) (hε3 : ε < 1 / 3) (T L : ℝ) (hT : 0 ≤ T)
    (h : T * Real.log (1 + ε) ≤ L + 2 * (1 + ε) / ε - Real.log ε) :
    T ≤ 2 * ε⁻¹ * L + 8 * (ε⁻¹) ^ 2 := by
  have hc : (0 : ℝ) < 1 + ε := by linarith
  have h1 : ε / (1 + ε) ≤ Real.log (1 + ε) := by
    have := Real.one_sub_inv_le_log_of_pos hc
    have e : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    rwa [e] at this
  have h2 : ε / 2 ≤ Real.log (1 + ε) := by
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by norm_num) hc]; nlinarith
  have h3 : -Real.log ε ≤ ε⁻¹ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
    rw [Real.log_inv] at this
    linarith
  have ha : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have ha0 : 0 < ε⁻¹ := inv_pos.mpr hε
  have h4 : 2 * (1 + ε) / ε ≤ 3 * ε⁻¹ := by
    have : 2 * (1 + ε) / ε = 2 * ε⁻¹ + 2 := by field_simp
    rw [this]
    have : 3 < ε⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) hε]; linarith
    linarith
  have h5 : T * (ε / 2) ≤ L + 4 * ε⁻¹ := by
    have := mul_le_mul_of_nonneg_left h2 hT
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * ε⁻¹ by positivity)
  have : 2 * ε⁻¹ * (T * (ε / 2)) = T := by
    calc 2 * ε⁻¹ * (T * (ε / 2)) = T * (ε * ε⁻¹) := by ring
      _ = T := by rw [ha]; ring
  nlinarith

end AuctionMatroidInt.Dev.Gap
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Prop58

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.Span
  AuctionMatroidInt.Dev.L51 AuctionMatroidInt.Dev.L54 AuctionMatroidInt.Dev.L56
  AuctionMatroidInt.Dev.L55 AuctionMatroidInt.Dev.L57 AuctionMatroidInt.Dev.Gap

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma U0_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₁ : IsMatroid I₁) (hL₂ : Loopless I₂) (π : α → ℝ) (m : ℝ)
    (hm0 : 0 ≤ m) (hm : ∀ e, w e ≤ m) :
    potential ε w I₁ I₂ ∅ π ≤ (CombOpt.MatroidPolytope.rank I₁ Finset.univ : ℝ) * m := by
  classical
  classical
  unfold potential
  have h0 : weight π (∅ : Finset α) = 0 := by simp [weight]
  have hq : ∀ e, utility ε w I₂ ∅ π e ≤ m := by
    intro e
    unfold utility
    rw [price_notin ε w I₂ ∅ π e (by simp)]
    have hp : pbar I₂ ∅ π e = 0 := by
      unfold pbar
      rw [if_neg (by simp), if_pos (by simpa using hL₂ e)]
    rw [hp]
    have h1 := roundUp_le ε (w e - (0 + ε * w e)) hε
    have hwe := hw e
    have h2 : 0 ≤ w e - (0 + ε * w e) := by nlinarith
    rw [max_eq_left h2] at h1
    have h3 : (1 + ε) * (w e - (0 + ε * w e)) ≤ w e := by
      nlinarith [mul_pos (mul_pos hε hε) hwe]
    linarith [hm e]
  have hne := exists_basis_extend I₁ Finset.univ ∅ hI₁.1.1 (Finset.empty_subset _)
  rw [h0, zero_add]
  apply maxBaseWeight_le I₁ (by obtain ⟨B, hB, _⟩ := hne; exact ⟨B, hB⟩)
  intro B hB
  have hcard : B.card ≤ CombOpt.MatroidPolytope.rank I₁ Finset.univ := by
    unfold CombOpt.MatroidPolytope.rank
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hB.1, hB.2.1⟩)
  calc weight (utility ε w I₂ ∅ π) B ≤ ∑ e ∈ B, m := Finset.sum_le_sum (fun e _ => hq e)
    _ = B.card * m := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hm0

lemma out_common (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₁ : IsMatroid I₁) (hI₂ : IsMatroid I₂) (hL₁ : Loopless I₁)
    (hL₂ : Loopless I₂) (T : ℕ) (X : Finset α) (hX : IsAlg3Output ε w I₁ I₂ T X) :
    I₁ X ∧ I₂ X := by
  obtain ⟨Xt, ⟨πt, h0, hr⟩, t₀, ht₀, hXeq, hmax⟩ := hX
  subst hXeq
  cases t₀ with
  | zero => rw [h0]; exact ⟨hI₁.1.1, hI₂.1.1⟩
  | succ t =>
    obtain ⟨s', hs1, hs2, hs3⟩ := hr t (by omega)
    have hst := run_start ε w I₁ I₂ T Xt πt h0 hr t (by omega)
    obtain ⟨l, hnd, hmem, hscan⟩ := hs1
    have := (AuctionMatroidInt.lemma_5_4 ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂).2.2 (Xt t) (πt t)
      l s' hst ⟨hnd, fun e he => (hmem e).1 he, hscan⟩
    rw [← hs2]; exact this

lemma main_gap (ε : ℝ) (hε : 0 < ε) (hε3 : ε < 1 / 3) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₁ : IsMatroid I₁) (hI₂ : IsMatroid I₂) (hL₁ : Loopless I₁)
    (hL₂ : Loopless I₂) (T : ℕ) (X : Finset α) (hX : IsAlg3Output ε w I₁ I₂ T X)
    (G : ℝ) (hG1 : 1 ≤ G)
    (hmG : ∀ opt : ℝ, 0 < opt → (∀ Y, I₁ Y → I₂ Y → weight w Y ≤ opt) →
      ∃ m, 0 ≤ m ∧ (∀ e, w e ≤ m) ∧
        (CombOpt.MatroidPolytope.rank I₁ Finset.univ : ℝ) * m ≤ G * opt)
    (hbad : ∃ Y, I₁ Y ∧ I₂ Y ∧ weight w X < (1 - 3 * ε) * weight w Y) :
    (T : ℝ) ≤ 2 * ε⁻¹ * Real.log G + 8 * (ε⁻¹) ^ 2 := by
  classical
  obtain ⟨Xt, ⟨πt, h0, hr⟩, t₀, ht₀, hXeq, hmax⟩ := hX
  obtain ⟨Yb, hYb1, hYb2, hYbw⟩ := hbad
  have h13 : 0 < 1 - 3 * ε := by linarith
  have hwX : 0 ≤ weight w X := Finset.sum_nonneg (fun x _ => (hw x).le)
  have hYbpos : 0 < weight w Yb := by
    by_contra h
    push_neg at h
    nlinarith [mul_nonneg h13.le (neg_nonneg.2 h)]
  obtain ⟨Y₀, hY₀mem, hY₀max⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun Y => I₁ Y ∧ I₂ Y)) (weight w) ⟨Yb, by simp [hYb1, hYb2]⟩
  have hY₀c : I₁ Y₀ ∧ I₂ Y₀ := by simpa using hY₀mem
  have hmaxall : ∀ Y, I₁ Y → I₂ Y → weight w Y ≤ weight w Y₀ :=
    fun Y h1 h2 => hY₀max Y (by simp [h1, h2])
  have hopt : 0 < weight w Y₀ := lt_of_lt_of_le hYbpos (hmaxall Yb hYb1 hYb2)
  obtain ⟨m, hm0, hm, hrm⟩ := hmG _ hopt hmaxall
  have hU0 : potential ε w I₁ I₂ ∅ (πt 0) ≤ G * weight w Y₀ :=
    (U0_le ε hε (by linarith) w hw I₁ I₂ hI₁ hL₂ (πt 0) m hm0 hm).trans hrm
  have hXt : ∀ t ≤ T, weight w (Xt t) < (1 - 3 * ε) * weight w Y₀ := by
    intro t ht
    calc weight w (Xt t) ≤ weight w (Xt t₀) := hmax t ht
      _ = weight w X := by rw [hXeq]
      _ < (1 - 3 * ε) * weight w Yb := hYbw
      _ ≤ (1 - 3 * ε) * weight w Y₀ :=
          mul_le_mul_of_nonneg_left (hmaxall Yb hYb1 hYb2) h13.le
  have := gap_core ε hε hε3 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ T Xt πt h0 hr (weight w Y₀) hopt
    ⟨Y₀, hY₀c.1, hY₀c.2, rfl⟩ G (by linarith) hU0 hXt
  exact arith_final ε hε hε3 T (Real.log G) (Nat.cast_nonneg _) this

lemma main_all (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₁ : IsMatroid I₁) (hI₂ : IsMatroid I₂) (hL₁ : Loopless I₁)
    (hL₂ : Loopless I₂) (T : ℕ) (X : Finset α) (hX : IsAlg3Output ε w I₁ I₂ T X)
    (G : ℝ) (hG1 : 1 ≤ G)
    (hmG : ∀ opt : ℝ, 0 < opt → (∀ Y, I₁ Y → I₂ Y → weight w Y ≤ opt) →
      ∃ m, 0 ≤ m ∧ (∀ e, w e ≤ m) ∧
        (CombOpt.MatroidPolytope.rank I₁ Finset.univ : ℝ) * m ≤ G * opt)
    (hT : ¬ (T : ℝ) ≤ 2 * ε⁻¹ * Real.log G + 8 * (ε⁻¹) ^ 2) :
    I₁ X ∧ I₂ X ∧ ∀ Y : Finset α, I₁ Y → I₂ Y → (1 - 3 * ε) * weight w Y ≤ weight w X := by
  refine ⟨(out_common ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ T X hX).1,
    (out_common ε hε hε1 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ T X hX).2, ?_⟩
  intro Y hY1 hY2
  by_cases hε3 : 1 / 3 ≤ ε
  · have h1 : 0 ≤ weight w X := Finset.sum_nonneg (fun x _ => (hw x).le)
    have h2 : 0 ≤ weight w Y := Finset.sum_nonneg (fun x _ => (hw x).le)
    nlinarith
  · push_neg at hε3
    by_contra hlt
    push_neg at hlt
    exact hT (main_gap ε hε hε3 w hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ T X hX G hG1 hmG ⟨Y, hY1, hY2, hlt⟩)

end AuctionMatroidInt.Dev.Prop58

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Prop58

theorem chk_remark_5_12 :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] (ε : ℝ), 0 < ε → ε < 1 →
      ∀ I₁ I₂ : Finset α → Prop,
        CombOpt.MatroidPolytope.IsMatroid I₁ → CombOpt.MatroidPolytope.IsMatroid I₂ →
        Loopless I₁ → Loopless I₂ →
        CombOpt.MatroidPolytope.rank I₁ Finset.univ ≤ 2 * maxCommonCard I₁ I₂ →
        ∀ T : ℕ, C / ε ^ 2 ≤ T →
        ∀ X : Finset α, IsAlg3Output ε (fun _ => 1) I₁ I₂ T X →
          I₁ X ∧ I₂ X ∧ ∀ Y : Finset α, I₁ Y → I₂ Y →
            (1 - 3 * ε) * (Y.card : ℝ) ≤ X.card := by
  refine ⟨10, by norm_num, ?_⟩
  intro α _ _ ε hε hε1 I₁ I₂ hI₁ hI₂ hL₁ hL₂ hrk T hT X hX
  have hw : ∀ e : α, 0 < (fun _ : α => (1 : ℝ)) e := fun _ => one_pos
  have hcard : ∀ Y : Finset α, weight (fun _ : α => (1 : ℝ)) Y = Y.card := by
    intro Y; simp [weight]
  have := main_all ε hε hε1 (fun _ => 1) hw I₁ I₂ hI₁ hI₂ hL₁ hL₂ T X hX 2 (by norm_num) ?_ ?_
  · simpa only [hcard] using this
  · intro opt hopt hmax
    refine ⟨1, zero_le_one, fun _ => le_rfl, ?_⟩
    have h1 : (maxCommonCard I₁ I₂ : ℝ) ≤ opt := by
      have : maxCommonCard I₁ I₂ ≤ ⌊opt⌋₊ := by
        unfold maxCommonCard
        apply Finset.sup_le
        intro Y hY
        have hY' : I₁ Y ∧ I₂ Y := by simpa using hY
        apply Nat.le_floor
        have := hmax Y hY'.1 hY'.2
        rwa [hcard] at this
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le hopt.le)
    have h2 : (CombOpt.MatroidPolytope.rank I₁ Finset.univ : ℝ) ≤ 2 * maxCommonCard I₁ I₂ := by
      exact_mod_cast hrk
    linarith
  · intro hle
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hpos : 0 < ε⁻¹ := inv_pos.mpr hε
    have hge : 1 ≤ ε⁻¹ := by
      rw [le_inv_comm₀ one_pos hε]; simp; linarith
    have hsq : ε⁻¹ ≤ ε⁻¹ ^ 2 := by nlinarith
    have hTT : 10 * (ε⁻¹) ^ 2 ≤ (T : ℝ) := by
      have : 10 / ε ^ 2 = 10 * (ε⁻¹) ^ 2 := by rw [div_eq_mul_inv, inv_pow]
      rw [← this]; exact hT
    have : 2 * ε⁻¹ * Real.log 2 < 2 * ε⁻¹ := by nlinarith
    nlinarith

end AuctionMatroidInt
end

theorem solution : type_of% @AuctionMatroidInt.chk_remark_5_12 := @AuctionMatroidInt.chk_remark_5_12
