-- Prove2me | solution 1 for EFXMultigraph.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:15:27.882937+00:00
-- url     : https://prove2.me/submissions/9122c38d-4cc0-49d3-814d-9a4d3341d09a

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Theorems.hex_16.hex_5b.Thm_EFXMultigraph_lemma_4_2

set_option autoImplicit false

open Classical
set_option linter.unusedSectionVars false

namespace EFXMultigraph
namespace PKG_S4

variable {n m : ℕ} {I : MultigraphInstance n m}

lemma mem_Eij {Γ : Multigraph n m} {i j : Fin n} {g : Fin m} :
    g ∈ Γ.Eij i j ↔ Γ.ends g = s(i, j) := by
  simp [Multigraph.Eij]

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp [Multigraph.Eij, Sym2.eq_swap]

lemma Eij_sub_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg
  simp only [Multigraph.E, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_Eij.1 hg]; exact Sym2.mem_mk_left _ _

lemma holder {Γ : Multigraph n m} {Y : Alloc n m} (hY : ∀ q, Y q ⊆ Γ.E q) {i j q : Fin n}
    {g : Fin m} (hg : g ∈ Γ.Eij i j) (hq : g ∈ Y q) : q = i ∨ q = j := by
  have h1 := hY q hq
  simp only [Multigraph.E, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  rw [mem_Eij.1 hg] at h1
  simpa using h1

lemma Eij_eq_of_common {Γ : Multigraph n m} {i j k : Fin n} {g : Fin m}
    (h1 : g ∈ Γ.Eij i j) (h2 : g ∈ Γ.Eij i k) : j = k := by
  rw [mem_Eij] at h1 h2; rw [h1] at h2; exact Sym2.congr_right.1 h2

lemma Eij_self_empty (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g
  simp only [Multigraph.Eij, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

variable (U : UnitBundles I)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left

lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right

lemma mem_allocated {Y : Alloc n m} {g : Fin m} : g ∈ allocated Y ↔ ∃ q, g ∈ Y q := by
  simp [allocated]

lemma notResents_of_le {Y : Alloc n m} {x i : Fin n}
    (h : I.v x (U.a x i) ≤ I.v x (Y x)) : ¬ Resents U Y x i := by
  intro hr; exact absurd hr.2 (not_lt.2 h)

lemma notResents_of_sub {Y : Alloc n m} {x i : Fin n} (h : U.a x i ⊆ Y x) :
    ¬ Resents U Y x i :=
  notResents_of_le U (I.mono x _ _ h)

lemma le_of_notResents {Y : Alloc n m} {x i : Fin n} (hxi : x ≠ i) (h : ¬ Resents U Y x i) :
    I.v x (U.a x i) ≤ I.v x (Y x) := by
  by_contra h'; exact h ⟨hxi, lt_of_not_ge h'⟩

/-- In a unitary orientation, a resented bundle `a_{x,i}` meets some allocated bundle. -/
lemma resent_alloc {Y : Alloc n m} (hO : IsOrientation I.graph Y) (hU : IsUnitary U Y)
    {x i : Fin n} (hr : Resents U Y x i) :
    ∃ g ∈ U.a x i, g ∈ Y x ∧ g ∈ I.graph.Eij x i ∨ g ∈ Y i := by
  have hnd : ¬ Disjoint (U.a x i) (allocated Y) := by
    intro hd
    have := (hU x).2 (U.a x i) ⟨x, i, hr.1, Or.inl rfl⟩ hd
    exact absurd hr.2 (not_lt.2 this)
  obtain ⟨g, hg, hga⟩ := Finset.not_disjoint_iff.1 hnd
  obtain ⟨q, hq⟩ := (mem_allocated).1 hga
  have hgE := a_sub U x i hg
  rcases holder hO.2 hgE hq with rfl | rfl
  · exact ⟨g, hg, Or.inl ⟨hq, hgE⟩⟩
  · exact ⟨g, hg, Or.inr hq⟩

/-- Key lemma: in a basic allocation, if `x` resents `i` then `X_i` meets `a_{x,i}`. -/
lemma resent_not_disj {Y : Alloc n m} (hY : IsBasic U Y) {x i : Fin n} (hr : Resents U Y x i)
    (hD : Disjoint (Y i) (U.a i x) ∨ Disjoint (Y i) (U.a x i)) : False := by
  have hYi : Y i = U.a i x := hY.2.2.2 x i hr
  have hD' : Disjoint (Y i) (U.a x i) := by
    rcases hD with hD | hD
    · rw [hYi] at hD
      have : U.a i x = ∅ := Finset.disjoint_self_iff_empty _ |>.1 hD
      rw [hYi, this]; exact Finset.disjoint_empty_left _
    · exact hD
  obtain ⟨g, hg, h⟩ := resent_alloc U hY.1 hY.2.1 hr
  rcases h with ⟨hgx, hgE⟩ | hgi
  · rcases (hY.2.1 x).1 i hr.1.symm with h | h | h
    · exact notResents_of_sub U (by
        intro y hy; have : y ∈ Y x ∩ I.graph.Eij x i := by rw [h]; exact hy
        exact (Finset.mem_inter.1 this).1) hr
    · apply notResents_of_sub U _ hr
      intro y hy
      have hyE : y ∈ I.graph.Eij x i := a_sub U x i hy
      rw [Eij_comm, ← U.cover i x] at hyE
      rcases Finset.mem_union.1 hyE with hya | hyb
      · rw [← hYi] at hya
        exact absurd hy (Finset.disjoint_left.1 hD' hya)
      · have : y ∈ Y x ∩ I.graph.Eij x i := by rw [h]; exact hyb
        exact (Finset.mem_inter.1 this).1
    · have : g ∈ Y x ∩ I.graph.Eij x i := Finset.mem_inter.2 ⟨hgx, hgE⟩
      rw [h] at this; simp at this
  · exact Finset.disjoint_left.1 hD' hgi hg

lemma resented_nonempty {Y : Alloc n m} (hY : IsBasic U Y) {x i : Fin n}
    (hr : Resents U Y x i) : (Y i).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  exact resent_not_disj U hY hr (Or.inl (by rw [h]; exact Finset.disjoint_empty_left _))

lemma unique_resenter {Y : Alloc n m} (hY : IsBasic U Y) {x x' i : Fin n}
    (hr : Resents U Y x i) (hr' : Resents U Y x' i) : x = x' := by
  obtain ⟨g, hg⟩ := resented_nonempty U hY hr
  have h1 : g ∈ U.a i x := hY.2.2.2 x i hr ▸ hg
  have h2 : g ∈ U.a i x' := hY.2.2.2 x' i hr' ▸ hg
  exact Eij_eq_of_common (a_sub U i x h1) (a_sub U i x' h2)

/-- If `x` resents `i` (basic) and `X_i ⊆ E_{i,z}` then `x = z`. -/
lemma resenter_of_sub {Y : Alloc n m} (hY : IsBasic U Y) {x i z : Fin n}
    (hr : Resents U Y x i) (hs : Y i ⊆ I.graph.Eij i z) : x = z := by
  obtain ⟨g, hg⟩ := resented_nonempty U hY hr
  have h1 : g ∈ U.a i x := hY.2.2.2 x i hr ▸ hg
  exact Eij_eq_of_common (a_sub U i x h1) (hs hg)

/-! ## Choose -/

lemma choose_ge {Y : Alloc n m} {j : Fin n} {B B' : Finset (Fin m)} (hB : IsChoose U Y j B)
    (h : FreeCandidate U Y j B') : I.v j B' ≤ I.v j B :=
  (hB.1 ⟨B', h⟩).2 B' h

lemma choose_resent {Yc : Alloc n m} (hc : ∀ q, Yc q ⊆ I.graph.E q) {j t : Fin n}
    (hj : Yc j = ∅) {B : Finset (Fin m)} (hB : IsChoose U Yc j B)
    (hr : Resents U (Function.update Yc j B) j t) : ¬ Disjoint (U.a j t) (Yc t) := by
  intro hd
  have hfree : FreeCandidate U Yc j (U.a j t) := by
    refine ⟨⟨t, hr.1.symm, Or.inl rfl⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro g hg hga
    obtain ⟨q, hq⟩ := (mem_allocated).1 hga
    rcases holder hc (a_sub U j t hg) hq with rfl | rfl
    · rw [hj] at hq; simp at hq
    · exact Finset.disjoint_left.1 hd hg hq
  have := choose_ge U hB hfree
  have h2 := hr.2
  rw [Function.update_self] at h2
  linarith

lemma choose_exact {Yc : Alloc n m} {j : Fin n} {B : Finset (Fin m)} (hB : IsChoose U Yc j B)
    (hex : ∃ B', FreeCandidate U Yc j B') :
    HoldsExactlyOneUnit U (Function.update Yc j B) j := by
  obtain ⟨⟨j', hj', h⟩, -⟩ := (hB.1 hex).1
  exact ⟨j', hj', by rw [Function.update_self]; exact h⟩

lemma exists_choose (Y : Alloc n m) (j : Fin n) : ∃ B, IsChoose U Y j B := by
  by_cases hex : ∃ B', FreeCandidate U Y j B'
  · let S : Finset (Finset (Fin m)) :=
      ((Finset.univ.image fun k => U.a j k) ∪ (Finset.univ.image fun k => U.b k j)).filter
        fun B => FreeCandidate U Y j B
    have hS : ∀ B, B ∈ S ↔ FreeCandidate U Y j B := by
      intro B
      simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        obtain ⟨⟨k, -, hk⟩, -⟩ := h
        rcases hk with hk | hk
        · exact Or.inl ⟨k, hk.symm⟩
        · exact Or.inr ⟨k, hk.symm⟩
    obtain ⟨B0, hB0⟩ := hex
    obtain ⟨B, hBS, hmax⟩ := S.exists_max_image (fun B => I.v j B) ⟨B0, (hS B0).2 hB0⟩
    refine ⟨B, fun _ => ⟨(hS B).1 hBS, fun B' h => hmax B' ((hS B').2 h)⟩, fun h => ?_⟩
    exact absurd ⟨B0, hB0⟩ h
  · exact ⟨∅, fun h => absurd h hex, fun _ => rfl⟩

end PKG_S4
end EFXMultigraph

namespace EFXMultigraph
namespace PKG_S4

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

/-- A resent walk from a non-resented vertex in a basic allocation has distinct vertices. -/
lemma walk_inj {Y : Alloc n m} (hY : IsBasic U Y) (p : ℕ → Fin n) (k : ℕ)
    (h0 : ¬ IsResented U Y (p 0)) (harc : ∀ t, t + 1 < k → Resents U Y (p t) (p (t + 1))) :
    ∀ a b, a < b → b < k → p a ≠ p b := by
  intro a
  induction a with
  | zero =>
    intro b hab hbk heq
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    exact h0 ⟨p c, heq ▸ harc c hbk⟩
  | succ a ih =>
    intro b hab hbk heq
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have h1 := harc a (by omega)
    have h2 := harc c hbk
    rw [heq] at h1
    exact ih c (by omega) (by omega) (unique_resenter U hY h1 h2)

lemma path_inj {Y : Alloc n m} (hY : IsBasic U Y) {r : Fin n} {k : ℕ} {p : ℕ → Fin n}
    (hp : IsCriticalPath U Y r k p) : ∀ a b, a < b → b < k → p a ≠ p b :=
  walk_inj U hY p k (by rw [hp.2.1]; exact hp.2.2.1) hp.2.2.2.1

lemma foldl_eval (Y : Alloc n m) (p : ℕ → Fin n) (k : ℕ)
    (hinj : ∀ a b, a < b → b < k → p a ≠ p b) :
    ∀ s, s ≤ k - 1 →
      (∀ x, (∀ t < s, p t ≠ x) →
        ((List.range s).foldl (fun Z t => Function.update Z (p t) (U.a (p t) (p (t + 1)))) Y) x
          = Y x) ∧
      (∀ t < s,
        ((List.range s).foldl (fun Z t => Function.update Z (p t) (U.a (p t) (p (t + 1)))) Y)
          (p t) = U.a (p t) (p (t + 1))) := by
  intro s
  induction s with
  | zero => intro _; exact ⟨fun x _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | succ s ih =>
    intro hs
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨fun x hx => ?_, fun t ht => ?_⟩
    · rw [Function.update_of_ne (Ne.symm (hx s (Nat.lt_succ_self s)))]
      exact ih1 x (fun t ht => hx t (by omega))
    · by_cases hts : t = s
      · subst hts; exact Function.update_self _ _ _
      · rw [Function.update_of_ne (hinj t s (by omega) (by omega)), ih2 t (by omega)]

section Step

variable {Y : Alloc n m} (hY : IsBasic U Y) {r : Fin n} {k : ℕ} {p : ℕ → Fin n}
  (hp : IsCriticalPath U Y r k p)
include hY hp

lemma bta_last : breakTreeAssign U Y k p (p (k - 1)) = ∅ := Function.update_self _ _ _

lemma bta_path {t : ℕ} (ht : t + 1 < k) :
    breakTreeAssign U Y k p (p t) = U.a (p t) (p (t + 1)) := by
  unfold breakTreeAssign
  rw [Function.update_of_ne (path_inj U hY hp t (k - 1) (by omega) (by omega))]
  exact (foldl_eval U Y p k (path_inj U hY hp) (k - 1) le_rfl).2 t (by omega)

lemma bta_off {x : Fin n} (hx : ∀ t < k, p t ≠ x) : breakTreeAssign U Y k p x = Y x := by
  have hk := hp.1
  unfold breakTreeAssign
  rw [Function.update_of_ne (Ne.symm (hx (k - 1) (by omega)))]
  exact (foldl_eval U Y p k (path_inj U hY hp) (k - 1) le_rfl).1 x
    (fun t ht => hx t (by omega))

lemma post_last (B : Finset (Fin m)) :
    Function.update (breakTreeAssign U Y k p) (p (k - 1)) B (p (k - 1)) = B :=
  Function.update_self _ _ _

lemma post_path (B : Finset (Fin m)) {t : ℕ} (ht : t + 1 < k) :
    Function.update (breakTreeAssign U Y k p) (p (k - 1)) B (p t) = U.a (p t) (p (t + 1)) := by
  rw [Function.update_of_ne (path_inj U hY hp t (k - 1) (by omega) (by omega))]
  exact bta_path U hY hp ht

lemma post_off (B : Finset (Fin m)) {x : Fin n} (hx : ∀ t < k, p t ≠ x) :
    Function.update (breakTreeAssign U Y k p) (p (k - 1)) B x = Y x := by
  have hk := hp.1
  rw [Function.update_of_ne (Ne.symm (hx (k - 1) (by omega)))]
  exact bta_off U hY hp hx

lemma post_ne (B : Finset (Fin m)) {x : Fin n} (hx : x ≠ p (k - 1)) :
    Function.update (breakTreeAssign U Y k p) (p (k - 1)) B x = breakTreeAssign U Y k p x :=
  Function.update_of_ne hx _ _

/-- Trichotomy for a vertex relative to the path. -/
lemma path_cases (x : Fin n) :
    x = p (k - 1) ∨ (∃ t, t + 1 < k ∧ x = p t) ∨ (∀ t < k, p t ≠ x) := by
  by_cases h : ∃ t < k, p t = x
  · obtain ⟨t, htk, rfl⟩ := h
    by_cases ht : t + 1 < k
    · exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
    · left; congr 1; omega
  · push Not at h
    exact Or.inr (Or.inr h)

lemma bta_E (q : Fin n) : breakTreeAssign U Y k p q ⊆ I.graph.E q := by
  rcases path_cases U hY hp q with rfl | ⟨t, ht, rfl⟩ | h
  · rw [bta_last U hY hp]; exact Finset.empty_subset _
  · rw [bta_path U hY hp ht]; exact (a_sub U _ _).trans (Eij_sub_E _ _ _)
  · rw [bta_off U hY hp h]; exact hY.1.2 q

lemma free_exists : ∃ B', FreeCandidate U (breakTreeAssign U Y k p) (p (k - 1)) B' := by
  have hk := hp.1
  have hne : p (k - 2) ≠ p (k - 1) := path_inj U hY hp (k - 2) (k - 1) (by omega) (by omega)
  refine ⟨U.b (p (k - 2)) (p (k - 1)), ⟨p (k - 2), hne, Or.inr rfl⟩, ?_⟩
  rw [Finset.disjoint_left]
  intro g hg hga
  obtain ⟨q, hq⟩ := (mem_allocated).1 hga
  rcases holder (bta_E U hY hp) (b_sub U _ _ hg) hq with rfl | rfl
  · rw [bta_path U hY hp (show k - 2 + 1 < k by omega),
      show k - 2 + 1 = k - 1 by omega] at hq
    exact Finset.disjoint_left.1 (U.disjoint _ _) hq hg
  · rw [bta_last U hY hp] at hq; simp at hq

lemma post_exact_path {B : Finset (Fin m)}
    (hB : IsChoose U (breakTreeAssign U Y k p) (p (k - 1)) B) {t : ℕ} (ht : t < k) :
    HoldsExactlyOneUnit U (Function.update (breakTreeAssign U Y k p) (p (k - 1)) B) (p t) := by
  by_cases h : t + 1 < k
  · refine ⟨p (t + 1), path_inj U hY hp t (t + 1) (by omega) h |>.symm, Or.inl ?_⟩
    exact post_path U hY hp B h
  · have : t = k - 1 := by omega
    subst this
    exact choose_exact U hB (free_exists U hY hp)

lemma post_exact {B : Finset (Fin m)}
    (hB : IsChoose U (breakTreeAssign U Y k p) (p (k - 1)) B) {x : Fin n}
    (hx : HoldsExactlyOneUnit U Y x) :
    HoldsExactlyOneUnit U (Function.update (breakTreeAssign U Y k p) (p (k - 1)) B) x := by
  rcases path_cases U hY hp x with rfl | ⟨t, ht, rfl⟩ | h
  · exact post_exact_path U hY hp hB (by have := hp.1; omega)
  · exact post_exact_path U hY hp hB (by omega)
  · unfold HoldsExactlyOneUnit; rw [post_off U hY hp B h]; exact hx

lemma post_atmost {B : Finset (Fin m)}
    (hB : IsChoose U (breakTreeAssign U Y k p) (p (k - 1)) B) {x : Fin n}
    (hx : HoldsAtMostOneUnit U Y x) :
    HoldsAtMostOneUnit U (Function.update (breakTreeAssign U Y k p) (p (k - 1)) B) x := by
  rcases path_cases U hY hp x with rfl | ⟨t, ht, rfl⟩ | h
  · exact Or.inr (post_exact_path U hY hp hB (by have := hp.1; omega))
  · exact Or.inr (post_exact_path U hY hp hB (by omega))
  · unfold HoldsAtMostOneUnit HoldsExactlyOneUnit; rw [post_off U hY hp B h]; exact hx

/-- The new root resents `t` only if `a_{j,t}` meets the bundle of `t`. -/
lemma post_last_resent {B : Finset (Fin m)}
    (hB : IsChoose U (breakTreeAssign U Y k p) (p (k - 1)) B) {t : Fin n}
    (hr : Resents U (Function.update (breakTreeAssign U Y k p) (p (k - 1)) B) (p (k - 1)) t) :
    ¬ Disjoint (U.a (p (k - 1)) t)
      (Function.update (breakTreeAssign U Y k p) (p (k - 1)) B t) := by
  rw [post_ne U hY hp B (Ne.symm hr.1)]
  exact choose_resent U (bta_E U hY hp) (bta_last U hY hp) hB hr

/-- If the new root resents `t` and `t` holds at most one unit bundle, it holds `a_{t,j}`. -/
lemma post_last_resent_unit {B : Finset (Fin m)}
    (hB : IsChoose U (breakTreeAssign U Y k p) (p (k - 1)) B) {t : Fin n}
    (hr : Resents U (Function.update (breakTreeAssign U Y k p) (p (k - 1)) B) (p (k - 1)) t)
    (hu : HoldsAtMostOneUnit U (Function.update (breakTreeAssign U Y k p) (p (k - 1)) B) t) :
    Function.update (breakTreeAssign U Y k p) (p (k - 1)) B t = U.a t (p (k - 1)) := by
  have hnd := post_last_resent U hY hp hB hr
  obtain ⟨g, hga, hgt⟩ := Finset.not_disjoint_iff.1 hnd
  have hgE : g ∈ I.graph.Eij t (p (k - 1)) := by
    rw [Eij_comm]; exact a_sub U _ _ hga
  rcases hu with h | ⟨y, hy, h | h⟩
  · rw [h] at hgt; simp at hgt
  · rw [h] at hgt ⊢
    have := Eij_eq_of_common (a_sub U t y hgt) hgE
    rw [this]
  · rw [h] at hgt
    have hyE : g ∈ I.graph.Eij t y := by rw [Eij_comm]; exact b_sub U y t hgt
    have := Eij_eq_of_common hyE hgE
    subst this
    exact absurd hga (Finset.disjoint_left.1 (U.disjoint _ _).symm hgt)

end Step

end PKG_S4
end EFXMultigraph

namespace EFXMultigraph
namespace PKG_S4

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

lemma best_child (Y : Alloc n m) (x : Fin n) (h : ∃ y, Resents U Y x y) :
    ∃ y, Resents U Y x y ∧ ∀ c, Resents U Y x c → I.v x (U.a x c) ≤ I.v x (U.a x y) := by
  obtain ⟨y0, hy0⟩ := h
  obtain ⟨y, hy, hmax⟩ := (Finset.univ.filter fun c => Resents U Y x c).exists_max_image
    (fun c => I.v x (U.a x c)) ⟨y0, by simpa using hy0⟩
  refine ⟨y, by simpa using hy, fun c hc => hmax c (by simpa using hc)⟩

lemma nonleaf_child {Y : Alloc n m} {r : Fin n} (hH : TreeHeightGtOne U Y r) :
    ∃ c, Resents U Y r c ∧ ¬ IsLeafAgent U Y c := by
  obtain ⟨x, y, z, hx, hxy, hyz⟩ := hH
  rcases Relation.ReflTransGen.cases_head hx with rfl | ⟨c, hrc, hcx⟩
  · exact ⟨y, hxy, fun h => h z hyz⟩
  · refine ⟨c, hrc, fun h => ?_⟩
    rcases Relation.ReflTransGen.cases_head hcx with rfl | ⟨d, hcd, -⟩
    · exact h y hxy
    · exact h d hcd

/-- **Progress.** In a basic allocation, the tree of a non-resented root of height more than one
admits a BreakTree step. -/
theorem progress {Y : Alloc n m} (hY : IsBasic U Y) {r : Fin n} (hr : ¬ IsResented U Y r)
    (hH : TreeHeightGtOne U Y r) : ∃ Y' j, BreakTreeStep U Y r Y' j := by
  obtain ⟨c0, hc0⟩ := nonleaf_child U hH
  obtain ⟨c, hcS, hcmax⟩ := (Finset.univ.filter fun c =>
      Resents U Y r c ∧ ¬ IsLeafAgent U Y c).exists_max_image
    (fun c => I.v r (U.a r c)) ⟨c0, by simpa using hc0⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcS hcmax
  let nx : Fin n → Fin n := fun x =>
    if h : ∃ y, Resents U Y x y then Classical.choose (best_child U Y x h) else x
  have hnx : ∀ x, ¬ IsLeafAgent U Y x → Resents U Y x (nx x) ∧
      ∀ c, Resents U Y x c → I.v x (U.a x c) ≤ I.v x (U.a x (nx x)) := by
    intro x hx
    have h : ∃ y, Resents U Y x y := by
      by_contra h'; push Not at h'; exact hx h'
    simp only [nx, dif_pos h]
    exact Classical.choose_spec (best_child U Y x h)
  let p : ℕ → Fin n := fun t => if t = 0 then r else nx^[t - 1] c
  have hp0 : p 0 = r := rfl
  have hp1 : p 1 = c := rfl
  have hpS : ∀ t, 1 ≤ t → p (t + 1) = nx (p t) := by
    intro t ht
    simp only [p, if_neg (show t + 1 ≠ 0 by omega), if_neg (show t ≠ 0 by omega)]
    rw [show t + 1 - 1 = (t - 1) + 1 by omega, Function.iterate_succ_apply']
  have hex : ∃ t, 1 ≤ t ∧ IsLeafAgent U Y (p t) := by
    by_contra hne
    push Not at hne
    have harc : ∀ t, Resents U Y (p t) (p (t + 1)) := by
      intro t
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact hcS.1
      · rw [hpS t ht]; exact (hnx _ (hne t ht)).1
    have hinj := walk_inj U hY p (n + 1) hr (fun t _ => harc t)
    have : Function.Injective (fun i : Fin (n + 1) => p i) := by
      intro a b hab
      by_contra hne'
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with h | h
      · exact hinj a b h b.2 hab
      · exact hinj b a h a.2 hab.symm
    have := Fintype.card_le_of_injective _ this
    simp at this
  classical
  let ts := Nat.find hex
  have hts : 1 ≤ ts ∧ IsLeafAgent U Y (p ts) := Nat.find_spec hex
  have hmin : ∀ t, t < ts → ¬ (1 ≤ t ∧ IsLeafAgent U Y (p t)) := fun t ht => Nat.find_min hex ht
  have hts2 : 2 ≤ ts := by
    by_contra h
    have : ts = 1 := by omega
    rw [this] at hts; exact hcS.2 hts.2
  have hnl : ∀ t, 1 ≤ t → t < ts → ¬ IsLeafAgent U Y (p t) :=
    fun t h1 h2 hl => hmin t h2 ⟨h1, hl⟩
  have hcrit : IsCriticalPath U Y r (ts + 1) p := by
    refine ⟨by omega, hp0, hr, ?_, hcS.2, ?_, ?_, ?_⟩
    · intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · exact hcS.1
      · rw [hpS t ht0]; exact (hnx _ (hnl t ht0 (by omega))).1
    · intro c' h1 h2; exact hcmax c' ⟨h1, h2⟩
    · intro t ht1 ht2 c' hc'
      rw [hpS t ht1]; exact (hnx _ (hnl t ht1 (by omega))).2 c' hc'
    · simpa using hts.2
  obtain ⟨B, hB⟩ := exists_choose U (breakTreeAssign U Y (ts + 1) p) (p (ts + 1 - 1))
  exact ⟨_, _, ts + 1, p, hcrit, B, hB, rfl, rfl⟩

/-- Generic driver for Reduce Trees: an invariant with progress, preservation and a bound
yields the bound for every prefix, the invariant at the end of every prefix, and a complete
run. -/
theorem run_of_inv {X : Alloc n m} {r : Fin n} (P : Alloc n m → Fin n → ℕ → Prop)
    (hinit : P X r 0)
    (hprog : ∀ Y j s, P Y j s → TreeHeightGtOne U Y j → ∃ Y' j', BreakTreeStep U Y j Y' j')
    (hstep : ∀ Y j s Y' j', P Y j s → TreeHeightGtOne U Y j → BreakTreeStep U Y j Y' j' →
      P Y' j' (s + 1))
    (hbound : ∀ Y j s, P Y j s → s < n) :
    (∀ len Xs roots, ReduceTreesPrefix U X r len Xs roots → P (Xs len) (roots len) len) ∧
    (∃ X' len, ReduceTreesRun U X r X' len) := by
  have part1 : ∀ len Xs roots, ReduceTreesPrefix U X r len Xs roots →
      P (Xs len) (roots len) len := by
    intro len
    induction len with
    | zero => intro Xs roots h; rw [h.1, h.2.1]; exact hinit
    | succ l ih =>
      intro Xs roots h
      have h' : ReduceTreesPrefix U X r l Xs roots :=
        ⟨h.1, h.2.1, fun s hs => h.2.2 s (by omega)⟩
      obtain ⟨hH, hS⟩ := h.2.2 l (Nat.lt_succ_self l)
      exact hstep _ _ _ _ _ (ih Xs roots h') hH hS
  refine ⟨part1, ?_⟩
  let F : Alloc n m × Fin n → Alloc n m × Fin n := fun st =>
    if h : TreeHeightGtOne U st.1 st.2 ∧ ∃ Y' j', BreakTreeStep U st.1 st.2 Y' j' then
      (Classical.choose h.2, Classical.choose (Classical.choose_spec h.2)) else st
  let seq : ℕ → Alloc n m × Fin n := fun s => F^[s] (X, r)
  have hseq : ∀ s, seq (s + 1) = F (seq s) := fun s => Function.iterate_succ_apply' F s (X, r)
  have hpre : ∀ s, (∀ t < s, TreeHeightGtOne U (seq t).1 (seq t).2) →
      ReduceTreesPrefix U X r s (fun t => (seq t).1) (fun t => (seq t).2) := by
    intro s
    induction s with
    | zero => intro _; exact ⟨rfl, rfl, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
    | succ s ih =>
      intro hall
      have hp := ih (fun t ht => hall t (by omega))
      refine ⟨rfl, rfl, fun t ht => ?_⟩
      by_cases hts : t < s
      · exact hp.2.2 t hts
      · have : t = s := by omega
        subst this
        have hH := hall t (Nat.lt_succ_self t)
        refine ⟨hH, ?_⟩
        have hP := part1 t _ _ hp
        have hpr := hprog _ _ _ hP hH
        have hcond : TreeHeightGtOne U (seq t).1 (seq t).2 ∧
            ∃ Y' j', BreakTreeStep U (seq t).1 (seq t).2 Y' j' := ⟨hH, hpr⟩
        show BreakTreeStep U (seq t).1 (seq t).2 (seq (t + 1)).1 (seq (t + 1)).2
        rw [hseq t]
        simp only [F, dif_pos hcond]
        exact Classical.choose_spec (Classical.choose_spec hcond.2)
  have hexs : ∃ s, ¬ TreeHeightGtOne U (seq s).1 (seq s).2 := by
    by_contra h
    push Not at h
    have := hbound _ _ _ (part1 n _ _ (hpre n (fun t _ => h t)))
    omega
  classical
  refine ⟨(seq (Nat.find hexs)).1, Nat.find hexs, fun t => (seq t).1, fun t => (seq t).2,
    hpre _ (fun t ht => ?_), Nat.find_spec hexs, rfl⟩
  have := Nat.find_min hexs ht
  push Not at this
  exact this

end PKG_S4
end EFXMultigraph

namespace EFXMultigraph
namespace PKG_S4

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

/-- The allocation after a BreakTree step along `p` with `Choose` value `B`. -/
abbrev post (Y : Alloc n m) (k : ℕ) (p : ℕ → Fin n) (B : Finset (Fin m)) : Alloc n m :=
  Function.update (breakTreeAssign U Y k p) (p (k - 1)) B


lemma postOff {Y : Alloc n m} (hY : IsBasic U Y) {r : Fin n} {k : ℕ} {p : ℕ → Fin n}
    (hp : IsCriticalPath U Y r k p) (B : Finset (Fin m)) {x : Fin n} (hx : ∀ t < k, p t ≠ x) :
    post U Y k p B x = Y x := post_off U hY hp B hx

lemma postPath {Y : Alloc n m} (hY : IsBasic U Y) {r : Fin n} {k : ℕ} {p : ℕ → Fin n}
    (hp : IsCriticalPath U Y r k p) (B : Finset (Fin m)) {t : ℕ} (ht : t + 1 < k) :
    post U Y k p B (p t) = U.a (p t) (p (t + 1)) := post_path U hY hp B ht

lemma postLast {Y : Alloc n m} {k : ℕ} {p : ℕ → Fin n} {B : Finset (Fin m)} :
    post U Y k p B (p (k - 1)) = B := Function.update_self _ _ _

/-- The frozen-set invariant of the proof of Lemma 4.3 (Appendix B), with frozen set `F`
(the paper's `U`) and distinguished frozen agent `pF` (the paper's `p`). -/
structure InvAt (X0 : Alloc n m) (H F0 : Finset (Fin n)) (p0 h0 : Fin n)
    (Y : Alloc n m) (j : Fin n) (s : ℕ) (F : Finset (Fin n)) (pF : Fin n) : Prop where
  basic : IsBasic U Y
  root_nr : ¬ IsResented U Y j
  F0F : F0 ⊆ F
  HF0 : H ⊆ F0
  jF : j ∉ F
  card : s ≤ F.card
  arcs : ∀ x y, Resents U Y x y → y ∈ F → x ∈ F ∨ (x = j ∧ y = pF)
  pFleaf : pF ∈ F → (∀ y, ¬ Resents U Y pF y) ∧ Y pF ⊆ I.graph.Eij pF j
  frozen : ∀ q ∈ F, q ≠ pF → q ∈ H.erase p0 ∨ ∃ z ∈ F, Y q ⊆ I.graph.Eij q z
  fixed : ∀ q ∈ F0, Y q = X0 q
  unit : ∀ x, x ∉ H → HoldsAtMostOneUnit U Y x
  h0pos : h0 = j ∨ h0 ∈ F
  h0nr : ¬ IsResented U Y h0
  nr : ∀ q ∈ F0, ¬ IsResented U X0 q → ¬ IsResented U Y q

/-- The static hypothesis (1) of Lemma 4.3 (generalized form). -/
def StaticH (X0 : Alloc n m) (H : Finset (Fin n)) (p0 : Fin n) : Prop :=
  ∀ r, r ∉ H → (H.erase p0).Nonempty → ∃ i ∈ H.erase p0,
    (∀ l ∈ H.erase p0, I.v r (U.a r l) ≤ I.v r (U.a r i)) ∧
    (Disjoint (X0 i) (U.a i r) ∨ Disjoint (X0 i) (U.a r i))

lemma inv_bound {X0 : Alloc n m} {H F0 : Finset (Fin n)} {p0 h0 : Fin n} {Y : Alloc n m}
    {j : Fin n} {s : ℕ} {F : Finset (Fin n)} {pF : Fin n}
    (h : InvAt U X0 H F0 p0 h0 Y j s F pF) : s < n := by
  have h1 : F ⊆ Finset.univ.erase j := fun q hq =>
    Finset.mem_erase.2 ⟨fun e => h.jF (e ▸ hq), Finset.mem_univ _⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  have := h.card
  have : 0 < n := Fin.pos j
  omega

section StepInv

variable (hI : I.Cancelable) {X0 : Alloc n m} {H F0 : Finset (Fin n)} {p0 h0 : Fin n}
  (hS : StaticH U X0 H p0)
  {Y : Alloc n m} {j : Fin n} {s : ℕ} {F : Finset (Fin n)} {pF : Fin n}
  (hinv : InvAt U X0 H F0 p0 h0 Y j s F pF) (hH : TreeHeightGtOne U Y j)
  {k : ℕ} {p : ℕ → Fin n} (hp : IsCriticalPath U Y j k p)
  {B : Finset (Fin m)} (hB : IsChoose U (breakTreeAssign U Y k p) (p (k - 1)) B)

include hinv hp in
lemma path_avoid : ∀ t < k, p t ∉ F := by
  intro t
  induction t with
  | zero => intro _; rw [hp.2.1]; exact hinv.jF
  | succ t ih =>
    intro ht hF
    have harc := hp.2.2.2.1 t ht
    rcases hinv.arcs _ _ harc hF with h | ⟨h1, h2⟩
    · exact ih (by omega) h
    · have ht0 : t = 0 := by
        by_contra hne
        exact path_inj U hinv.basic hp 0 t (by omega) (by omega) (by rw [hp.2.1, h1])
      subst ht0
      rw [h2] at hF
      exact hp.2.2.2.2.1 (fun y hy => ((hinv.pFleaf hF).1 y) (h2 ▸ hy))

include hI hinv hH hp hB in
lemma facts42 :
    (IsOrientation I.graph (post U Y k p B) ∧ IsUnitary U (post U Y k p B)) ∧
    (∀ t, 1 ≤ t → t ≤ k - 2 → ∀ y, ¬ Resents U (post U Y k p B) (p t) y) ∧
    (∀ t, (t ≤ k - 3 ∨ t = k - 1) → ¬ IsResented U (post U Y k p B) (p t)) ∧
    (∀ x, x ≠ p (k - 1) → ∀ y, ¬ Resents U Y x y → ¬ Resents U (post U Y k p B) x y) ∧
    ResentForest U (post U Y k p B) :=
  lemma_4_2 I hI U Y hinv.basic j hinv.root_nr hH k p hp B hB _ rfl

include hI hinv hH hp hB in
lemma old_arc {x t : Fin n} (hx : x ≠ p (k - 1)) (hr : Resents U (post U Y k p B) x t) :
    Resents U Y x t := by
  by_contra h
  exact (facts42 U hI hinv hH hp hB).2.2.2.1 x hx t h hr

include hI hinv hH hp hB in
lemma old_arc_basic {x t : Fin n} (hx : x ≠ p (k - 1)) (hr : Resents U (post U Y k p B) x t) :
    post U Y k p B t = U.a t x := by
  have hY := hinv.basic
  have hk := hp.1
  have h42 := facts42 U hI hinv hH hp hB
  have hrY := old_arc U hI hinv hH hp hB hx hr
  rcases path_cases U hY hp t with rfl | ⟨u, hu, rfl⟩ | hoff
  · exact absurd ⟨x, hr⟩ (h42.2.2.1 (k - 1) (Or.inr rfl))
  · by_cases hu2 : u ≤ k - 3
    · exact absurd ⟨x, hr⟩ (h42.2.2.1 u (Or.inl hu2))
    · have hu' : u = k - 2 := by omega
      subst hu'
      have h1 := hp.2.2.2.1 (k - 3) (by omega)
      rw [show k - 3 + 1 = k - 2 by omega] at h1
      have hxe := unique_resenter U hY hrY h1
      subst hxe
      have : post U Y k p B (p (k - 3)) = U.a (p (k - 3)) (p (k - 2)) := by
        have := postPath U hY hp B (t := k - 3) (by omega)
        rwa [show k - 3 + 1 = k - 2 by omega] at this
      exact absurd hr (notResents_of_sub U (by rw [this]))
  · rw [postOff U hY hp B hoff]; exact hY.2.2.2 x t hrY

include hS hinv hH hp hB in
lemma last_arc {t : Fin n} (hr : Resents U (post U Y k p B) (p (k - 1)) t) :
    t = p (k - 2) ∨ (t ∉ F ∧ (∀ u < k, p u ≠ t) ∧ post U Y k p B t = U.a t (p (k - 1))) := by
  have hY := hinv.basic
  have hk := hp.1
  have havoid := path_avoid U hinv hp
  have hikF : p (k - 1) ∉ F := havoid (k - 1) (by omega)
  -- the key: `a_{ik,t}` meets the bundle of `t`
  have hnd : ¬ Disjoint (U.a (p (k - 1)) t) (post U Y k p B t) :=
    post_last_resent U hY hp hB hr
  rcases path_cases U hY hp t with h | ⟨u, hu, rfl⟩ | hoff
  · exact absurd h.symm hr.1
  · by_cases hu2 : u = k - 2
    · left; rw [hu2]
    · exfalso
      -- p u for u ≤ k-3 has bundle a_{p u, p (u+1)}, inside E_{p u, p (u+1)}
      rw [postPath U hY hp B hu] at hnd
      obtain ⟨g, hg1, hg2⟩ := Finset.not_disjoint_iff.1 hnd
      have e1 : g ∈ I.graph.Eij (p u) (p (k - 1)) := by rw [Eij_comm]; exact a_sub U _ _ hg1
      have := Eij_eq_of_common (a_sub U _ _ hg2) e1
      exact path_inj U hY hp (u + 1) (k - 1) (by omega) (by omega) this
  · rw [postOff U hY hp B hoff] at hnd
    obtain ⟨g, hg1, hg2⟩ := Finset.not_disjoint_iff.1 hnd
    have e1 : g ∈ I.graph.Eij t (p (k - 1)) := by rw [Eij_comm]; exact a_sub U _ _ hg1
    by_cases htF : t ∈ F
    · exfalso
      by_cases htp : t = pF
      · subst htp
        have := Eij_eq_of_common ((hinv.pFleaf htF).2 hg2) e1
        rw [← hp.2.1] at this
        exact path_inj U hY hp 0 (k - 1) (by omega) (by omega) this
      · rcases hinv.frozen t htF htp with htH | ⟨z, hz, hsub⟩
        · have hikH : p (k - 1) ∉ H := fun h =>
            hikF (hinv.F0F (hinv.HF0 h))
          obtain ⟨i, hi, hmax, hdisj⟩ := hS (p (k - 1)) hikH ⟨t, htH⟩
          have hiH : i ∈ H := Finset.mem_of_mem_erase hi
          have hiF : i ∈ F := hinv.F0F (hinv.HF0 hiH)
          have hioff : ∀ u < k, p u ≠ i := fun u hu e => havoid u hu (e ▸ hiF)
          have hine : i ≠ p (k - 1) := fun e => hikF (e ▸ hiF)
          have hYi : Y i = X0 i := hinv.fixed i (hinv.HF0 hiH)
          have hfree : FreeCandidate U (breakTreeAssign U Y k p) (p (k - 1))
              (U.a (p (k - 1)) i) := by
            refine ⟨⟨i, hine, Or.inl rfl⟩, ?_⟩
            rw [Finset.disjoint_left]
            intro g' hg' hga
            obtain ⟨q, hq⟩ := (mem_allocated).1 hga
            rcases holder (bta_E U hY hp) (a_sub U _ _ hg') hq with rfl | rfl
            · rw [bta_last U hY hp] at hq; simp at hq
            · rw [bta_off U hY hp hioff, hYi] at hq
              rcases hdisj with hd | hd
              · have hgE : g' ∈ I.graph.Eij q (p (k - 1)) := by
                  rw [Eij_comm]; exact a_sub U _ _ hg'
                have hmem : g' ∈ Y q ∩ I.graph.Eij q (p (k - 1)) :=
                  Finset.mem_inter.2 ⟨hYi ▸ hq, hgE⟩
                rcases (hY.2.1 q).1 (p (k - 1)) hine.symm with h | h | h
                · rw [h] at hmem; exact Finset.disjoint_left.1 hd hq hmem
                · rw [h] at hmem
                  exact Finset.disjoint_left.1 (U.disjoint _ _) hg' hmem
                · rw [h] at hmem; simp at hmem
              · exact Finset.disjoint_left.1 hd hq hg'
          have h1 := choose_ge U hB hfree
          have h2 := hmax t htH
          have h3 := hr.2
          rw [postLast] at h3
          linarith
        · have := Eij_eq_of_common (hsub hg2) e1
          exact hikF (this ▸ hz)
    · right
      refine ⟨htF, hoff, ?_⟩
      have htH : t ∉ H := fun h => htF (hinv.F0F (hinv.HF0 h))
      have hu : HoldsAtMostOneUnit U (post U Y k p B) t :=
        post_atmost U hY hp hB (hinv.unit t htH)
      exact post_last_resent_unit U hY hp hB hr hu

include hI hS hinv hH hp hB in
theorem inv_step :
    InvAt U X0 H F0 p0 h0 (post U Y k p B) (p (k - 1)) (s + 1)
      (F ∪ (Finset.range (k - 1)).image p) (p (k - 2)) := by
  have hY := hinv.basic
  have hk := hp.1
  have havoid := path_avoid U hinv hp
  have h42 := facts42 U hI hinv hH hp hB
  have hinj := path_inj U hY hp
  have memF' : ∀ q, q ∈ F ∪ (Finset.range (k - 1)).image p ↔
      q ∈ F ∨ ∃ u, u < k - 1 ∧ p u = q := by
    intro q; simp [Finset.mem_union, Finset.mem_image]
  have hlast := fun t hr => last_arc U hS hinv hH hp hB (t := t) hr
  have hold := fun x t hx hr => old_arc U hI hinv hH hp hB (x := x) (t := t) hx hr
  have hj0 : p 0 = j := hp.2.1
  have hikF' : p (k - 1) ∉ F ∪ (Finset.range (k - 1)).image p := by
    rw [memF']
    rintro (h | ⟨u, hu, e⟩)
    · exact havoid (k - 1) (by omega) h
    · exact hinj u (k - 1) hu (by omega) e
  -- arcs into frozen agents of the new state
  have hnrF : ∀ q ∈ F, ¬ IsResented U Y q → ¬ IsResented U (post U Y k p B) q := by
    rintro q hqF hq ⟨x, hx⟩
    by_cases hxe : x = p (k - 1)
    · subst hxe
      rcases hlast q hx with h | ⟨h, -⟩
      · exact havoid (k - 2) (by omega) (h ▸ hqF)
      · exact h hqF
    · exact hq ⟨x, hold x q hxe hx⟩
  refine
    { basic := ⟨h42.1.1, h42.1.2, h42.2.2.2.2, ?_⟩
      root_nr := h42.2.2.1 (k - 1) (Or.inr rfl)
      F0F := hinv.F0F.trans Finset.subset_union_left
      HF0 := hinv.HF0
      jF := hikF'
      card := ?_
      arcs := ?_
      pFleaf := ?_
      frozen := ?_
      fixed := ?_
      unit := ?_
      h0pos := ?_
      h0nr := ?_
      nr := ?_ }
  · -- basic arc property
    intro x t hr
    by_cases hxe : x = p (k - 1)
    · subst hxe
      rcases hlast t hr with h | ⟨-, -, h⟩
      · subst h
        have := postPath U hY hp B (t := k - 2) (by omega)
        rwa [show k - 2 + 1 = k - 1 by omega] at this
      · exact h
    · exact old_arc_basic U hI hinv hH hp hB hxe hr
  · -- card
    have hjnot : j ∉ F := hinv.jF
    have hsub : insert j F ⊆ F ∪ (Finset.range (k - 1)).image p := by
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | h
      · exact (memF' _).2 (Or.inr ⟨0, by omega, hj0⟩)
      · exact Finset.mem_union_left _ h
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hjnot] at this
    have := hinv.card
    omega
  · -- arcs
    intro x y hr hy
    by_cases hxe : x = p (k - 1)
    · subst hxe
      rcases hlast y hr with h | ⟨hyF, hoff, -⟩
      · exact Or.inr ⟨rfl, h⟩
      · exfalso
        rcases (memF' y).1 hy with h | ⟨u, hu, e⟩
        · exact hyF h
        · exact hoff u (by omega) e
    · left
      have hrY := hold x y hxe hr
      rcases (memF' y).1 hy with hyF | ⟨u, hu, rfl⟩
      · rcases hinv.arcs x y hrY hyF with h | ⟨h, -⟩
        · exact Finset.mem_union_left _ h
        · exact (memF' x).2 (Or.inr ⟨0, by omega, hj0.trans h.symm⟩)
      · by_cases hu2 : u ≤ k - 3
        · exact absurd ⟨x, hr⟩ (h42.2.2.1 u (Or.inl hu2))
        · have hu' : u = k - 2 := by omega
          subst hu'
          have h1 := hp.2.2.2.1 (k - 3) (by omega)
          rw [show k - 3 + 1 = k - 2 by omega] at h1
          have := unique_resenter U hY hrY h1
          exact (memF' x).2 (Or.inr ⟨k - 3, by omega, this.symm⟩)
  · -- pFleaf
    intro _
    refine ⟨fun y => h42.2.1 (k - 2) (by omega) le_rfl y, ?_⟩
    have := postPath U hY hp B (t := k - 2) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rw [this]; exact a_sub U _ _
  · -- frozen
    intro q hq hqne
    rcases path_cases U hY hp q with rfl | ⟨u, hu, rfl⟩ | hoff
    · exact absurd hq hikF'
    · right
      have hu2 : u + 1 < k - 1 := by
        by_contra h
        exact hqne (by rw [show u = k - 2 by omega])
      refine ⟨p (u + 1), (memF' _).2 (Or.inr ⟨u + 1, hu2, rfl⟩), ?_⟩
      rw [postPath U hY hp B hu]; exact a_sub U _ _
    · have hqF : q ∈ F := by
        rcases (memF' q).1 hq with h | ⟨u, hu, e⟩
        · exact h
        · exact absurd e (hoff u (by omega))
      rw [postOff U hY hp B hoff]
      by_cases hqp : q = pF
      · subst hqp
        right
        exact ⟨j, (memF' j).2 (Or.inr ⟨0, by omega, hj0⟩), (hinv.pFleaf hqF).2⟩
      · rcases hinv.frozen q hqF hqp with h | ⟨z, hz, hsub⟩
        · exact Or.inl h
        · exact Or.inr ⟨z, Finset.mem_union_left _ hz, hsub⟩
  · -- fixed
    intro q hq
    have hqF := hinv.F0F hq
    rw [postOff U hY hp B (fun u hu e => havoid u hu (e ▸ hqF))]
    exact hinv.fixed q hq
  · intro x hx; exact post_atmost U hY hp hB (hinv.unit x hx)
  · right
    rcases hinv.h0pos with h | h
    · exact (memF' h0).2 (Or.inr ⟨0, by omega, hj0.trans h.symm⟩)
    · exact Finset.mem_union_left _ h
  · rcases hinv.h0pos with h | h
    · rw [h, ← hj0]; exact h42.2.2.1 0 (Or.inl (by omega))
    · exact hnrF h0 h hinv.h0nr
  · intro q hq hX
    exact hnrF q (hinv.F0F hq) (hinv.nr q hq hX)

end StepInv

end PKG_S4
end EFXMultigraph

namespace EFXMultigraph
namespace PKG_S4

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

theorem inv_init43 {X : Alloc n m} (hX : IsBasic U X) {H F0 : Finset (Fin n)} {h0 p0 : Fin n}
    (hHF0 : H ⊆ F0) (hh0 : h0 ∉ F0) (hp0 : p0 ∈ H) (hS : StaticH U X H p0)
    (h2 : (∀ y, ¬ Resents U X p0 y) ∧ X p0 ⊆ I.graph.Eij p0 h0)
    (h3 : ¬ IsResented U X h0)
    (hG : ∀ q ∈ F0, q ∉ H → ∃ z ∈ H, X q ⊆ I.graph.Eij q z)
    (hunit : ∀ x, x ∉ H → HoldsAtMostOneUnit U X x) :
    InvAt U X H F0 p0 h0 X h0 0 F0 p0 where
  basic := hX
  root_nr := h3
  F0F := subset_refl _
  HF0 := hHF0
  jF := hh0
  card := Nat.zero_le _
  arcs := by
    intro x y hr hy
    by_cases hx : x ∈ F0
    · exact Or.inl hx
    · right
      by_cases hyp : y = p0
      · subst hyp
        exact ⟨resenter_of_sub U hX hr h2.2, rfl⟩
      · exfalso
        by_cases hyH : y ∈ H
        · have hxH : x ∉ H := fun h => hx (hHF0 h)
          obtain ⟨i, hi, hmax, hdisj⟩ := hS x hxH ⟨y, Finset.mem_erase.2 ⟨hyp, hyH⟩⟩
          have hxi : x ≠ i := fun e => hxH (e ▸ Finset.mem_of_mem_erase hi)
          have hnr : ¬ Resents U X x i := fun h => resent_not_disj U hX h hdisj
          have h1 := le_of_notResents U hxi hnr
          have h2' := hmax y (Finset.mem_erase.2 ⟨hyp, hyH⟩)
          exact notResents_of_le U (le_trans h2' h1) hr
        · obtain ⟨z, hz, hsub⟩ := hG y hy hyH
          have := resenter_of_sub U hX hr hsub
          exact hx (this ▸ hHF0 hz)
  pFleaf := fun _ => h2
  frozen := by
    intro q hq hqp
    by_cases hqH : q ∈ H
    · exact Or.inl (Finset.mem_erase.2 ⟨hqp, hqH⟩)
    · obtain ⟨z, hz, hsub⟩ := hG q hq hqH
      exact Or.inr ⟨z, hHF0 hz, hsub⟩
  fixed := fun _ _ => rfl
  unit := hunit
  h0pos := Or.inl rfl
  h0nr := h3
  nr := fun _ _ h => h

theorem inv_init_simple {X : Alloc n m} (hX : IsSimple U X) {r : Fin n}
    (hr : ¬ IsResented U X r) : InvAt U X ∅ ∅ r r X r 0 ∅ r where
  basic := hX.1
  root_nr := hr
  F0F := subset_refl _
  HF0 := subset_refl _
  jF := Finset.notMem_empty _
  card := Nat.zero_le _
  arcs := fun _ _ _ hy => absurd hy (Finset.notMem_empty _)
  pFleaf := fun h => absurd h (Finset.notMem_empty _)
  frozen := fun _ hq => absurd hq (Finset.notMem_empty _)
  fixed := fun _ hq => absurd hq (Finset.notMem_empty _)
  unit := fun x _ => hX.2 x
  h0pos := Or.inl rfl
  h0nr := hr
  nr := fun _ hq => absurd hq (Finset.notMem_empty _)

lemma static_empty (X : Alloc n m) (r : Fin n) : StaticH U X ∅ r := by
  intro _ _ h; simp at h

/-- The driver: the invariant (plus an extra preserved predicate `Q`) holds at the end of every
prefix of Reduce Trees, every prefix has length `< n`, and a complete run exists. -/
theorem main_inv (hI : I.Cancelable) {X : Alloc n m} {H F0 : Finset (Fin n)} {p0 h0 r pF0 : Fin n}
    (hS : StaticH U X H p0) (hinit : InvAt U X H F0 p0 h0 X r 0 F0 pF0)
    (Q : Alloc n m → Fin n → Prop) (hQ0 : Q X r)
    (hQ : ∀ (Y : Alloc n m) (j : Fin n) (s : ℕ) (F : Finset (Fin n)) (pF : Fin n) (k : ℕ)
      (p : ℕ → Fin n) (B : Finset (Fin m)), InvAt U X H F0 p0 h0 Y j s F pF → Q Y j →
      TreeHeightGtOne U Y j → IsCriticalPath U Y j k p →
      IsChoose U (breakTreeAssign U Y k p) (p (k - 1)) B → Q (post U Y k p B) (p (k - 1))) :
    (∀ len Xs roots, ReduceTreesPrefix U X r len Xs roots →
      (∃ F pF, InvAt U X H F0 p0 h0 (Xs len) (roots len) len F pF) ∧
        Q (Xs len) (roots len) ∧ len < n) ∧
    (∃ X' len, ReduceTreesRun U X r X' len) := by
  have := run_of_inv U (X := X) (r := r)
    (fun Y j s => (∃ F pF, InvAt U X H F0 p0 h0 Y j s F pF) ∧ Q Y j)
    ⟨⟨F0, pF0, hinit⟩, hQ0⟩
    (fun Y j s h hH => by
      obtain ⟨⟨F, pF, hi⟩, -⟩ := h
      exact progress U hi.basic hi.root_nr hH)
    (fun Y j s Y' j' h hH hstep => by
      obtain ⟨⟨F, pF, hi⟩, hq⟩ := h
      obtain ⟨k, p, hp, B, hB, rfl, rfl⟩ := hstep
      exact ⟨⟨_, _, inv_step U hI hS hi hH hp hB⟩, hQ Y j s F pF k p B hi hq hH hp hB⟩)
    (fun Y j s h => by
      obtain ⟨⟨F, pF, hi⟩, -⟩ := h
      exact inv_bound U hi)
  refine ⟨fun len Xs roots h => ?_, this.2⟩
  obtain ⟨⟨F, pF, hi⟩, hq⟩ := this.1 len Xs roots h
  exact ⟨⟨F, pF, hi⟩, hq, inv_bound U hi⟩

end PKG_S4
end EFXMultigraph

namespace EFXMultigraph
namespace PKG_S4

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

/-- The resenter of `v` (or `v` itself if `v` is non-resented). -/
noncomputable def res (X : Alloc n m) (v : Fin n) : Fin n :=
  if h : IsResented U X v then Classical.choose h else v

/-- The `t`-th ancestor of `v` in the resent forest. -/
noncomputable def anc (X : Alloc n m) (t : ℕ) (v : Fin n) : Fin n := (res U X)^[t] v

variable {X : Alloc n m}

lemma res_spec {v : Fin n} (h : IsResented U X v) : Resents U X (res U X v) v := by
  unfold res; rw [dif_pos h]; exact Classical.choose_spec h

lemma res_of_not {v : Fin n} (h : ¬ IsResented U X v) : res U X v = v := by
  unfold res; rw [dif_neg h]

lemma anc_succ (t : ℕ) (v : Fin n) : anc U X (t + 1) v = res U X (anc U X t v) :=
  Function.iterate_succ_apply' _ _ _

lemma anc_add (s t : ℕ) (v : Fin n) : anc U X (s + t) v = anc U X s (anc U X t v) :=
  Function.iterate_add_apply _ _ _ _

lemma res_eq (hX : IsBasic U X) {x v : Fin n} (h : Resents U X x v) : res U X v = x :=
  unique_resenter U hX (res_spec U ⟨x, h⟩) h

/-- In a basic allocation every agent has a non-resented ancestor (the resent graph has no
directed cycle, since its underlying graph is a forest). -/
lemma rooted (hX : IsBasic U X) (v : Fin n) : ∃ t, ¬ IsResented U X (anc U X t v) := by
  by_contra hall
  push Not at hall
  let c : ℕ → Fin n := fun t => anc U X t v
  have harc : ∀ t, Resents U X (c (t + 1)) (c t) := by
    intro t; show Resents U X (anc U X (t + 1) v) (anc U X t v)
    rw [anc_succ]; exact res_spec U (hall t)
  have hP : ∃ b, ∃ a < b, c a = c b := by
    by_contra h
    push Not at h
    have : Function.Injective (fun i : Fin (n + 1) => c i) := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1
      · exact h b a h1 hab
      · exact h a b h1 hab.symm
    have := Fintype.card_le_of_injective _ this
    simp at this
  classical
  let b := Nat.find hP
  obtain ⟨a, hab, hcab⟩ := Nat.find_spec hP
  have hdist : ∀ a₁ a₂, a₁ < a₂ → a₂ < b → c a₁ ≠ c a₂ := fun a₁ a₂ h1 h2 e =>
    Nat.find_min hP h2 ⟨a₁, h1, e⟩
  have hb : b ≠ a + 1 := by
    intro e
    have := harc a
    rw [← e, ← hcab] at this
    exact this.1 rfl
  have hb2 : b ≠ a + 2 := by
    intro e
    have h1 := harc a
    have h2 := harc (a + 1)
    rw [show a + 1 + 1 = b by omega, ← hcab] at h2
    exact hX.2.2.1.2 _ _ h1 h2
  let G := SimpleGraph.fromRel (Resents U X)
  have hadj : ∀ t, G.Adj (c t) (c (t + 1)) := by
    intro t
    rw [SimpleGraph.fromRel_adj]
    exact ⟨(harc t).1.symm, Or.inr (harc t)⟩
  have hbr := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hX.2.2.1.1) (hadj a)
  rw [SimpleGraph.isBridge_iff] at hbr
  apply hbr
  have hreach : ∀ t, a + 1 ≤ t → t ≤ b →
      (G.deleteEdges {s(c a, c (a + 1))}).Reachable (c (a + 1)) (c t) := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro h1 h2
      by_cases ht : t + 1 = a + 1
      · rw [ht]
      · have hr := ih (by omega) (by omega)
        refine hr.trans (SimpleGraph.Adj.reachable ?_)
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hadj t, ?_⟩
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨e1, -⟩ | ⟨e1, e2⟩)
        · exact hdist a t (by omega) (by omega) e1.symm
        · by_cases hta : t = a + 1
          · subst hta
            exact hdist a (a + 1 + 1) (by omega) (by omega) e2.symm
          · exact hdist (a + 1) t (by omega) (by omega) e1.symm
  have := hreach b (by omega) le_rfl
  rw [← hcab] at this
  exact this.symm

/-- The depth of `v`: the length of the resent path from the root of its tree to `v`. -/
noncomputable def depth (X : Alloc n m) (v : Fin n) : ℕ :=
  if h : ∃ t, ¬ IsResented U X (anc U X t v) then Nat.find h else 0

/-- The root of the resent tree containing `v`. -/
noncomputable def rootOf (X : Alloc n m) (v : Fin n) : Fin n := anc U X (depth U X v) v

lemma depth_spec (hX : IsBasic U X) (v : Fin n) :
    ¬ IsResented U X (rootOf U X v) ∧ ∀ t < depth U X v, IsResented U X (anc U X t v) := by
  classical
  have h := rooted U hX v
  have e : depth U X v = Nat.find h := by unfold depth; rw [dif_pos h]
  unfold rootOf
  rw [e]
  refine ⟨Nat.find_spec h, fun t ht => ?_⟩
  have := Nat.find_min h ht
  push Not at this
  exact this

lemma chain_eq (hX : IsBasic U X) {v : Fin n} (w : ℕ → Fin n) (d : ℕ) (hw0 : w 0 = v)
    (harc : ∀ i < d, Resents U X (w (i + 1)) (w i)) : ∀ i ≤ d, w i = anc U X i v := by
  intro i
  induction i with
  | zero => intro _; exact hw0
  | succ i ih =>
    intro hi
    rw [anc_succ, ← ih (by omega)]
    exact (res_eq U hX (harc i (by omega))).symm

lemma chain_le (hX : IsBasic U X) {v : Fin n} (w : ℕ → Fin n) (d : ℕ) (hw0 : w 0 = v)
    (harc : ∀ i < d, Resents U X (w (i + 1)) (w i)) : d ≤ depth U X v := by
  by_contra h
  push Not at h
  have he := chain_eq U hX w d hw0 harc (depth U X v) h.le
  have := (depth_spec U hX v).1
  unfold rootOf at this
  rw [← he] at this
  exact this ⟨_, harc _ h⟩

lemma chain_depth (hX : IsBasic U X) {v : Fin n} (w : ℕ → Fin n) (d : ℕ) (hw0 : w 0 = v)
    (harc : ∀ i < d, Resents U X (w (i + 1)) (w i)) (hend : ¬ IsResented U X (w d)) :
    depth U X v = d := by
  refine le_antisymm ?_ (chain_le U hX w d hw0 harc)
  by_contra h
  push Not at h
  have he := chain_eq U hX w d hw0 harc d le_rfl
  rw [he] at hend
  exact hend ((depth_spec U hX v).2 d h)

lemma anc_arcs (hX : IsBasic U X) (v : Fin n) :
    ∀ i < depth U X v, Resents U X (anc U X (i + 1) v) (anc U X i v) := by
  intro i hi
  rw [anc_succ]; exact res_spec U ((depth_spec U hX v).2 i hi)

lemma depth_arc (hX : IsBasic U X) {x y : Fin n} (h : Resents U X x y) :
    depth U X y = depth U X x + 1 ∧ rootOf U X y = rootOf U X x := by
  have hres := res_eq U hX h
  have hshift : ∀ i, anc U X (i + 1) y = anc U X i x := by
    intro i
    rw [show i + 1 = i + 1 from rfl, anc_add U i 1 y]
    show anc U X i (anc U X (0 + 1) y) = anc U X i x
    rw [anc_succ]; rw [show anc U X 0 y = y from rfl, hres]
  have hd : depth U X y = depth U X x + 1 := by
    refine chain_depth U hX (fun i => anc U X i y) (depth U X x + 1) rfl ?_ ?_
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · show Resents U X (anc U X 1 y) y
        rw [show (1 : ℕ) = 0 + 1 from rfl, hshift]; exact h
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        show Resents U X (anc U X (i' + 1 + 1) y) (anc U X (i' + 1) y)
        rw [hshift, hshift]; exact anc_arcs U hX x i' (by omega)
    · show ¬ IsResented U X (anc U X (depth U X x + 1) y)
      rw [hshift]; exact (depth_spec U hX x).1
  refine ⟨hd, ?_⟩
  unfold rootOf; rw [hd, hshift]

lemma root_of_nonres (hX : IsBasic U X) {v : Fin n} (h : ¬ IsResented U X v) :
    depth U X v = 0 ∧ rootOf U X v = v := by
  have : depth U X v = 0 := chain_depth U hX (fun _ => v) 0 rfl (fun i hi => absurd hi (by omega)) h
  exact ⟨this, by unfold rootOf; rw [this]; rfl⟩

lemma rootOf_anc (hX : IsBasic U X) (v : Fin n) : ∀ t, rootOf U X (anc U X t v) = rootOf U X v := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [anc_succ]
    by_cases h : IsResented U X (anc U X t v)
    · rw [← ih]; exact ((depth_arc U hX (res_spec U h)).2).symm
    · rw [res_of_not U h, ih]

lemma inTree_root (hX : IsBasic U X) {j v : Fin n} (hj : ¬ IsResented U X j)
    (h : InTreeOf U X j v) : rootOf U X v = j := by
  induction h with
  | refl => exact (root_of_nonres U hX hj).2
  | tail _ hab ih => rw [(depth_arc U hX hab).2, ih]

lemma depth_lt (hX : IsBasic U X) (v : Fin n) : depth U X v < n := by
  let d := depth U X v
  let w : ℕ → Fin n := fun i => anc U X (d - i) v
  have hinj := walk_inj U hX w (d + 1)
    (by show ¬ IsResented U X (anc U X (d - 0) v); exact (depth_spec U hX v).1)
    (by
      intro t ht
      show Resents U X (anc U X (d - t) v) (anc U X (d - (t + 1)) v)
      have := anc_arcs U hX v (d - (t + 1)) (by omega)
      rwa [show d - (t + 1) + 1 = d - t by omega] at this)
  have : Function.Injective (fun i : Fin (d + 1) => w i) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1
    · exact hinj a b h1 b.2 hab
    · exact hinj b a h1 a.2 hab.symm
  have := Fintype.card_le_of_injective _ this
  simp at this
  omega

end PKG_S4
end EFXMultigraph

namespace EFXMultigraph
namespace PKG_S4

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

/-- The per-agent potential `max(D_v - 1 - [v ∈ T_j], 0)`. -/
noncomputable def cval (Y : Alloc n m) (j v : Fin n) : ℕ :=
  depth U Y v - (1 + if rootOf U Y v = j then 1 else 0)

section Compare

variable (hI : I.Cancelable) {Y : Alloc n m} (hY : IsBasic U Y) {j : Fin n}
  (hj : ¬ IsResented U Y j) (hH : TreeHeightGtOne U Y j) {k : ℕ} {p : ℕ → Fin n}
  (hp : IsCriticalPath U Y j k p) {B : Finset (Fin m)}
  (hB : IsChoose U (breakTreeAssign U Y k p) (p (k - 1)) B)
  (hY' : IsBasic U (post U Y k p B))

include hI hY hj hH hp hB in
lemma facts42b :
    (IsOrientation I.graph (post U Y k p B) ∧ IsUnitary U (post U Y k p B)) ∧
    (∀ t, 1 ≤ t → t ≤ k - 2 → ∀ y, ¬ Resents U (post U Y k p B) (p t) y) ∧
    (∀ t, (t ≤ k - 3 ∨ t = k - 1) → ¬ IsResented U (post U Y k p B) (p t)) ∧
    (∀ x, x ≠ p (k - 1) → ∀ y, ¬ Resents U Y x y → ¬ Resents U (post U Y k p B) x y) ∧
    ResentForest U (post U Y k p B) :=
  lemma_4_2 I hI U Y hY j hj hH k p hp B hB _ rfl

include hI hY hj hH hp hB in
lemma oldArc' {x t : Fin n} (hx : x ≠ p (k - 1)) (hr : Resents U (post U Y k p B) x t) :
    Resents U Y x t := by
  by_contra h
  exact (facts42b U hI hY hj hH hp hB).2.2.2.1 x hx t h hr

include hI hY hj hH hp hB hY' in
lemma depthA (v : Fin n) :
    depth U (post U Y k p B) v ≤ depth U Y v + 1 ∧
      (rootOf U (post U Y k p B) v ≠ p (k - 1) → depth U (post U Y k p B) v ≤ depth U Y v) := by
  have h42 := facts42b U hI hY hj hH hp hB
  have harc' := anc_arcs U hY' v
  have hne : ∀ i, i + 1 < depth U (post U Y k p B) v →
      anc U (post U Y k p B) (i + 1) v ≠ p (k - 1) := by
    intro i hi e
    exact h42.2.2.1 (k - 1) (Or.inr rfl) ⟨_, e ▸ harc' (i + 1) hi⟩
  have hold : ∀ i, i + 1 < depth U (post U Y k p B) v →
      Resents U Y (anc U (post U Y k p B) (i + 1) v) (anc U (post U Y k p B) i v) :=
    fun i hi => oldArc' U hI hY hj hH hp hB (hne i hi) (harc' i (by omega))
  constructor
  · have := chain_le U hY (v := v) (fun i => anc U (post U Y k p B) i v)
      (depth U (post U Y k p B) v - 1) rfl (fun i hi => hold i (by omega))
    omega
  · intro hroot
    apply chain_le U hY (v := v) (fun i => anc U (post U Y k p B) i v) _ rfl
    intro i hi
    by_cases h : i + 1 < depth U (post U Y k p B) v
    · exact hold i h
    · have e : i + 1 = depth U (post U Y k p B) v := by omega
      refine oldArc' U hI hY hj hH hp hB ?_ (harc' i hi)
      show anc U (post U Y k p B) (i + 1) v ≠ p (k - 1)
      rw [e]; exact hroot

include hI hY hj hH hp hB hY' in
lemma depthB (v : Fin n) (hv : rootOf U Y v = j) (h2 : 2 ≤ depth U (post U Y k p B) v) :
    depth U (post U Y k p B) v + 1 ≤ depth U Y v := by
  have hk := hp.1
  have h42 := facts42b U hI hY hj hH hp hB
  have harc' := anc_arcs U hY' v
  set d' := depth U (post U Y k p B) v with hd'
  have hne : ∀ i, i + 1 < d' → anc U (post U Y k p B) (i + 1) v ≠ p (k - 1) := by
    intro i hi e
    exact h42.2.2.1 (k - 1) (Or.inr rfl) ⟨_, e ▸ harc' (i + 1) hi⟩
  have hold : ∀ i, i + 1 < d' →
      Resents U Y (anc U (post U Y k p B) (i + 1) v) (anc U (post U Y k p B) i v) :=
    fun i hi => oldArc' U hI hY hj hH hp hB (hne i hi) (harc' i (by omega))
  -- Step 1: the root of `v` in the new forest is not the new root.
  have hroot' : rootOf U (post U Y k p B) v ≠ p (k - 1) := by
    intro hc
    have hc' : anc U (post U Y k p B) d' v = p (k - 1) := hc
    set r1 := anc U (post U Y k p B) (d' - 1) v with hr1
    have hik : Resents U (post U Y k p B) (p (k - 1)) r1 := by
      have := harc' (d' - 1) (by omega)
      rwa [show d' - 1 + 1 = d' by omega, hc'] at this
    have hnl : Resents U (post U Y k p B) r1 (anc U (post U Y k p B) (d' - 2) v) := by
      have := harc' (d' - 2) (by omega)
      rwa [show d' - 2 + 1 = d' - 1 by omega] at this
    have heq := chain_eq U hY (v := v) (fun i => anc U (post U Y k p B) i v) (d' - 1) rfl
      (fun i hi => hold i (by omega)) (d' - 1) le_rfl
    have hroot1 : rootOf U Y r1 = j := by
      have : r1 = anc U Y (d' - 1) v := heq
      rw [this, rootOf_anc U hY, hv]
    rcases path_cases U hY hp r1 with e | ⟨u, hu, e⟩ | hoff
    · exact hik.1 e.symm
    · by_cases hu3 : u ≤ k - 3
      · exact h42.2.2.1 u (Or.inl hu3) ⟨_, e ▸ hik⟩
      · have : u = k - 2 := by omega
        subst this
        exact h42.2.1 (k - 2) (by omega) le_rfl _ (e ▸ hnl)
    · have hY'r1 : post U Y k p B r1 = Y r1 := postOff U hY hp B hoff
      have hbas : post U Y k p B r1 = U.a r1 (p (k - 1)) := hY'.2.2.2 _ _ hik
      have hnr : ¬ IsResented U Y r1 := by
        rintro ⟨x, hx⟩
        obtain ⟨g, hg⟩ := resented_nonempty U hY hx
        have h1 : g ∈ U.a r1 x := hY.2.2.2 x r1 hx ▸ hg
        have h2 : g ∈ U.a r1 (p (k - 1)) := by rw [← hbas, hY'r1]; exact hg
        have := Eij_eq_of_common (a_sub U _ _ h1) (a_sub U _ _ h2)
        subst this
        exact hp.2.2.2.2.2.2.2 r1 hx
      have := (root_of_nonres U hY hnr).2
      rw [hroot1] at this
      exact hoff 0 (by omega) (hp.2.1.trans this)
  -- Step 2: all arcs of the new chain are old.
  have hold2 : ∀ i < d',
      Resents U Y (anc U (post U Y k p B) (i + 1) v) (anc U (post U Y k p B) i v) := by
    intro i hi
    by_cases h : i + 1 < d'
    · exact hold i h
    · have e : i + 1 = d' := by omega
      refine oldArc' U hI hY hj hH hp hB ?_ (harc' i hi)
      rw [e]; exact hroot'
  have hle := chain_le U hY (v := v) (fun i => anc U (post U Y k p B) i v) d' rfl hold2
  by_contra hcon
  have hdd : d' = depth U Y v := by omega
  have heq := chain_eq U hY (v := v) (fun i => anc U (post U Y k p B) i v) d' rfl hold2
  have hjd : anc U (post U Y k p B) d' v = j := by
    have := heq d' le_rfl
    rw [this, hdd]; exact hv
  set c := anc U (post U Y k p B) (d' - 1) v with hc
  have hjc' : Resents U (post U Y k p B) j c := by
    have := harc' (d' - 1) (by omega)
    rwa [show d' - 1 + 1 = d' by omega, hjd] at this
  have hjc : Resents U Y j c := by
    have := hold2 (d' - 1) (by omega)
    rwa [show d' - 1 + 1 = d' by omega, hjd] at this
  have hcnl : Resents U Y c (anc U (post U Y k p B) (d' - 2) v) := by
    have := hold2 (d' - 2) (by omega)
    rwa [show d' - 2 + 1 = d' - 1 by omega] at this
  have hmax := hp.2.2.2.2.2.1 c hjc (fun hl => hl _ hcnl)
  have hYj : post U Y k p B j = U.a j (p 1) := by
    have := postPath U hY hp B (t := 0) (by omega)
    rwa [hp.2.1] at this
  exact notResents_of_le U (by rw [hYj]; exact hmax) hjc'

include hI hY hj hH hp hB hY' in
lemma cval_step (v : Fin n) : cval U (post U Y k p B) (p (k - 1)) v ≤ cval U Y j v := by
  have hA := depthA U hI hY hj hH hp hB hY' v
  unfold cval
  by_cases h1 : rootOf U Y v = j
  · have hB' := fun h => depthB U hI hY hj hH hp hB hY' v h1 h
    by_cases h2 : rootOf U (post U Y k p B) v = p (k - 1)
    · rw [if_pos h1, if_pos h2]; omega
    · rw [if_pos h1, if_neg h2]; have := hA.2 h2; omega
  · by_cases h2 : rootOf U (post U Y k p B) v = p (k - 1)
    · rw [if_neg h1, if_pos h2]; omega
    · rw [if_neg h1, if_neg h2]; have := hA.2 h2; omega

end Compare

/-- The potential `ϕ(X) = Σ_i max(D_i(X) - 1, 0)` of the proof of Lemma 4.5. -/
noncomputable def phi (Y : Alloc n m) : ℕ := ∑ v, (depth U Y v - 1)

/-- The shifted potential `ϕ(X) - #{agents of depth ≥ 2 in the tree of j}`. -/
noncomputable def psi (Y : Alloc n m) (j : Fin n) : ℕ := ∑ v, cval U Y j v

lemma psi_le_phi (Y : Alloc n m) (j : Fin n) : psi U Y j ≤ phi U Y :=
  Finset.sum_le_sum fun v _ => by unfold cval; split_ifs <;> omega

lemma psi_lt_phi {Y : Alloc n m} (hY : IsBasic U Y) {j : Fin n} (hj : ¬ IsResented U Y j)
    (hH : TreeHeightGtOne U Y j) : psi U Y j < phi U Y := by
  obtain ⟨x, y, z, hx, hxy, hyz⟩ := hH
  have hrx := inTree_root U hY hj hx
  have h1 := depth_arc U hY hxy
  have h2 := depth_arc U hY hyz
  apply Finset.sum_lt_sum (fun v _ => by unfold cval; split_ifs <;> omega)
  refine ⟨z, Finset.mem_univ _, ?_⟩
  unfold cval
  rw [if_pos (by rw [h2.2, h1.2, hrx])]
  omega

lemma psi_eq_phi {Y : Alloc n m} (hY : IsBasic U Y) {j : Fin n} (hj : ¬ IsResented U Y j)
    (hH : ¬ TreeHeightGtOne U Y j) : psi U Y j = phi U Y := by
  apply Finset.sum_congr rfl
  intro v _
  unfold cval
  split_ifs with h
  · -- `v` lies in the tree of `j`, which has height at most one
    have hd : depth U Y v ≤ 1 := by
      by_contra hd
      apply hH
      have harc := anc_arcs U hY v
      set D := depth U Y v
      have e1 : anc U Y D v = j := h
      refine ⟨j, anc U Y (D - 1) v, anc U Y (D - 2) v, Relation.ReflTransGen.refl, ?_, ?_⟩
      · have := harc (D - 1) (by omega)
        rwa [show D - 1 + 1 = D by omega, e1] at this
      · have := harc (D - 2) (by omega)
        rwa [show D - 2 + 1 = D - 1 by omega] at this
    omega
  · omega

lemma phi_le (Y : Alloc n m) (hY : IsBasic U Y) : phi U Y ≤ n * n := by
  unfold phi
  calc ∑ v, (depth U Y v - 1) ≤ ∑ _v : Fin n, n :=
        Finset.sum_le_sum fun v _ => by have := depth_lt U hY v; omega
    _ = n * n := by simp

end PKG_S4
end EFXMultigraph

namespace EFXMultigraph
namespace PKG_S4

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

lemma prefix_restrict {X : Alloc n m} {r : Fin n} {len : ℕ} {Xs : ℕ → Alloc n m}
    {roots : ℕ → Fin n} (h : ReduceTreesPrefix U X r len Xs roots) {s : ℕ} (hs : s ≤ len) :
    ReduceTreesPrefix U X r s Xs roots :=
  ⟨h.1, h.2.1, fun t ht => h.2.2 t (by omega)⟩

lemma inTree_anc {X : Alloc n m} (hX : IsBasic U X) (v : Fin n) :
    ∀ t ≤ depth U X v, InTreeOf U X (anc U X t v) v := by
  intro t
  induction t with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ t ih =>
    intro ht
    exact Relation.ReflTransGen.head (anc_arcs U hX v t (by omega)) (ih (by omega))

/-- One call of Reduce Trees from a simple allocation: it terminates, keeps the allocation
simple, uses fewer than `n` iterations, and strictly decreases `ϕ` when the tree has height
more than one. -/
theorem rt_simple (hI : I.Cancelable) {Y : Alloc n m} (hY : IsSimple U Y) {r : Fin n}
    (hr : ¬ IsResented U Y r) :
    (∃ Y' len, ReduceTreesRun U Y r Y' len) ∧
    ∀ Y' len, ReduceTreesRun U Y r Y' len →
      IsSimple U Y' ∧ len < n ∧ (TreeHeightGtOne U Y r → phi U Y' < phi U Y) := by
  have hinit := inv_init_simple U hY hr
  have hm := main_inv U hI (static_empty U Y r) hinit
    (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  refine ⟨hm.2, ?_⟩
  rintro Y' len ⟨Ys, roots, hpre, hfin, rfl⟩
  obtain ⟨⟨F, pF, hi⟩, -, hlen⟩ := hm.1 len Ys roots hpre
  refine ⟨⟨hi.basic, fun x => hi.unit x (Finset.notMem_empty x)⟩, hlen, fun hT => ?_⟩
  have hmono : ∀ s ≤ len, psi U (Ys s) (roots s) ≤ psi U Y r := by
    intro s
    induction s with
    | zero => intro _; rw [hpre.1, hpre.2.1]
    | succ s ih =>
      intro hs
      obtain ⟨⟨F1, pF1, hi1⟩, -, -⟩ := hm.1 s Ys roots (prefix_restrict U hpre (by omega))
      obtain ⟨⟨F2, pF2, hi2⟩, -, -⟩ := hm.1 (s + 1) Ys roots (prefix_restrict U hpre hs)
      obtain ⟨hH, k, p, hp, B, hB, hY', hj'⟩ := hpre.2.2 s (by omega)
      have hb2 : IsBasic U (post U (Ys s) k p B) := by
        have h := hi2.basic; rw [hY'] at h; exact h
      have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
        cval_step U hI hi1.basic hi1.root_nr hH hp hB hb2 v
      calc psi U (Ys (s + 1)) (roots (s + 1)) = psi U (post U (Ys s) k p B) (p (k - 1)) := by
            rw [hY', hj']
        _ ≤ psi U (Ys s) (roots s) := this
        _ ≤ psi U Y r := ih (by omega)
  have h1 := psi_eq_phi U hi.basic hi.root_nr hfin
  have h2 := hmono len le_rfl
  have h3 := psi_lt_phi U hinit.basic hr hT
  omega

theorem alg4_inv (hI : I.Cancelable) {X : Alloc n m} (hX : IsSimple U X) :
    ∀ len Xs calls, Alg4Prefix U X len Xs calls →
      IsSimple U (Xs len) ∧ phi U (Xs len) + len ≤ phi U X ∧ ∀ s < len, calls s < n := by
  intro len
  induction len with
  | zero => intro Xs calls h; rw [h.1]; exact ⟨hX, by omega, fun s hs => absurd hs (by omega)⟩
  | succ l ih =>
    intro Xs calls h
    obtain ⟨h1, h2, h3⟩ := ih Xs calls ⟨h.1, fun s hs => h.2 s (by omega)⟩
    obtain ⟨r, hr, hH, hrun⟩ := h.2 l (Nat.lt_succ_self l)
    obtain ⟨hs, hc, hphi⟩ := (rt_simple U hI h1 hr).2 _ _ hrun
    have := hphi hH
    refine ⟨hs, by omega, fun s hs' => ?_⟩
    by_cases e : s = l
    · rw [e]; exact hc
    · exact h3 s (by omega)

theorem alg4_exists (hI : I.Cancelable) :
    ∀ N (X : Alloc n m), IsSimple U X → phi U X ≤ N → ∃ X', Alg4Run U X X' := by
  intro N
  induction N with
  | zero =>
    intro X hX hN
    by_cases hc : ∃ r, ¬ IsResented U X r ∧ TreeHeightGtOne U X r
    · obtain ⟨r, hr, hH⟩ := hc
      obtain ⟨X1, c, hrun⟩ := (rt_simple U hI hX hr).1
      have := ((rt_simple U hI hX hr).2 _ _ hrun).2.2 hH
      omega
    · exact ⟨X, 0, fun _ => X, fun _ => 0, ⟨rfl, fun s hs => absurd hs (by omega)⟩, hc, rfl⟩
  | succ N ih =>
    intro X hX hN
    by_cases hc : ∃ r, ¬ IsResented U X r ∧ TreeHeightGtOne U X r
    · obtain ⟨r, hr, hH⟩ := hc
      obtain ⟨X1, c, hrun⟩ := (rt_simple U hI hX hr).1
      obtain ⟨hs1, -, hphi⟩ := (rt_simple U hI hX hr).2 _ _ hrun
      have := hphi hH
      obtain ⟨X', len, Xs, calls, hpre, hend, rfl⟩ := ih X1 hs1 (by omega)
      refine ⟨Xs len, len + 1, fun s => if s = 0 then X else Xs (s - 1),
        fun s => if s = 0 then c else calls (s - 1), ⟨rfl, fun s hs => ?_⟩, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos s with rfl | hs0
        · refine ⟨r, hr, hH, ?_⟩
          simp only [if_true, show (0 + 1 = 0) = False by simp, if_false]
          rw [show 0 + 1 - 1 = 0 from rfl, hpre.1]; exact hrun
        · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          obtain ⟨r', hr', hH', hrun'⟩ := hpre.2 s' (by omega)
          refine ⟨r', ?_, ?_, ?_⟩ <;>
            simp only [show (s' + 1 = 0) = False by simp, show (s' + 1 + 1 = 0) = False by simp,
              if_false, show s' + 1 - 1 = s' by omega, show s' + 1 + 1 - 1 = s' + 1 by omega]
          · exact hr'
          · exact hH'
          · exact hrun'
      · simp only [show (len + 1 = 0) = False by simp, if_false, show len + 1 - 1 = len by omega]
        exact hend
      · simp
    · exact ⟨X, 0, fun _ => X, fun _ => 0, ⟨rfl, fun s hs => absurd hs (by omega)⟩, hc, rfl⟩

lemma alg4_final {X : Alloc n m} (hX : IsSimple U X)
    (hend : ¬ ∃ r, ¬ IsResented U X r ∧ TreeHeightGtOne U X r) : IsSimpleHeightOne U X := by
  refine ⟨hX, hX.1, fun u w z huw hwz => hend ⟨rootOf U X u, (depth_spec U hX.1 u).1, ?_⟩⟩
  exact ⟨u, w, z, inTree_anc U hX.1 u _ le_rfl, huw, hwz⟩

end PKG_S4
end EFXMultigraph

open EFXMultigraph in
theorem solution :
    ∃ p : Polynomial ℕ, ∀ (n m : ℕ) (I : MultigraphInstance n m), I.Cancelable →
      ∀ (U : UnitBundles I) (X : Alloc n m), IsSimple U X →
        (∃ X', Alg4Run U X X') ∧
        (∀ len Xs calls, Alg4Prefix U X len Xs calls →
          len + ∑ s ∈ Finset.range len, calls s ≤ p.eval n) ∧
        ∀ X', Alg4Run U X X' → IsSimpleHeightOne U X' := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.X ^ 3, ?_⟩
  intro n m I hI U X hX
  refine ⟨PKG_S4.alg4_exists U hI _ X hX le_rfl, fun len Xs calls h => ?_, ?_⟩
  · obtain ⟨-, h2, h3⟩ := PKG_S4.alg4_inv U hI hX len Xs calls h
    have hphi := PKG_S4.phi_le U X hX.1
    have hsum : ∑ s ∈ Finset.range len, calls s ≤ len * n := by
      calc ∑ s ∈ Finset.range len, calls s ≤ ∑ s ∈ Finset.range len, n :=
            Finset.sum_le_sum fun s hs => (h3 s (Finset.mem_range.1 hs)).le
        _ = len * n := by simp
    have hlen : len ≤ n * n := by omega
    have h4 : len * n ≤ n * n * n := Nat.mul_le_mul_right n hlen
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    have e2 : n ^ 2 = n * n := sq n
    have e3 : n ^ 3 = n * n * n := by ring
    rw [e2, e3]
    omega
  · rintro X' ⟨len, Xs, calls, hpre, hend, rfl⟩
    exact PKG_S4.alg4_final U (PKG_S4.alg4_inv U hI hX len Xs calls hpre).1 hend
