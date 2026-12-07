-- Prove2me | solution 1 for MultStretchAPASP.Weighted.observation_4_1_corrected
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T15:41:57.193683+00:00
-- url     : https://prove2.me/submissions/f4041a8c-ce3d-4966-90d1-c6e132100485

import Mathlib
import Definitions.hex_3f.hex_0f.Def_MultStretchAPASP_Weighted_Graph
import Definitions.hex_e3.hex_63.Def_MultStretchAPASP_Weighted_MinPlus
import Definitions.hex_31.hex_27.Def_MultStretchAPASP_Weighted_Alg10

set_option autoImplicit false

open scoped ENNReal NNReal

namespace MS41c
open MultStretchAPASP.Weighted

variable {n : ℕ}

lemma dist_le_walk (w : WMat n) (l : List (Fin n)) (x y : Fin n)
    (hl : l.head? = some x ∧ l.getLast? = some y) : dist w x y ≤ walkWt w l :=
  iInf₂_le l hl

lemma dist_self_zero (w : WMat n) (x : Fin n) : dist w x x = 0 :=
  le_antisymm (le_trans (dist_le_walk w [x] x x ⟨rfl, rfl⟩) (le_of_eq rfl)) zero_le

lemma dist_le_edge (w : WMat n) (x y : Fin n) : dist w x y ≤ w x y := by
  have := dist_le_walk w [x, y] x y ⟨rfl, rfl⟩
  simpa [walkWt] using this

/-- One edge followed by a shortest walk. -/
lemma dist_le_edge_add (w : WMat n) (x b y : Fin n) : dist w x y ≤ w x b + dist w b y := by
  unfold MultStretchAPASP.Weighted.dist
  rw [ENNReal.add_iInf]
  refine le_iInf fun l => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hl => ?_
  obtain ⟨h1, h2⟩ := hl
  cases l with
  | nil => simp at h1
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hw : walkWt w (x :: a :: t) = w x a + walkWt w (a :: t) := rfl
    rw [← hw]
    refine iInf₂_le (x :: a :: t) ⟨rfl, ?_⟩
    rw [List.getLast?_cons_cons]
    exact h2

lemma walk_tri (w : WMat n) (y : Fin n) :
    ∀ (l : List (Fin n)) (x z : Fin n), l.head? = some x → l.getLast? = some z →
      dist w x y ≤ walkWt w l + dist w z y := by
  intro l
  induction l with
  | nil => intro x z h1; simp at h1
  | cons a t ih =>
    intro x z h1 h2
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h2
      subst h2
      simp [walkWt]
    | cons b t' =>
      have hw : walkWt w (a :: b :: t') = w a b + walkWt w (b :: t') := rfl
      rw [List.getLast?_cons_cons] at h2
      have := ih b z rfl h2
      calc dist w a y ≤ w a b + dist w b y := dist_le_edge_add w a b y
        _ ≤ w a b + (walkWt w (b :: t') + dist w z y) := by gcongr
        _ = walkWt w (a :: b :: t') + dist w z y := by rw [hw, add_assoc]

lemma dist_tri (w : WMat n) (x z y : Fin n) : dist w x y ≤ dist w x z + dist w z y := by
  conv_rhs => rw [MultStretchAPASP.Weighted.dist]
  rw [ENNReal.iInf_add]
  refine le_iInf fun l => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hl => walk_tri w y l x z hl.1 hl.2

lemma dist_mono_walk (w W : WMat n) (hW : ∀ a b, dist w a b ≤ W a b) :
    ∀ (l : List (Fin n)) (x y : Fin n), l.head? = some x → l.getLast? = some y →
      dist w x y ≤ walkWt W l := by
  intro l
  induction l with
  | nil => intro x y h1; simp at h1
  | cons a t ih =>
    intro x y h1 h2
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h2
      subst h2
      rw [dist_self_zero]
      exact zero_le
    | cons b t' =>
      have hw : walkWt W (a :: b :: t') = W a b + walkWt W (b :: t') := rfl
      rw [List.getLast?_cons_cons] at h2
      rw [hw]
      calc dist w a y ≤ dist w a b + dist w b y := dist_tri w a b y
        _ ≤ W a b + walkWt W (b :: t') := add_le_add (hW a b) (ih b y rfl h2)

lemma dist_mono (w W : WMat n) (hW : ∀ a b, dist w a b ≤ W a b) (x y : Fin n) :
    dist w x y ≤ dist W x y :=
  le_iInf₂ fun l hl => dist_mono_walk w W hW l x y hl.1 hl.2


lemma star_le_H (H : WMat n) (d : Table n) (u a b : Fin n) : starAug H d u a b ≤ H a b :=
  min_le_left _ _

lemma star_le_d (H : WMat n) (d : Table n) (u b : Fin n) : starAug H d u u b ≤ d u b := by
  unfold starAug; simp

lemma star_lower (H : WMat n) (d : Table n) (u v : Fin n) :
    ∀ (l : List (Fin n)) (a : Fin n), l.head? = some a → l.getLast? = some v →
      min (dist H a v) (min (dist H u v) (⨅ x : Fin n, d u x + dist H x v))
        ≤ walkWt (starAug H d u) l := by
  set M := min (dist H u v) (⨅ x : Fin n, d u x + dist H x v) with hM
  intro l
  induction l with
  | nil => intro a h1; simp at h1
  | cons a t ih =>
    intro x h1 h2
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h2
      subst h2
      rw [dist_self_zero]; simp [walkWt]
    | cons b t' =>
      have hw : walkWt (starAug H d u) (a :: b :: t')
          = starAug H d u a b + walkWt (starAug H d u) (b :: t') := rfl
      rw [List.getLast?_cons_cons] at h2
      have ihb := ih b rfl h2
      rw [hw]
      refine le_trans ?_ (add_le_add_right ihb _)
      -- goal: min (dist H a v) M ≤ starAug a b + min (dist H b v) M
      have hs : starAug H d u a b = min (H a b)
          (if a = u then d u b else if b = u then d u a else ⊤) := rfl
      rw [hs, ← min_add_add_right]
      refine le_min ?_ ?_
      · rw [add_min]
        exact min_le_min (dist_le_edge_add H a b v) le_add_self
      · by_cases hau : a = u
        · subst hau
          simp only [if_true]
          refine le_trans (min_le_right _ _) ?_
          rw [add_min]
          refine le_min ?_ le_add_self
          exact le_trans (min_le_right _ _) (iInf_le (fun x => d a x + dist H x v) b)
        · by_cases hbu : b = u
          · subst hbu
            simp only [hau, if_false, if_true]
            refine le_trans (min_le_right _ _) ?_
            refine le_trans ?_ le_add_self
            exact le_min (min_le_left _ _) le_rfl
          · simp [hau, hbu]

lemma key (H : WMat n) (d : Table n) (u v : Fin n) :
    dist (starAug H d u) u v = min (dist H u v) (⨅ x : Fin n, d u x + dist H x v) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact dist_mono (starAug H d u) H
        (fun a b => le_trans (dist_le_edge _ a b) (star_le_H H d u a b)) u v
    · refine le_iInf fun x => ?_
      calc dist (starAug H d u) u v ≤ dist (starAug H d u) u x + dist (starAug H d u) x v :=
            dist_tri _ u x v
        _ ≤ d u x + dist H x v := add_le_add
            (le_trans (dist_le_edge _ u x) (star_le_d H d u x))
            (dist_mono (starAug H d u) H
              (fun a b => le_trans (dist_le_edge _ a b) (star_le_H H d u a b)) x v)
  · refine le_iInf₂ fun l hl => ?_
    have := star_lower H d u v l u hl.1 hl.2
    refine le_trans ?_ this
    exact le_min (min_le_left _ _) le_rfl

end MS41c

open MultStretchAPASP.Weighted in
theorem solution {n : ℕ} (H : WMat n) (hH : IsWGraph H) (S : Finset (Fin n))
    (d : Table n) (hd : ∀ x y : Fin n, d x y = d y x) (u v : Fin n) :
    alg5 H S d u v = min (d u v)
      (min (if u ∈ S then min (dist H u v) (⨅ x : Fin n, d u x + dist H x v) else ⊤)
        (if v ∈ S then min (dist H v u) (⨅ x : Fin n, d v x + dist H x u) else ⊤)) := by
  unfold alg5
  rw [MS41c.key, MS41c.key]
