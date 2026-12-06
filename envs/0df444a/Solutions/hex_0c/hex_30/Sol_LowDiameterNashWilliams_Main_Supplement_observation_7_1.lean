-- Prove2me | solution 1 for LowDiameterNashWilliams.Main.Supplement.observation_7_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:33:26.684911+00:00
-- url     : https://prove2.me/submissions/acdf2764-6328-4ac2-9a94-f9fa8b941deb

import Mathlib
import Definitions.hex_2c.hex_83.Def_LowDiameterNashWilliams_Main_Supplement_GraphEncoding

set_option autoImplicit false

open scoped ENNReal

namespace LDNW71
open NashWilliams61.TreePacking NagamochiIbaraki.EdgeConn
open LowDiameterNashWilliams.Main LowDiameterNashWilliams.Main.Supplement

section ParTree

variable {n m : ℕ} (ends : Fin m → Sym2 (Fin n)) (r : Fin n) (par : Fin n → Fin n)
  (h : Fin n → ℕ)

open Classical in
/-- The tree given by a parent function: one edge `{x, par x}` for each non-root `x`. -/
noncomputable def treeOf : Finset (Fin m) :=
  Finset.univ.filter fun e => ∃ x, x ≠ r ∧ ends e = s(x, par x)

variable (hr : par r = r) (hpar : ∀ x, x ≠ r → h (par x) < h x)

include hr hpar in
lemma noCycle (v : Fin n) (hv : v ≠ r) : ∀ k, par^[k] (par v) ≠ v := by
  have key : ∀ k, par^[k] (par v) = r ∨ h (par^[k] (par v)) < h v := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id]
      by_cases hp : par v = r
      · exact Or.inl hp
      · exact Or.inr (hpar v hv)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h1 | h1
      · left; rw [h1, hr]
      · by_cases hy : par^[k] (par v) = r
        · left; rw [hy, hr]
        · right; exact lt_trans (hpar _ hy) h1
  intro k hk
  rcases key k with h1 | h1
  · exact hv (hk ▸ h1)
  · rw [hk] at h1; exact lt_irrefl _ h1

include hpar in
lemma par_ne (x : Fin n) (hx : x ≠ r) : x ≠ par x := by
  intro hxp
  have := hpar x hx
  rw [← hxp] at this
  exact lt_irrefl _ this

variable (hcl : ∀ u v : Fin n, u ≠ v → ∃ e, ends e = s(u, v))

include hpar hcl in
lemma adj_iff (a b : Fin n) :
    (edgeGraph ends (treeOf ends r par)).Adj a b ↔
      a ≠ b ∧ ∃ x, x ≠ r ∧ s(a, b) = s(x, par x) := by
  unfold edgeGraph
  rw [SimpleGraph.fromEdgeSet_adj, Set.mem_image]
  constructor
  · rintro ⟨⟨e, he, hee⟩, hab⟩
    have he' := (Finset.mem_filter.1 (Finset.mem_coe.1 he)).2
    obtain ⟨x, hx, hex⟩ := he'
    exact ⟨hab, x, hx, hee ▸ hex⟩
  · rintro ⟨hab, x, hx, hs⟩
    obtain ⟨e, he⟩ := hcl x (par x) (par_ne r par h hpar x hx)
    refine ⟨⟨e, ?_, he.trans hs.symm⟩, hab⟩
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, he⟩)

include hpar hcl in
lemma walk_to (x : Fin n) :
    ∃ p : (edgeGraph ends (treeOf ends r par)).Walk r x, p.length ≤ h x := by
  induction hx : h x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    by_cases hxr : x = r
    · subst hxr; exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · have hlt := hpar x hxr
      rw [hx] at hlt
      obtain ⟨p, hp⟩ := ih (h (par x)) hlt (par x) rfl
      have hadj : (edgeGraph ends (treeOf ends r par)).Adj (par x) x :=
        (adj_iff ends r par h hpar hcl (par x) x).2
          ⟨(par_ne r par h hpar x hxr).symm, x, hxr, Sym2.eq_swap⟩
      refine ⟨p.concat hadj, ?_⟩
      rw [SimpleGraph.Walk.length_concat]
      omega

include hpar hcl in
lemma distance_le (x : Fin n) : distance ends (treeOf ends r par) r x ≤ (h x : ℝ≥0∞) := by
  obtain ⟨p, hp⟩ := walk_to ends r par h hpar hcl x
  unfold distance
  exact le_trans (iInf_le _ p) (by exact_mod_cast hp)

include hr hpar hcl in
lemma isSpanningTree (hinj : Function.Injective ends) :
    IsSpanningTree ends (treeOf ends r par) := by
  refine ⟨Finset.subset_univ _, ⟨r, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.mem_univ _, ?_, ?_⟩
  · -- every edge is a bridge
    intro e he u w huw
    obtain ⟨v, hv, hev⟩ := (Finset.mem_filter.1 he).2
    classical
    let D : Set (Fin n) := {x | ∃ k, par^[k] x = v}
    have hstep : ∀ a b, (edgeGraph ends ((treeOf ends r par).erase e)).Adj a b →
        (a ∈ D ↔ b ∈ D) := by
      intro a b hab
      unfold edgeGraph at hab
      rw [SimpleGraph.fromEdgeSet_adj, Set.mem_image] at hab
      obtain ⟨⟨e', he', hee'⟩, _⟩ := hab
      rw [Finset.mem_coe, Finset.mem_erase] at he'
      obtain ⟨hne, he'T⟩ := he'
      obtain ⟨v', hv', hv'e⟩ := (Finset.mem_filter.1 he'T).2
      have hvv : v' ≠ v := by
        rintro rfl
        exact hne (hinj (hv'e.trans hev.symm))
      have hiff : v' ∈ D ↔ par v' ∈ D := by
        constructor
        · rintro ⟨k, hk⟩
          rcases k with _ | k
          · exact absurd hk hvv
          · exact ⟨k, by rw [← hk, Function.iterate_succ_apply]⟩
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
      rw [hee'] at hv'e
      rcases Sym2.eq_iff.1 hv'e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hiff
      · exact hiff.symm
    intro hreach
    obtain ⟨p⟩ := hreach
    have hpres : ∀ a b (q : (edgeGraph ends ((treeOf ends r par).erase e)).Walk a b),
        (a ∈ D ↔ b ∈ D) := by
      intro a b q
      induction q with
      | nil => exact Iff.rfl
      | cons hadj _ ih => exact (hstep _ _ hadj).trans ih
    have hvD : v ∈ D := ⟨0, rfl⟩
    have hpD : par v ∉ D := by
      rintro ⟨k, hk⟩
      exact noCycle r par h hr hpar v hv k hk
    have := hpres u w p
    rw [hev] at huw
    rcases Sym2.eq_iff.1 huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpD (this.1 hvD)
    · exact hpD (this.2 hvD)
  · intro u _ w _
    obtain ⟨p, _⟩ := walk_to ends r par h hpar hcl u
    obtain ⟨q, _⟩ := walk_to ends r par h hpar hcl w
    exact ⟨p.reverse.append q⟩

end ParTree


section Obs71

variable {k : ℕ}

/-- Parent map of tree `i` on the label set. -/
def parO (i : Fin k) : Option (Fin k × Bool) → Option (Fin k × Bool)
  | none => none
  | some (j, β) => if j = i then none else some (i, xor β (decide (j < i)))

def hO (i : Fin k) : Option (Fin k × Bool) → ℕ
  | none => 0
  | some (j, _) => if j = i then 1 else 2

lemma hO_le (i : Fin k) (X : Option (Fin k × Bool)) : hO i X ≤ 2 := by
  rcases X with _ | ⟨j, β⟩
  · simp [hO]
  · simp only [hO]; split_ifs <;> omega

lemma hO_par (i : Fin k) (X : Option (Fin k × Bool)) (hX : X ≠ none) :
    hO i (parO i X) < hO i X := by
  rcases X with _ | ⟨j, β⟩
  · exact absurd rfl hX
  · simp only [parO, hO]
    split_ifs <;> simp_all

lemma disj_opt (i i' : Fin k) (hii : i ≠ i') (X Y : Option (Fin k × Bool)) (hX : X ≠ none)
    (hY : Y ≠ none) : s(X, parO i X) ≠ s(Y, parO i' Y) := by
  rcases X with _ | ⟨j, β⟩
  · exact absurd rfl hX
  rcases Y with _ | ⟨j', β'⟩
  · exact absurd rfl hY
  intro hs
  rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [parO] at h2
    split_ifs at h2 with ha hb hb <;> simp_all
  · simp only [parO] at h1 h2
    split_ifs at h1 h2 with ha hb <;> simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
    · obtain ⟨hj, hβ⟩ := h1
      obtain ⟨hj', hβ'⟩ := h2
      rw [hj] at hβ'
      rw [← hj'] at hβ
      clear hs hX hY
      revert hβ hβ'
      rcases lt_trichotomy i i' with hl | hl | hl
      · cases β <;> cases β' <;> simp [hl, not_lt.2 hl.le]
      · exact absurd hl hii
      · cases β <;> cases β' <;> simp [hl, not_lt.2 hl.le]

theorem obs71 (hk : 1 ≤ k) (G : GraphInput) (hG : IsClique G)
    (labels : Option (Fin k × Bool) ≃ Fin G.n) :
    ∃ T : Trees k G.m, Packing G.ends T ∧ ∀ i : Fin k,
      depth G.ends (T i) (labels none) ≤ 2 ∧
      ∀ v : Fin G.n, (edgeGraph G.ends (T i)).Adj (labels none) v ↔
        v = labels (some (i, false)) ∨ v = labels (some (i, true)) := by
  set r := labels none with hrdef
  let par : Fin k → Fin G.n → Fin G.n := fun i x => labels (parO i (labels.symm x))
  let hh : Fin k → Fin G.n → ℕ := fun i x => hO i (labels.symm x)
  have hpar_l : ∀ i X, par i (labels X) = labels (parO i X) := by
    intro i X; simp [par]
  have hr : ∀ i, par i r = r := by intro i; rw [hrdef, hpar_l]; rfl
  have hne : ∀ X, labels X ≠ r ↔ X ≠ none := by
    intro X; rw [hrdef]; exact labels.injective.ne_iff
  have hparlt : ∀ i x, x ≠ r → hh i (par i x) < hh i x := by
    intro i x hx
    obtain ⟨X, rfl⟩ := labels.surjective x
    simp only [hh, hpar_l, Equiv.symm_apply_apply]
    exact hO_par i X ((hne X).1 hx)
  have hinj := hG.1.1
  have hcl := hG.2
  refine ⟨fun i => treeOf G.ends r (par i), ⟨fun i => ?_, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · exact isSpanningTree G.ends r (par i) (hh i) (hr i) (hparlt i) hcl hinj
  · intro i i' hii
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨x, hx, hxe⟩ := (Finset.mem_filter.1 he).2
    obtain ⟨y, hy, hye⟩ := (Finset.mem_filter.1 he').2
    obtain ⟨X, rfl⟩ := labels.surjective x
    obtain ⟨Y, rfl⟩ := labels.surjective y
    rw [hpar_l] at hxe hye
    have hs := hxe.symm.trans hye
    apply disj_opt i i' hii X Y ((hne X).1 hx) ((hne Y).1 hy)
    rw [Sym2.eq_iff]
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨labels.injective h1, labels.injective h2⟩
    · exact Or.inr ⟨labels.injective h1, labels.injective h2⟩
  · unfold depth
    refine iSup_le fun v => le_trans (distance_le G.ends r (par i) (hh i) (hparlt i) hcl v) ?_
    exact_mod_cast hO_le i _
  · intro v
    rw [adj_iff G.ends r (par i) (hh i) (hparlt i) hcl]
    obtain ⟨V, rfl⟩ := labels.surjective v
    constructor
    · rintro ⟨_, x, hx, hs⟩
      obtain ⟨X, rfl⟩ := labels.surjective x
      rw [hpar_l] at hs
      rcases Sym2.eq_iff.1 hs with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact absurd h1.symm hx
      · have hX := (hne X).1 hx
        have hpX : parO i X = none := labels.injective (h1.symm.trans hrdef)
        rw [labels.injective h2]
        rcases X with _ | ⟨j, β⟩
        · exact absurd rfl hX
        · simp only [parO] at hpX
          split_ifs at hpX with hj
          · subst hj; cases β <;> simp
    · intro hv
      have hVi : ∃ β, V = some (i, β) := by
        rcases hv with hv | hv
        · exact ⟨false, labels.injective hv⟩
        · exact ⟨true, labels.injective hv⟩
      obtain ⟨β, rfl⟩ := hVi
      have hvr : labels (some (i, β)) ≠ r := (hne _).2 (by simp)
      refine ⟨hvr.symm, labels (some (i, β)), hvr, ?_⟩
      rw [hpar_l]
      simp only [parO]
      rw [if_pos trivial, ← hrdef, Sym2.eq_swap]

end Obs71

end LDNW71

open LowDiameterNashWilliams.Main LowDiameterNashWilliams.Main.Supplement
  NashWilliams61.TreePacking NagamochiIbaraki.EdgeConn in
theorem solution (k : ℕ) (hk : 1 ≤ k) (G : GraphInput) (hG : IsClique G)
    (labels : Option (Fin k × Bool) ≃ Fin G.n) :
    ∃ T : Trees k G.m, Packing G.ends T ∧ ∀ i : Fin k,
      depth G.ends (T i) (labels none) ≤ 2 ∧
      ∀ v : Fin G.n, (edgeGraph G.ends (T i)).Adj (labels none) v ↔
        v = labels (some (i,false)) ∨ v = labels (some (i,true)) :=
  LDNW71.obs71 hk G hG labels

#print axioms solution
