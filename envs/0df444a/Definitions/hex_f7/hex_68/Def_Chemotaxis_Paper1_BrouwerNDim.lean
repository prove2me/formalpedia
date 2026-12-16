-- Prove2me | Definitions.hex_f7.hex_68.Def_Chemotaxis_Paper1_BrouwerNDim
-- name    : Chemotaxis_Paper1_BrouwerNDim
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:27.839009+00:00
-- url     : https://prove2.me/theorems/f76805c1-ee5d-54b7-a4af-984988852c10
-- title:
--   Sperner Parity and Integer Barycentric Chains
-- statement:
--   For a simplex with vertices and colours indexed by $0,\ldots,n$, let $c$ assign a colour to each vertex. Define the colour set of the facet opposite vertex $i$ and the number of facets carrying exactly the first $n$ colours by
--   $$
--   C_i=\{c(j)\mid 0\leq j\leq n,\ j\ne i\},\qquad D(c)=\#\{i\mid C_i=\{0,\ldots,n-1\}\}.
--   $$
--   The facet condition is decidable and implies that $c$ is injective on the remaining vertices. Removing either of two distinct vertices of the same colour gives the same facet colour set. If $c$ is not injective, the qualifying facets form either the empty set or the pair opposite the two vertices of any chosen colour collision, so their count is even. If $c$ is bijective, exactly one facet qualifies. Thus $D(c)$ is odd exactly when every colour occurs once. In the abstract finite triangulation statement, if each cell has an odd number of distinguished facets exactly when it contains every colour once, each interior facet has even cell incidence, each boundary facet has odd cell incidence, and the number of distinguished boundary facets is odd, then the number of cells containing every colour once is odd and in particular at least one.
--
--   Separately, for $p\in\mathbb Z^{n+1}$ and a permutation $\sigma$ of $\{0,\ldots,n-1\}$, the integer barycentric chain is defined by
--   $$
--   p^{(t)}=p+\sum_{s=0}^{t-1}(e_{\sigma(s)}-e_n),\qquad 0\leq t\leq n.
--   $$
--   Each step transfers one unit from the last coordinate to the selected coordinate.
--
--   The local facet count supplies the cellwise parity condition for the abstract Sperner statement. The barycentric chains specify the candidate lattice simplices to which the combinatorial framework can be applied.
-- source:
--   Chemotaxis/Paper1/BrouwerNDim.lean, lines 42-219, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Set Finset Filter Topology
/-- The colour set on the facet opposite vertex `i`. -/
def facetColors {n : ℕ} (c : Fin (n + 1) → Fin (n + 1)) (i : Fin (n + 1)) :
    Finset (Fin (n + 1)) :=
  (Finset.univ.erase i).image c
/-- The facet opposite `i` is a *door* iff it carries exactly the colours
`{0,…,n-1} = univ.erase (Fin.last n)`. -/
def doorAt {n : ℕ} (c : Fin (n + 1) → Fin (n + 1)) (i : Fin (n + 1)) : Prop :=
  facetColors c i = Finset.univ.erase (Fin.last n)
instance {n : ℕ} (c : Fin (n + 1) → Fin (n + 1)) : DecidablePred (doorAt c) :=
  fun i => by unfold doorAt; infer_instance
/-- The number of door-facets of a cell coloured by `c`. -/
def doorCountN {n : ℕ} (c : Fin (n + 1) → Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (doorAt c)).card
/-- A door-facet forces `c` to be injective on the complementary vertex set: the facet
colour set has `n` elements, exactly the cardinality of `univ.erase i`. -/
theorem injOn_of_doorAt {n : ℕ} {c : Fin (n + 1) → Fin (n + 1)} {i : Fin (n + 1)}
    (hi : doorAt c i) : Set.InjOn c ↑(Finset.univ.erase i) := by
  have hcard : (facetColors c i).card = (Finset.univ.erase i).card := by
    rw [hi, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have := Finset.injOn_of_card_image_eq (s := Finset.univ.erase i) (f := c)
    (by rw [facetColors] at hcard; exact hcard)
  simpa using this
/-- Removing one of two equally-coloured vertices leaves the same facet colour set. -/
theorem facetColors_eq_of_dup {n : ℕ} {c : Fin (n + 1) → Fin (n + 1)} {a b : Fin (n + 1)}
    (hab : a ≠ b) (hc : c a = c b) : facetColors c a = facetColors c b := by
  unfold facetColors
  ext x
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨y, hya, rfl⟩
    by_cases hyb : y = b
    · exact ⟨a, hab, by rw [hc, ← hyb]⟩
    · exact ⟨y, hyb, rfl⟩
  · rintro ⟨y, hyb, rfl⟩
    by_cases hya : y = a
    · exact ⟨b, hab.symm, by rw [← hc, ← hya]⟩
    · exact ⟨y, hya, rfl⟩
/-- **¬injective ⟹ even door-count.**  If `c` is not injective, fix a collision `a ≠ b`,
`c a = c b`.  Every door-vertex lies in `{a, b}` (a door forces injectivity off that vertex),
and `a` is a door iff `b` is (same facet colour set).  Hence the door set is `∅` or `{a,b}`. -/
theorem even_doorCountN_of_not_injective {n : ℕ} {c : Fin (n + 1) → Fin (n + 1)}
    (hni : ¬ Function.Injective c) : Even (doorCountN c) := by
  classical
  -- extract a collision pair
  rw [Function.not_injective_iff] at hni
  obtain ⟨a, b, hcab, hab⟩ := hni
  -- the door set is contained in {a, b}
  have hsub : (Finset.univ.filter (doorAt c)) ⊆ {a, b} := by
    intro i hi
    rw [Finset.mem_filter] at hi
    have hinj := injOn_of_doorAt hi.2
    by_contra hni'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hni'
    push Not at hni'
    have ha : a ∈ (↑(Finset.univ.erase i) : Set (Fin (n + 1))) := by
      simp [Ne.symm hni'.1]
    have hb : b ∈ (↑(Finset.univ.erase i) : Set (Fin (n + 1))) := by
      simp [Ne.symm hni'.2]
    exact hab (hinj ha hb hcab)
  -- a is a door iff b is a door
  have heq : facetColors c a = facetColors c b := facetColors_eq_of_dup hab hcab
  have hiff : doorAt c a ↔ doorAt c b := by unfold doorAt; rw [heq]
  -- case on whether the door set is empty or all of {a, b}
  by_cases hda : doorAt c a
  · have hdb : doorAt c b := hiff.mp hda
    have : (Finset.univ.filter (doorAt c)) = {a, b} := by
      apply Finset.Subset.antisymm hsub
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [Finset.mem_filter, hda, hdb]
    rw [doorCountN, this, Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    exact ⟨1, rfl⟩
  · have hdb : ¬ doorAt c b := fun h => hda (hiff.mpr h)
    have : (Finset.univ.filter (doorAt c)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i _
      have : i ∈ ({a, b} : Finset (Fin (n + 1))) → ¬ doorAt c i := by
        intro hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      intro hcon
      exact this (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩)) hcon
    rw [doorCountN, this, Finset.card_empty]
    exact ⟨0, rfl⟩
/-- **bijective ⟹ door-count = 1.**  When `c` is a bijection, injectivity gives
`facetColors c i = univ.erase (c i)`, so the facet opposite `i` is a door iff `c i =
Fin.last n`; this happens for exactly one `i`. -/
theorem doorCountN_eq_one_of_bijective {n : ℕ} {c : Fin (n + 1) → Fin (n + 1)}
    (hb : Function.Bijective c) : doorCountN c = 1 := by
  classical
  have hinj : Function.Injective c := hb.1
  -- door at i ↔ c i = last
  have hdoor : ∀ i, doorAt c i ↔ c i = Fin.last n := by
    intro i
    unfold doorAt facetColors
    rw [Finset.image_erase hinj, Finset.image_univ_of_surjective hb.2]
    constructor
    · intro h
      by_contra hne
      have hmem : Fin.last n ∈ Finset.univ.erase (c i) :=
        Finset.mem_erase.mpr ⟨fun hcontra => hne hcontra.symm, Finset.mem_univ _⟩
      rw [h] at hmem
      simp at hmem
    · intro h; rw [h]
  -- the door set is the singleton {c⁻¹ last}
  obtain ⟨i0, hi0⟩ := hb.2 (Fin.last n)
  have : (Finset.univ.filter (doorAt c)) = {i0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hdoor i]
    constructor
    · intro h; exact hinj (h.trans hi0.symm)
    · intro h; rw [h, hi0]
  rw [doorCountN, this, Finset.card_singleton]
/-- **The n-D Sperner heart.**  A cell coloured by `c : Fin (n+1) → Fin (n+1)` has an *odd*
number of door-facets iff it is rainbow (`c` is a bijection).  Replaces the 2-D `decide`-over-
`3^3` heart by a structural argument valid for symbolic `n`. -/
theorem heart_count_n {n : ℕ} (c : Fin (n + 1) → Fin (n + 1)) :
    Odd (doorCountN c) ↔ Function.Bijective c := by
  constructor
  · intro hodd
    by_contra hnb
    -- not bijective on a finite type ⟺ not injective
    have hni : ¬ Function.Injective c := by
      intro hinj
      exact hnb ⟨hinj, Finite.surjective_of_injective hinj⟩
    exact (Nat.not_odd_iff_even.mpr (even_doorCountN_of_not_injective hni)) hodd
  · intro hb
    rw [doorCountN_eq_one_of_bijective hb]
    exact ⟨0, rfl⟩
/-- A single Kuhn step displacement applied to a barycentric point: move one unit from the
last coordinate into coordinate `a`.  Encoded additively over `ℤ` to avoid `ℕ` underflow. -/
def stepVec {n : ℕ} (a : Fin n) : Fin (n + 1) → ℤ :=
  fun i => (if i = a.castSucc then 1 else 0) - (if i = Fin.last n then 1 else 0)
/-- The `t`-th vertex of the Kuhn chain based at `p` with step order `σ`, over `ℤ`. -/
def chainVZ {n : ℕ} (p : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) (t : Fin (n + 1)) :
    Fin (n + 1) → ℤ :=
  fun i => p i + ∑ s ∈ Finset.univ.filter (fun s : Fin n => s.castSucc.val < t.val),
    stepVec (σ s) i
theorem hheart_indexed {n : ℕ} (c : Fin (n + 1) → Fin (n + 1)) :
    Odd (Finset.univ.filter (fun i : Fin (n + 1) => doorAt c i)).card
      ↔ Function.Bijective c :=
  heart_count_n c
end Chemotaxis.Paper1
end


