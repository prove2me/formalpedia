-- Prove2me | solution 1 for PoincareFormalization.whitehead_homology_isIso
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-09T13:45:16.61309+00:00
-- url     : https://prove2.me/submissions/168e3627-5e90-4dd9-b10c-9fa8a2cafe76
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_62.hex_14.Thm_Hatcher_whitehead
import Theorems.hex_67.hex_72.Thm_PoincareFormalization_homotopyGroupMap_bijective_of_homology_isIso

/-!
# The homological Whitehead theorem for simply connected CW complexes

Hatcher, *Algebraic Topology*, Corollary 4.33: a map `f : X → Y` between simply connected
CW complexes inducing isomorphisms on all integral homology groups is a homotopy equivalence.

The proof follows Hatcher's:

* in degrees `n ≥ 2`, `f` induces isomorphisms on homotopy groups by the Hurewicz step of the
  proof of Corollary 4.33 (imported:
  `PoincareFormalization.homotopyGroupMap_bijective_of_homology_isIso`);
* in degrees `0` and `1` both homotopy groups are trivial, because `X` and `Y` are path connected
  and simply connected, so `f_*` is a bijection there for free (proved below);
* Whitehead's theorem (Hatcher, Theorem 4.5; imported: `Hatcher.whitehead`) then shows that
  `f` is a homotopy equivalence.
-/

open scoped ContinuousMap Topology
open CategoryTheory

namespace WhiteheadHomologyAux

/-- A map from a nonempty subsingleton to a subsingleton is bijective. -/
theorem bijective_of_subsingleton {α β : Type*} [Subsingleton α] [Subsingleton β] [Nonempty α]
    (g : α → β) : Function.Bijective g :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨Classical.arbitrary α, Subsingleton.elim _ _⟩⟩

/-- `π₀` of a path-connected space is trivial. -/
theorem subsingleton_pi_zero (X : Type*) [TopologicalSpace X] [PathConnectedSpace X] (x : X) :
    Subsingleton (π_ 0 X x) :=
  (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).subsingleton

/-- `π₁` of a simply connected space is trivial. -/
theorem subsingleton_pi_one (X : Type*) [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) :
    Subsingleton (π_ 1 X x) :=
  (HomotopyGroup.pi1EquivFundamentalGroup (X := X) (x := x)).subsingleton

/-- A map between simply connected spaces induces bijections on `π₀` and `π₁`. -/
theorem bijective_homotopyGroupMap_of_lt_two {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace X] [SimplyConnectedSpace Y] (f : C(X, Y)) (x : X)
    (n : ℕ) (hn : n < 2) :
    Function.Bijective (Hatcher.homotopyGroupMap f x : π_ n X x → π_ n Y (f x)) := by
  match n, hn with
  | 0, _ =>
    have := subsingleton_pi_zero X x
    have := subsingleton_pi_zero Y (f x)
    exact bijective_of_subsingleton _
  | 1, _ =>
    have := subsingleton_pi_one X x
    have := subsingleton_pi_one Y (f x)
    exact bijective_of_subsingleton _

end WhiteheadHomologyAux

open WhiteheadHomologyAux in
theorem solution
    (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex (Set.univ : Set Y)]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : C(X, Y)) (hf : ∀ k : ℕ, IsIso (SP4Homology.map k f)) :
    Nonempty (X ≃ₕ Y) := by
  -- A simply connected space is nonempty; fix a base point.
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  -- `f` induces bijections on all homotopy groups at `x₀`.
  have hbij : ∀ n : ℕ,
      Function.Bijective (Hatcher.homotopyGroupMap f x₀ : π_ n X x₀ → π_ n Y (f x₀)) := by
    intro n
    rcases lt_or_ge n 2 with hn | hn
    · exact bijective_homotopyGroupMap_of_lt_two f x₀ n hn
    · exact PoincareFormalization.homotopyGroupMap_bijective_of_homology_isIso X Y f hf n hn x₀
  -- Whitehead's theorem (simply connected spaces are connected).
  obtain ⟨e, -⟩ := Hatcher.whitehead X Y f x₀ hbij
  exact ⟨e⟩
