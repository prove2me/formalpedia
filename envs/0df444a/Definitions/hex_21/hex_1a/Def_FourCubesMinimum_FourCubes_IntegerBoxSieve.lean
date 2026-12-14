-- Prove2me | Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
-- name    : FourCubesMinimum_FourCubes_IntegerBoxSieve
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T20:26:01.538598+00:00
-- url     : https://prove2.me/theorems/211a51e6-a5a5-57c4-84f8-c57b45eda2e7
-- title:
--   Centered integer boxes and simultaneous residue conditions
-- statement:
--   For a finite index set σ and radius N, the centered box consists of integer assignments with all coordinates between −N and N. Defines its filtered cardinality, coordinatewise reduction modulo m, and the simultaneous residue assignments satisfying a prescribed finite family of local conditions at the indexed moduli.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/IntegerBoxSieve.lean

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false




namespace IntegerBoxSieve

/-- Integer assignments in the centered box of radius `N`. -/
noncomputable def box (σ : Type*) [Fintype σ] (N : ℕ) : Finset (σ → ℤ) := by
  classical
  exact Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)





/-- Count the integer points in a centered box satisfying a predicate. -/
noncomputable def boxCount {σ : Type*} [Fintype σ] (P : (σ → ℤ) → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((box σ N).filter P).card



/-- The residue coordinates of an integer assignment. -/
def reduce {σ : Type*} (m : ℕ) (s : σ → ℤ) : σ → ZMod m := fun i => s i







/-- Reduce a residue modulo a product at each of the indexed moduli. -/
def residueProjection {ι : Type*} (P : Finset ι) (m : ι → ℕ) :
    ZMod (∏ p ∈ P, m p) → ((p : P) → ZMod (m p)) :=
  fun a p => ZMod.castHom (Finset.dvd_prod_of_mem m p.property) _ a



/-- Residue vectors surviving all of the local predicates at the selected
moduli, considered as residue vectors modulo their product. -/
noncomputable def jointResidues {σ ι : Type*} [Fintype σ]
    (P : Finset ι) (m : ι → ℕ) [NeZero (∏ p ∈ P, m p)]
    (A : (p : P) → Finset (σ → ZMod (m p))) : Finset (σ → ZMod (∏ p ∈ P, m p)) := by
  classical
  exact Finset.univ.filter fun s => ∀ p, (fun j => residueProjection P m (s j) p) ∈ A p







end IntegerBoxSieve


