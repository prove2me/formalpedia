-- Prove2me | solution 1 for PositivityTheory.HtPt.Ra.afQuot_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:41:50.48296+00:00
-- url     : https://prove2.me/submissions/9538081d-2b5a-404e-b4c4-1df24ccfd229

import Definitions.hex_d1.hex_c5.Def_ReciprocityTheory_DualLattices_PrimeHopfOrderOfAddEquiv
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Mathlib.LinearAlgebra.Quotient.Basic
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
theorem solution {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
    {X Y : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [AddCommGroup Y] [Fintype Y] [DecidableEq Y] (p : ℕ) (e : X ≃+ Y) (M : Submodule R (Y → C)) :
    Nonempty (AFQuot p M ≃ₗ[R]
      AFQuot p (M.map (pbE (C := C) (R := R) e : (Y → C) →ₗ[R] (X → C)))) := by
  let E := pbE (C := C) (R := R) e
  have hint : (intFun (C := C) R Y).map E.toLinearMap = intFun R X := by
    ext f
    rw [Submodule.mem_map_equiv]
    change (∀ y, ∃ r : R, algebraMap R C r = f (e.symm y)) ↔
      (∀ x, ∃ r : R, algebraMap R C r = f x)
    constructor
    · intro hf x
      simpa only [AddEquiv.symm_apply_apply] using hf (e x)
    · intro hf y
      exact hf (e.symm y)
  have hadd : (addFun (C := C) R p Y).map E.toLinearMap = addFun R p X := by
    ext f
    rw [Submodule.mem_map_equiv]
    change (∀ y z, f (e.symm (y + z)) - f (e.symm y) - f (e.symm z) ∈ pInt R p) ↔
      (∀ x w, f (x + w) - f x - f w ∈ pInt R p)
    constructor
    · intro hf x w
      simpa only [map_add, AddEquiv.symm_apply_apply] using hf (e x) (e w)
    · intro hf y z
      simpa only [map_add] using hf (e.symm y) (e.symm z)
  have hpf : (pFun (C := C) R p Y).map E.toLinearMap = pFun R p X := by
    ext f
    rw [Submodule.mem_map_equiv]
    simp only [pFun, Submodule.mem_pi, Set.mem_univ, forall_true_left]
    change (∀ y, f (e.symm y) ∈ pInt R p) ↔ (∀ x, f x ∈ pInt R p)
    constructor
    · intro hf x
      simpa only [AddEquiv.symm_apply_apply] using hf (e x)
    · intro hf y
      exact hf (e.symm y)
  have hlin : (linFun (C := C) R p Y).map E.toLinearMap = linFun R p X := by
    rw [linFun, Submodule.map_inf _ E.injective, hint, hadd, linFun]
  let L := E.ofSubmodules (linFun (C := C) R p Y) (linFun R p X) hlin
  have hD : (afFun p M ⊔ pFun R p Y).map E.toLinearMap =
      afFun p (M.map E.toLinearMap) ⊔ pFun R p X := by
    rw [Submodule.map_sup, afFun, Submodule.map_inf _ E.injective, hadd, hpf, afFun]
  have hk : ((afFun p M ⊔ pFun R p Y).comap (linFun (C := C) R p Y).subtype).map L.toLinearMap =
      (afFun p (M.map E.toLinearMap) ⊔ pFun R p X).comap (linFun (C := C) R p X).subtype := by
    ext x
    rw [Submodule.mem_map_equiv]
    change E.symm (x : X → C) ∈ afFun p M ⊔ pFun R p Y ↔
      (x : X → C) ∈ afFun p (M.map E.toLinearMap) ⊔ pFun R p X
    rw [← hD, Submodule.mem_map_equiv]
  exact ⟨Submodule.Quotient.equiv _ _ L hk⟩

#check solution
#print axioms solution
