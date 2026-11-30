-- Prove2me | solution 1 for DensityHalesJewett.Subspace.fixSuffixReindex_statistics
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:03:55.999202+00:00
-- url     : https://prove2.me/submissions/379a465d-ce61-4107-9f4f-f441d4b4961a

module
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
public import Mathlib.Tactic.Linarith
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
namespace Subspace
theorem _root_.solution {k m : ℕ} {ι κ ζ : Type*}
    [Fintype (Fin m → Fin (k + 1))]
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [DecidableEq (ζ → Fin (k + 1))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (e : ι ⊕ κ ≃ ζ) (A : Finset (ζ → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι)
    (y : κ → Fin (k + 1)) :
    let A' := A.map ((e.arrowCongr (Equiv.refl _)).symm.toEmbedding)
    (Subspace.relativeDensity (Subspace.fixSuffixReindex e V y) A : ℝ) =
        ((suffixPullback V A' y).dens : ℝ) ∧
      ((Finset.univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, Subspace.fixSuffixReindex e V y (Fin.castSucc ∘ l a) ∈ A).dens : ℝ) =
        ((suffixLines V A' y).dens : ℝ) := by
  intro A'
  have h_fixSuffix_eval (x : Fin m → Fin (k + 1)) :
      (Subspace.fixSuffix V y : (Fin m → Fin (k + 1)) → (ι ⊕ κ → Fin (k + 1))) x
        = Sum.elim (V x) y := by
    ext j
    cases j <;> simp [Subspace.fixSuffix, Combinatorics.Subspace.coe_apply]
  have h_eval (x : Fin m → Fin (k + 1)) :
      Subspace.fixSuffixReindex e V y x = Sum.elim (V x) y ∘ e.symm := by
    calc
      Subspace.fixSuffixReindex e V y x
          = (Subspace.fixSuffix V y) x ∘ e.symm := by
        ext i
        simp [Subspace.fixSuffixReindex, Combinatorics.Subspace.reindex_apply]
      _ = Sum.elim (V x) y ∘ e.symm := by rw [h_fixSuffix_eval x]
  have h_mem_map (x : Fin m → Fin (k + 1)) :
      Subspace.fixSuffixReindex e V y x ∈ A ↔ Sum.elim (V x) y ∈ A' := by
    rw [h_eval x]
    dsimp [A']
    simp [Finset.mem_map_equiv, Equiv.arrowCongr]
  constructor
  · dsimp [Subspace.relativeDensity, suffixPullback]
    congr
    ext x
    simp [h_mem_map x]
  · dsimp [suffixLines]
    congr
    ext l
    exact forall_congr' fun a ↦ h_mem_map (Fin.castSucc ∘ l a)
end Subspace
end DensityHalesJewett
