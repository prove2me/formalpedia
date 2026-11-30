-- Prove2me | Definitions.hex_2a.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagGrassPush
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagGrassPush
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:02:39.205725+00:00
-- url     : https://prove2.me/theorems/2a00bf39-55f6-44ea-988e-54461ed46f26
-- title:
--   PFlag Grass Push
-- statement:
--   Definitions and structural lemmas for PFlag Grass Push, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagGrassPush.lean

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_7c.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PfAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
theorem plToIncr_injective {j m N s : ℕ} (hs : s = j) (hN : j + m = N) :
    Function.Injective (plToIncr (m := m) hs hN) := by
  intro I I' h
  have h1 : ∀ a, I.1.orderEmbOfFin I.2 a = I'.1.orderEmbOfFin I'.2 a := by
    intro a
    have := congrArg (fun A : PlueckerData.Incr s N => A.1 (Fin.cast hs.symm a)) h
    simp only [plToIncr, Fin.cast_cast, Fin.cast_eq_self] at this
    exact Fin.cast_injective hN this
  apply Subtype.ext
  apply Finset.coe_injective
  rw [← Finset.range_orderEmbOfFin I.1 I.2, ← Finset.range_orderEmbOfFin I'.1 I'.2]
  exact congrArg Set.range (funext h1)
theorem plToIncr_surjective {j m N s : ℕ} (hs : s = j) (hN : j + m = N) :
    Function.Surjective (plToIncr (m := m) hs hN) := by
  intro A
  let g : Fin j → Fin (j + m) := fun a => Fin.cast hN.symm (A.1 (Fin.cast hs.symm a))
  have hg : StrictMono g := fun a b hab => by
    simp only [g, Fin.lt_def, Fin.val_cast]
    exact A.2 (by rw [Fin.lt_def] at hab ⊢; simpa using hab)
  have hcard : (Finset.univ.map ⟨g, hg.injective⟩).card = j := by simp
  refine ⟨⟨_, hcard⟩, ?_⟩
  have hu : g = (Finset.univ.map ⟨g, hg.injective⟩).orderEmbOfFin hcard :=
    Finset.orderEmbOfFin_unique hcard (fun x => by simp) hg
  apply Subtype.ext
  funext a
  show Fin.cast hN ((Finset.univ.map ⟨g, hg.injective⟩).orderEmbOfFin hcard (Fin.cast hs a)) = A.1 a
  rw [← hu]
  simp [g]
def plIncrEquiv {j m N s : ℕ} (hs : s = j) (hN : j + m = N) : PlIdx j m ≃ PlueckerData.Incr s N :=
  Equiv.ofBijective _ ⟨plToIncr_injective hs hN, plToIncr_surjective hs hN⟩
section Proj
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
end Proj
section Forms
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
def vandPairEquiv :
    Ψ × {ab : Fin N × Fin N // ab.1 < ab.2 ∧ ((ab.1 : ℕ) < j ↔ (ab.2 : ℕ) < j)} ≃ VandPair Ψ N j where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun t := (t.1.1, ⟨t.1.2, t.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
def faForms : Fin (dimN Ψ N j + 1 + vandCount Ψ N j) → Ψ × Fin N → ℤ :=
  Fin.append (fun _ => muForm Ψ N j) (fun i => vandForm Ψ N j ((Fintype.equivFin (VandPair Ψ N j)).symm i))
end Forms
end GroundTheory.Heights₂.Heights.LowerBoundFree


