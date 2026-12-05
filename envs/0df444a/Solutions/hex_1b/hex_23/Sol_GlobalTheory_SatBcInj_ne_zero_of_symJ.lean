-- Prove2me | solution 1 for GlobalTheory.SatBcInj.ne_zero_of_symJ
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:06:33.455523+00:00
-- url     : https://prove2.me/submissions/cb0aa3fa-c4a9-455d-9e31-76c3c43d1e72

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_e8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedBaseChangeEqOfSatakeEq
import Theorems.hex_bb.hex_41.Thm_GlobalTheory_SatBcInj_monoJ_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatBcInj
open Formalism.UG GlobalTheory.InertThetaCompare GlobalTheory.LFun.Orbit Formalism.MainNotions.N
open GlobalTheory.IndefiniteRowSideFullHecke.InertPlaceSetting (labInd)
open GlobalTheory.LGrp (WeylConjU bcParam bcParam_of_weylConj)
variable {m : ℕ}
theorem solution (α : Fin m → ℂˣ) (α₀ : Fin m → ℂ) (i₀ : Fin m)
    (h : ∀ k : ℕ, symJ (Pi.single i₀ (k : ℤ)) α₀ = symJ (Pi.single i₀ (k : ℤ)) fun j => (α j : ℂ)) (i : Fin m) :
    α₀ i ≠ 0 := by
  classical
  intro hi
  have hli := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective
  have e : ∑ w : Sgn m, Finsupp.single (actJ w α₀ i₀) (1 : ℂ) =
      ∑ w : Sgn m, Finsupp.single (actJ w (fun j => (α j : ℂ)) i₀) (1 : ℂ) := by
    refine hli (funext fun k => ?_)
    have := h k.toAdd
    simp only [symJ, monoJ_single] at this
    simpa [map_sum, powersHom_apply] using this
  have h1 := DFunLike.congr_fun e 0
  rw [Finsupp.finset_sum_apply, Finsupp.finset_sum_apply, Finset.sum_eq_zero (s := Finset.univ)
    (f := fun w : Sgn m => (Finsupp.single (actJ w (fun j => (α j : ℂ)) i₀) (1 : ℂ)) 0) fun w _ =>
      Finsupp.single_eq_of_ne (zpow_ne_zero _ (Units.ne_zero _)).symm] at h1
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at h1
  exact h1 (Finset.mem_univ (Equiv.swap i₀ i, 1)) (by simp [actJ, hi])
