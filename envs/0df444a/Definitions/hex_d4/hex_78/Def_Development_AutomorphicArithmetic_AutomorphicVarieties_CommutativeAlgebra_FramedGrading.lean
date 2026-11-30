-- Prove2me | Definitions.hex_d4.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedGrading
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedGrading
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:17:34.467523+00:00
-- url     : https://prove2.me/theorems/d4788d5f-f2b4-54bd-8d5e-e85110e79318
-- title:
--   Framed Grading
-- statement:
--   Definitions and structural lemmas for Framed Grading, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/FramedGrading.lean

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_3a.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoordGrading
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_58.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_TactVanish
import Definitions.hex_c7.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhGroup
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
def tc {R ι X : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup X] (w : ι → X)
    (t : Multiplicative X →* Rˣ) : Matrix ι ι R →* Matrix ι ι R where
  toFun h := Matrix.of fun a b => (t (Multiplicative.ofAdd (w a - w b)) : R) * h a b
  map_one' := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  map_mul' h h' := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : w a - w b = (w a - w c) + (w c - w b) := by abel
    rw [this, ofAdd_add, map_mul, Units.val_mul]
    ring
section
variable {O : Type} [CommRing O] [IsLocalRing O] {ι X : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
  {w : ι → X} {Φ : FormData O w} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {rbar : Γ →* Matrix ι ι (ResidueField O)} {r0 : Γ →* Matrix ι ι O}
  {R : Type} [CommRing R] [Algebra O R] [IsCO O R]
def tl (w : ι → X) (t : Multiplicative X →* Rˣ) (ht : ∀ j, res O R (t j) = 1) (r : Lift O rbar R) :
    Lift O rbar R where
  hom := (tc w t).comp r.hom
  cont a b N := by
    have := (r.cont a b N).comp
      (fun x => Ideal.Quotient.mk (maximalIdeal R ^ N) (t (Multiplicative.ofAdd (w a - w b)) : R) * x)
    exact this
  red g a b := by
    show res O R ((t (Multiplicative.ofAdd (w a - w b)) : R) * r.hom g a b) = _
    rw [map_mul, ht, one_mul, r.red]
variable {F : Frame Γ} {L : ∀ q, Cond O (rbar.comp (F.ψ q))}
  {B : Type} [CommRing B] [Algebra O B] [IsCO O B] {ρ : ∀ v, Lift O (rbar.comp (F.φ v)) B}
end


