-- Prove2me | solution 1 for GlobalTheory.TiedUnif.equivFun_eq_crd
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:48:39.196552+00:00
-- url     : https://prove2.me/submissions/bf6f8d90-520b-41be-94a2-7eb435edfc0a

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain Module
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
section Gen
variable {K L : Type} [Field K] [Field L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C] {n : ℕ}
  {H : Type} [AddCommGroup H] [Module ℂ H] {X : Type} [AddCommGroup X] [Module ℂ X]
end Gen
end Formalism.IndefR.FWT
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {C : Type} [AddCommGroup C] [Module K C]
  {WL : Type} [AddCommGroup WL] [Module L WL] [Module K WL] [IsScalarTower K L WL]
  {W : (L →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)] {G : Type} [Group G]
theorem solution {F : FormsL L K WL W G} {e : C ≃ₗ[K] F.WK} {n : ℕ} {b : Basis (Fin n) K C} {B : Basis (Fin n) L WL}
    (hB : ∀ k, B k = (e (b k) : WL)) (f : C) : B.equivFun (e f : WL) = crd L b f := by
  rw [← LinearEquiv.eq_symm_apply, Basis.equivFun_symm_apply]
  conv_lhs => rw [← b.sum_repr f]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, crd_apply, hB, algebraMap_smul]
