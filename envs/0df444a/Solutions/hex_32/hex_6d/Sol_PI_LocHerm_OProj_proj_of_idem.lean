-- Prove2me | solution 1 for PI.LocHerm.OProj.proj_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:22:51.190184+00:00
-- url     : https://prove2.me/submissions/a7155503-b56f-490d-87f0-9f2ebc643a1e

import Mathlib
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Definitions.hex_1a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_ProjOfFreeIdem
import Theorems.hex_05.hex_37.Thm_PI_LocHerm_OProj_proj_of_free_idem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.OProj
variable {A R Q : Type*} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup Q] [Module R Q]
variable (A)
namespace PI.LocHerm.OProj
theorem _root_.solution [IsDomain A] [IsPrincipalIdealRing A] [Module.Finite R Q] (e : R)
    (he : ∀ x : R, ∃ a : A, x * e = algebraMap A R a * e) (hQ : ∀ q : Q, e • q = q)
    (htf : ∀ (a : A) (q : Q), a ≠ 0 → algebraMap A R a • q = 0 → q = 0) :
    Module.Projective R Q := by
  let _ : Module A Q := Module.compHom Q (algebraMap A R)
  have : IsScalarTower A R Q := ⟨fun a x q => by
    show (a • x) • q = algebraMap A R a • (x • q)
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Finite A Q := by
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R Q
    let g' : (Fin n → A) →ₗ[A] Q :=
      (g.restrictScalars A).comp (LinearMap.compLeft (Algebra.linearMap A R) (Fin n))
    refine Module.Finite.of_surjective g' fun q => ?_
    obtain ⟨r, rfl⟩ := hg q
    choose a ha using fun j => he (r j)
    refine ⟨a, ?_⟩
    have h1 : (e • r : Fin n → R) = e • (fun j => algebraMap A R (a j)) := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_comm, ha j, mul_comm]
    show g (fun j => algebraMap A R (a j)) = g r
    rw [← hQ (g r), ← map_smul, h1, map_smul, hQ]
  have : Module.IsTorsionFree A Q := Module.IsTorsionFree.of_smul_eq_zero fun a q h => by
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr (htf a q ha h)
  have : Module.Free A Q := Module.free_of_finite_type_torsion_free'
  exact proj_of_free_idem e he hQ
end PI.LocHerm.OProj
