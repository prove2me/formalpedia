-- Prove2me | solution 1 for PI.LocHerm.OProj.proj_of_free_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:52:34.42268+00:00
-- url     : https://prove2.me/submissions/d254c0dc-6e4f-487b-a004-53e1115a2cc8

import Mathlib
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Definitions.hex_1a.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_ProjOfFreeIdem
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
namespace PI.LocHerm.OProj
theorem _root_.solution [Module A Q] [IsScalarTower A R Q] [Module.Free A Q] (e : R)
    (he : ∀ x : R, ∃ a : A, x * e = algebraMap A R a * e) (hQ : ∀ q : Q, e • q = q) :
    Module.Projective R Q := by
  classical
  let b := Module.Free.chooseBasis A Q
  let f : A → R := fun a => algebraMap A R a * e
  have hf0 : f 0 = 0 := by simp [f]
  have hfa : ∀ a c, f (a + c) = f a + f c := by intro a c; simp [f, add_mul]
  have hact : ∀ (x : R) (q : Q), ∃ a : A, x • q = a • q ∧ x * e = algebraMap A R a * e := by
    intro x q
    obtain ⟨a, ha⟩ := he x
    refine ⟨a, ?_, ha⟩
    calc x • q = x • (e • q) := by rw [hQ]
      _ = (x * e) • q := by rw [mul_smul]
      _ = (algebraMap A R a * e) • q := by rw [ha]
      _ = algebraMap A R a • (e • q) := by rw [mul_smul]
      _ = a • q := by rw [hQ, algebraMap_smul]
  have hfc : ∀ (i : Module.Free.ChooseBasisIndex A Q) (c : A), f c • b i = c • b i := by
    intro i c
    simp only [f]
    rw [mul_smul, hQ, algebraMap_smul]
  let s : Q →ₗ[R] (Module.Free.ChooseBasisIndex A Q →₀ R) :=
    { toFun := fun q => Finsupp.mapRange f hf0 (b.repr q)
      map_add' := fun q q' => by
        rw [map_add]; exact Finsupp.mapRange_add hfa _ _
      map_smul' := fun x q => by
        obtain ⟨a, h1, h2⟩ := hact x q
        ext i
        rw [h1, LinearEquiv.map_smul]
        simp only [RingHom.id_apply, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, f,
          map_mul]
        rw [show x * (algebraMap A R ((b.repr q) i) * e)
            = algebraMap A R ((b.repr q) i) * (x * e) by ring, h2]
        ring }
  let π : (Module.Free.ChooseBasisIndex A Q →₀ R) →ₗ[R] Q :=
    Finsupp.linearCombination R (fun i => b i)
  refine Module.Projective.of_split s π (LinearMap.ext fun q => ?_)
  show Finsupp.linearCombination R (fun i => b i) (Finsupp.mapRange f hf0 (b.repr q)) = q
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by intro i; simp)]
  simp only [hfc]
  rw [← Finsupp.linearCombination_apply]
  exact b.linearCombination_repr q
end PI.LocHerm.OProj
