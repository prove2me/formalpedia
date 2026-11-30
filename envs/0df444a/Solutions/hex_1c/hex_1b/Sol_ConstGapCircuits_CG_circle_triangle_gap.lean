-- Prove2me | solution 1 for ConstGapCircuits.CG.circle_triangle_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:23:05.55201+00:00
-- url     : https://prove2.me/submissions/7c70b447-a65c-4d05-a8b2-33bf7280c751

import Theorems.hex_0f.hex_84.Thm_ConstGapCircuits_CG_su2_generators
import Theorems.hex_d2.hex_c0.Thm_ConstGapCircuits_CG_su2_local_gap
import Theorems.hex_a8.hex_ba.Thm_ConstGapCircuits_CG_subgroupProjector_spec

open scoped ComplexOrder
open ConstGapCircuits

theorem solution (n : ℕ) (hn : 1 ≤ n) (ρ : UnitaryRep (SU n))
    (p q : Fin n → Fin 4) (hpq : CG.anti p q) :
    let F : (Fin n → Fin 4) → Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := fun x =>
      1 - subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles x) ρ
    ((F p + F q + F (CG.pmul p q)) ^ 2 - ((5 / 4 : ℝ) : ℂ) • (F p + F q + F (CG.pmul p q))).PosSemidef := by
  intro F
  obtain ⟨A, B, C, U, hA, hB, hC, hAB, hBC, hCA, hU, hUA, hUB, hUC, hfA, hfB, hfC⟩ :=
    CG.su2_generators n hn ρ p q hpq
  set EA := subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles p) ρ
  set EB := subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles q) ρ
  set EC := subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles (CG.pmul p q)) ρ
  obtain ⟨hA1, hA2, -, -⟩ := CG.subgroupProjector_spec (thetaSubgroup (MonoidHom.id (SU n)) circleAngles p) ρ
  obtain ⟨hB1, hB2, -, -⟩ := CG.subgroupProjector_spec (thetaSubgroup (MonoidHom.id (SU n)) circleAngles q) ρ
  obtain ⟨hC1, hC2, -, -⟩ :=
    CG.subgroupProjector_spec (thetaSubgroup (MonoidHom.id (SU n)) circleAngles (CG.pmul p q)) ρ
  have key := CG.su2_local_gap A B C U EA EB EC hA hB hC hAB hBC hCA hU hUA hUB hUC
    ⟨hA1, hA2, hfA⟩ ⟨hB1, hB2, hfB⟩ ⟨hC1, hC2, hfC⟩
  have hsum : F p + F q + F (CG.pmul p q) = 3 - (EA + EB + EC) := by
    simp only [F, EA, EB, EC]
    have : (3 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) = 1 + 1 + 1 := by norm_num
    rw [this]; abel
  rw [hsum]; exact key
