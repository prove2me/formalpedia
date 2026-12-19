-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.isUnit_of_annNorm_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:11:32.255987+00:00
-- url     : https://prove2.me/submissions/9410657d-d494-44a9-bc0a-373e4a3c79a3

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Theorems.hex_91.hex_dc.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_one_add_ann
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_42.hex_1c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mul
import Theorems.hex_c2.hex_5b.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_mul
import Theorems.hex_df.hex_fa.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_nonneg
import Theorems.hex_6d.hex_c6.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_one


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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {u x : T.Ann ρ0 σ0} (hu : IsUnit u)
    (h1 : T.annNorm ρ0 σ0 (annIn ρ0 σ0) (x - u) < T.annNorm ρ0 σ0 (annIn ρ0 σ0) u)
    (h2 : T.annNorm ρ0 σ0 (annOut ρ0 σ0) (x - u) < T.annNorm ρ0 σ0 (annOut ρ0 σ0) u) : IsUnit x := by
  obtain ⟨u', rfl⟩ := hu
  have hx : x = (u' : T.Ann ρ0 σ0) * (1 + ((u'⁻¹ : (T.Ann ρ0 σ0)ˣ) : T.Ann ρ0 σ0) * (x - u')) := by
    rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]; ring
  rw [hx]
  refine u'.isUnit.mul (T.isUnit_one_add_ann _ ?_ ?_)
  · have hn := congrArg (T.annNorm ρ0 σ0 (annIn ρ0 σ0)) (Units.inv_mul u')
    rw [annNorm_mul, annNorm_one] at hn
    have hpos : 0 < T.annNorm ρ0 σ0 (annIn ρ0 σ0) (u' : T.Ann ρ0 σ0) :=
      lt_of_le_of_lt (T.annNorm_nonneg _ _) h1
    rw [annNorm_mul]
    calc T.annNorm ρ0 σ0 (annIn ρ0 σ0) ((u'⁻¹ : (T.Ann ρ0 σ0)ˣ) : T.Ann ρ0 σ0) *
          T.annNorm ρ0 σ0 (annIn ρ0 σ0) (x - u')
        < T.annNorm ρ0 σ0 (annIn ρ0 σ0) ((u'⁻¹ : (T.Ann ρ0 σ0)ˣ) : T.Ann ρ0 σ0) *
          T.annNorm ρ0 σ0 (annIn ρ0 σ0) (u' : T.Ann ρ0 σ0) := by
          refine mul_lt_mul_of_pos_left h1 ?_
          by_contra h0
          have : T.annNorm ρ0 σ0 (annIn ρ0 σ0) ((u'⁻¹ : (T.Ann ρ0 σ0)ˣ) : T.Ann ρ0 σ0) = 0 :=
            le_antisymm (not_lt.1 h0) (T.annNorm_nonneg _ _)
          rw [this, zero_mul] at hn; exact zero_ne_one hn
      _ = 1 := hn
  · have hn := congrArg (T.annNorm ρ0 σ0 (annOut ρ0 σ0)) (Units.inv_mul u')
    rw [annNorm_mul, annNorm_one] at hn
    rw [annNorm_mul]
    calc T.annNorm ρ0 σ0 (annOut ρ0 σ0) ((u'⁻¹ : (T.Ann ρ0 σ0)ˣ) : T.Ann ρ0 σ0) *
          T.annNorm ρ0 σ0 (annOut ρ0 σ0) (x - u')
        < T.annNorm ρ0 σ0 (annOut ρ0 σ0) ((u'⁻¹ : (T.Ann ρ0 σ0)ˣ) : T.Ann ρ0 σ0) *
          T.annNorm ρ0 σ0 (annOut ρ0 σ0) (u' : T.Ann ρ0 σ0) := by
          refine mul_lt_mul_of_pos_left h2 ?_
          by_contra h0
          have : T.annNorm ρ0 σ0 (annOut ρ0 σ0) ((u'⁻¹ : (T.Ann ρ0 σ0)ˣ) : T.Ann ρ0 σ0) = 0 :=
            le_antisymm (not_lt.1 h0) (T.annNorm_nonneg _ _)
          rw [this, zero_mul] at hn; exact zero_ne_one hn
      _ = 1 := hn
end GroundTheory.PAdicHodge.TeichLift
