-- Prove2me | Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
-- name    : GroundTheory_PAdicHodge_ExtRobbaEigenGlue
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T18:46:19.952493+00:00
-- url     : https://prove2.me/theorems/ac9c4b3e-ed29-50a9-8cff-87fc515dc064
-- title:
--   Ext Robba Eigen Glue
-- statement:
--   Definitions and structural lemmas for Ext Robba Eigen Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_0a.hex_ea.Thm_GroundTheory_PAdicHodge_TeichLift_mul_pow_eq_of_invSelf
import Theorems.hex_2d.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_num_spec
import Theorems.hex_e1.hex_71.Thm_GroundTheory_PAdicHodge_convergesAt_of_norm_le
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
def lowerPart (b : T.B) : T.B :=
  algebraMap Γ T.B (T.partialSum (T.num b) (T.den b)) * IsLocalization.Away.invSelf T.π ^ T.den b
def upperPart (b : T.B) : T.B :=
  algebraMap Γ T.B (T.num b - T.partialSum (T.num b) (T.den b)) *
    IsLocalization.Away.invSelf T.π ^ T.den b
theorem coeffB_lowerPart (b : T.B) (n : ℤ) :
    T.coeffB (T.lowerPart b) n = if n < 0 then T.coeffB b n else 0 := by
  rw [lowerPart, T.coeffB_eq (T.mul_pow_eq_of_invSelf _), T.coeffB_eq (T.num_spec b)]
  simp only
  rcases lt_or_ge (n + T.den b) 0 with h | h
  · rw [T.zcoeff_of_neg _ h, T.zcoeff_of_neg _ h]; simp
  · lift n + T.den b to ℕ using h with k hk
    rw [zcoeff_natCast, zcoeff_natCast, partialSum, coeff_finSum]
    by_cases hn : n < 0
    · rw [if_pos (by omega), if_pos hn]
    · rw [if_neg (by omega), if_neg hn]
theorem coeffB_upperPart (b : T.B) (n : ℤ) :
    T.coeffB (T.upperPart b) n = if n < 0 then 0 else T.coeffB b n := by
  rw [upperPart, T.coeffB_eq (T.mul_pow_eq_of_invSelf _), T.coeffB_eq (T.num_spec b)]
  simp only
  rcases lt_or_ge (n + T.den b) 0 with h | h
  · rw [T.zcoeff_of_neg _ h, T.zcoeff_of_neg _ h]; simp
  · lift n + T.den b to ℕ using h with k hk
    rw [zcoeff_natCast, zcoeff_natCast, coeff_sub_partialSum]
    by_cases hn : n < 0
    · rw [if_pos (by omega), if_pos hn]
    · rw [if_neg (by omega), if_neg hn]
theorem norm_coeffB_lowerPart_le (b : T.B) (n : ℤ) :
    ‖T.coeffB (T.lowerPart b) n‖ ≤ ‖T.coeffB b n‖ := by
  rw [coeffB_lowerPart]; split_ifs <;> simp
theorem norm_coeffB_upperPart_le (b : T.B) (n : ℤ) :
    ‖T.coeffB (T.upperPart b) n‖ ≤ ‖T.coeffB b n‖ := by
  rw [coeffB_upperPart]; split_ifs <;> simp
variable {T}
theorem ConvAll.lowerPart {b : T.B} (hb : T.ConvAll b) : T.ConvAll (T.lowerPart b) :=
  fun ρ h0 h1 => (convergesAt_of_norm_le h0 (T.norm_coeffB_lowerPart_le b) (hb ρ h0 h1)).1
theorem ConvAll.upperPart {b : T.B} (hb : T.ConvAll b) : T.ConvAll (T.upperPart b) :=
  fun ρ h0 h1 => (convergesAt_of_norm_le h0 (T.norm_coeffB_upperPart_le b) (hb ρ h0 h1)).1
end TeichLift
end GroundTheory.PAdicHodge
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
end TeichLift
end GroundTheory.PAdicHodge
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
section Dense
end Dense
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable (F : T.TeichFrob)
def powRad {σ : Set.Ioo (0 : ℝ) 1} (r : Set.Ioc (0 : ℝ) σ) : Set.Ioc (0 : ℝ) (F.powRadius σ) :=
  ⟨(r : ℝ) ^ p ^ F.a, pow_pos r.2.1 _, pow_le_pow_left₀ r.2.1.le r.2.2 _⟩
def powRadRoot {τ : Set.Ioo (0 : ℝ) 1} (r : Set.Ioc (0 : ℝ) (F.rootRadius τ)) : Set.Ioc (0 : ℝ) τ :=
  ⟨(r : ℝ) ^ p ^ F.a, pow_pos r.2.1 _, by
    have h := pow_le_pow_left₀ r.2.1.le r.2.2 (p ^ F.a)
    have e : ((F.rootRadius τ : Set.Ioo (0 : ℝ) 1) : ℝ) ^ p ^ F.a = τ :=
      congrArg Subtype.val (F.powRadius_rootRadius τ)
    exact h.trans e.le⟩
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


