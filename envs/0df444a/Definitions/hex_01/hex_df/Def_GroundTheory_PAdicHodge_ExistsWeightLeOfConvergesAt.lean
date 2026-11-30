-- Prove2me | Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
-- name    : GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T18:34:43.505132+00:00
-- url     : https://prove2.me/theorems/01df6453-e98f-545e-972d-dec50792f3ef
-- title:
--   Exists Weight Le Of Converges At
-- statement:
--   Definitions and structural lemmas for Exists Weight Le Of Converges At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_25.hex_9d.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_neg
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_41.hex_52.Thm_GroundTheory_PAdicHodge_TeichLift_Econ_le_Edag
import Theorems.hex_8c.hex_1c.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_convergesAt_toB_of_forall
import Theorems.hex_9b.hex_84.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_algebraMap___mem_Econ_e50aaa839a7f
import Theorems.hex_69.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_96a9e57559ee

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
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
def ConvAll (b : T.B) : Prop := ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB b) ρ
variable {T}
theorem ConvAll.add {a b : T.B} (ha : T.ConvAll a) (hb : T.ConvAll b) : T.ConvAll (a + b) :=
  fun ρ h0 h1 => (T.convergesAt_coeffB_add h0 h1 (ha ρ h0 h1) (hb ρ h0 h1)).1
theorem ConvAll.neg {a : T.B} (ha : T.ConvAll a) : T.ConvAll (-a) :=
  fun ρ h0 h1 => (T.convergesAt_coeffB_neg h0 h1 (ha ρ h0 h1)).1
theorem ConvAll.sub {a b : T.B} (ha : T.ConvAll a) (hb : T.ConvAll b) : T.ConvAll (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg
theorem ConvAll.mul {a b : T.B} (ha : T.ConvAll a) (hb : T.ConvAll b) : T.ConvAll (a * b) :=
  fun ρ h0 h1 => (T.convergesAt_coeffB_mul h0 h1 (ha ρ h0 h1) (hb ρ h0 h1)).1
theorem convAll_π_pow (c : ℕ) : T.ConvAll (algebraMap Γ T.B T.π ^ c) :=
  fun _ h0 _ => (gaussNorm_π_pow c h0).1
def ofAll (b : T.B) (hb : T.ConvAll b) (σ : Set.Ioo (0 : ℝ) 1) : T.RobbaExt σ :=
  ((⟨b, hb σ σ.2.1 σ.2.2⟩ : T.Econ σ) : T.RobbaExt σ)
theorem TeichFrob.convAll_toB (F : T.TeichFrob) {b : T.B} (hb : T.ConvAll b) :
    T.ConvAll (F.toB b) := F.convergesAt_toB_of_forall hb
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable (F : T.TeichFrob)
end TeichFrob
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable (F : T.TeichFrob)
theorem powRadius_le_self (σ : Set.Ioo (0 : ℝ) 1) : ((F.powRadius σ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ σ :=
  pow_le_of_le_one σ.2.1.le σ.2.2.le F.q_pos.ne'
def halvedRad (τ : Set.Ioo (0 : ℝ) 1) (N : ℕ) : Set.Ioc (0 : ℝ) τ :=
  ⟨τ * (1 / 2) ^ N, mul_pos τ.2.1 (by positivity),
    mul_le_of_le_one_right τ.2.1.le (pow_le_one₀ (by norm_num) (by norm_num))⟩
end TeichFrob
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable (F : T.TeichFrob)
end TeichFrob
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable (F : T.TeichFrob)
end TeichFrob
end TeichLift
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable (T) in

def πTilde : T.RobbaTilde := T.edagToTilde ⟨algebraMap Γ T.B T.π, T.Econ_le_Edag ⟨1 / 2, by norm_num, by norm_num⟩
  (T.algebraMap_π_mem_Econ _)⟩
namespace TeichFrob
variable (F : T.TeichFrob)
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


