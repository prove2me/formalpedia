-- Prove2me | Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
-- name    : GroundTheory_PAdicHodge_ExtRobbaEigen
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T20:15:38.707363+00:00
-- url     : https://prove2.me/theorems/310f6d18-9b47-5465-a970-e3907870d9dc
-- title:
--   Ext Robba Eigen
-- statement:
--   Definitions and structural lemmas for Ext Robba Eigen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Theorems.hex_65.hex_95.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_twistFrob_le
import Theorems.hex_06.hex_99.Thm_GroundTheory_PAdicHodge_TeichLift_algebraMap_teich_mem_Econ
import Theorems.hex_f3.hex_2d.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Econ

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
theorem convAll_algebraMap_teich (c : L) : T.ConvAll (algebraMap Γ T.B (T.teich c)) := fun r h0 h1 =>
  T.mem_Econ.1 (T.algebraMap_teich_mem_Econ c ⟨r, h0, h1⟩)
namespace TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
abbrev twistDiff {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)
    (w : Fin n → T.RobbaExt ρ) : Fin n → T.RobbaExt (F.powRadius ρ) :=
  F.twistFrob A N ρ (F.powRadius_le_self ρ) w - fun i => T.res (F.powRadius_le_self ρ) (w i)
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable (F : T.TeichFrob) {n : ℕ}
def radSeq (ρ : Set.Ioo (0 : ℝ) 1) : ℕ → Set.Ioo (0 : ℝ) 1
  | 0 => ρ
  | t + 1 => F.powRadius (radSeq ρ t)
theorem radSeq_succ_le (ρ : Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    (F.radSeq ρ (t + 1) : ℝ) ≤ F.radSeq ρ t :=
  F.powRadius_le_self _
theorem radSeq_le (ρ : Set.Ioo (0 : ℝ) 1) (t : ℕ) : (F.radSeq ρ t : ℝ) ≤ ρ := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (F.radSeq_succ_le ρ t).trans ih
def phiIter {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)
    (w : Fin n → T.RobbaExt ρ) : (t : ℕ) → Fin n → T.RobbaExt (F.radSeq ρ t)
  | 0 => w
  | t + 1 => F.twistFrob A N (F.radSeq ρ t) (F.radSeq_le ρ (t + 1)) (phiIter A N w t)
variable {F}
def SeqSmall {τ : Set.Ioo (0 : ℝ) 1} (x : ℕ → Fin n → T.RobbaExt τ) (r : Set.Ioc (0 : ℝ) τ) : Prop :=
  ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ i, T.extNorm τ r (x J i) ≤ ε
def SeqCauchy {τ : Set.Ioo (0 : ℝ) 1} (x : ℕ → Fin n → T.RobbaExt τ) (r : Set.Ioc (0 : ℝ) τ) :
    Prop :=
  ∀ ε > 0, ∃ J₀, ∀ J ≥ J₀, ∀ K ≥ J₀, ∀ i, T.extNorm τ r (x J i - x K i) ≤ ε
variable {ρ : Set.Ioo (0 : ℝ) 1} (A : Matrix (Fin n) (Fin n) (T.RobbaExt ρ)) (N : ℕ)
theorem twistFrob_small {τ : Set.Ioo (0 : ℝ) 1}
    (hτ : ((F.powRadius τ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ) (r : Set.Ioc (0 : ℝ) τ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ w : Fin n → T.RobbaExt τ, (∀ j, T.extNorm τ r (w j) ≤ δ) →
      ∀ i, T.extNorm (F.powRadius τ) (F.powRad r) (F.twistFrob A N τ hτ w i) ≤ ε := by
  set s : Set.Ioc (0 : ℝ) ρ := ⟨_, (F.powRad r).2.1, (F.powRad r).2.2.trans hτ⟩
  set K : ℝ := ∑ i, ∑ j, T.extNorm ρ s (A i j) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => T.extNorm_nonneg _ _
  have hKA : ∀ i j, T.extNorm ρ s (A i j) ≤ K := fun i j =>
    (Finset.single_le_sum (f := fun j => T.extNorm ρ s (A i j))
      (fun j _ => T.extNorm_nonneg _ _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, T.extNorm ρ s (A i j))
      (fun i _ => Finset.sum_nonneg fun j _ => T.extNorm_nonneg _ _) (Finset.mem_univ i))
  set c0 : ℝ := (((r : ℝ) ^ p ^ F.a) ^ N)⁻¹ * (K + 1) with hc0
  have hc00 : 0 < c0 := mul_pos (inv_pos.2 (pow_pos (pow_pos r.2.1 _) _)) (by linarith)
  refine ⟨min 1 (ε / c0), lt_min one_pos (div_pos hε hc00), fun w hw i => ?_⟩
  set δ := min 1 (ε / c0)
  have hδ0 : 0 ≤ δ := le_min zero_le_one (div_pos hε hc00).le
  have hwq : ∀ j, T.extNorm τ r (w j) ^ p ^ F.a ≤ δ := fun j =>
    (pow_le_pow_left₀ (T.extNorm_nonneg _ _) (hw j) _).trans
      (pow_le_of_le_one hδ0 (min_le_left _ _) F.q_pos.ne')
  refine (extNorm_twistFrob_le A N hτ w r hK0 hδ0 (fun i j => hKA i j) hwq i).trans ?_
  calc (((r : ℝ) ^ p ^ F.a) ^ N)⁻¹ * (K * δ) ≤ (((r : ℝ) ^ p ^ F.a) ^ N)⁻¹ * ((K + 1) * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hδ0)
          (inv_nonneg.2 (pow_nonneg (pow_nonneg r.2.1.le _) _))
    _ = c0 * δ := by rw [hc0]; ring
    _ ≤ c0 * (ε / c0) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc00.le
    _ = ε := by field_simp
theorem SeqSmall.twistFrob {τ : Set.Ioo (0 : ℝ) 1}
    (hτ : ((F.powRadius τ : Set.Ioo (0 : ℝ) 1) : ℝ) ≤ ρ) {x : ℕ → Fin n → T.RobbaExt τ}
    {r : Set.Ioc (0 : ℝ) τ} (hx : SeqSmall x r) :
    SeqSmall (fun J => F.twistFrob A N τ hτ (x J)) (F.powRad r) := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := twistFrob_small A N hτ r hε
  obtain ⟨J₀, hJ₀⟩ := hx δ hδ
  exact ⟨J₀, fun J hJ i => h (x J) (hJ₀ J hJ) i⟩
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge
namespace GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace TeichFrob
variable {F : T.TeichFrob} {n : ℕ}
end TeichFrob
end TeichLift
end GroundTheory.PAdicHodge


