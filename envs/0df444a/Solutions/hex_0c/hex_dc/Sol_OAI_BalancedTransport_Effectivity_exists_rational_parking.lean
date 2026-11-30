-- Prove2me | solution 1 for OAI.BalancedTransport.Effectivity.exists_rational_parking
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T06:05:46.448994+00:00
-- url     : https://prove2.me/submissions/871e7c2f-308c-4bf2-a045-f698f3d6ae16

import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity
import Definitions.hex_2a.hex_63.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FieldBounds
import Definitions.hex_1d.hex_b4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompactFamilies
import Definitions.hex_93.hex_f1.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ResidualRegularity
import Definitions.hex_7d.hex_ed.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RhoAlgorithms
import Definitions.hex_ed.hex_de.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveLog
import Definitions.hex_b8.hex_1b.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericPrograms
import Definitions.hex_6b.hex_20.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ComputabilityRules
import Definitions.hex_17.hex_b0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_MachineRecursion
import Definitions.hex_23.hex_96.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FiniteSimulator
import Definitions.hex_46.hex_f6.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_UniversalInput
import Definitions.hex_50.hex_45.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericBounds
import Definitions.hex_62.hex_61.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericEvaluation
import Definitions.hex_97.hex_cc.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericDifferentiation
import Definitions.hex_1c.hex_4c.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericScopes
import Definitions.hex_be.hex_f6.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericJets
import Definitions.hex_bf.hex_d5.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericAlgebra
import Definitions.hex_54.hex_c7.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Elementary
import Definitions.hex_71.hex_72.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EnergyCurve
import Definitions.hex_48.hex_07.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Sobolev
import Definitions.hex_da.hex_26.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EnergySlice
import Definitions.hex_8e.hex_5c.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Loading
import Definitions.hex_9a.hex_0d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Periodic
import Definitions.hex_51.hex_4a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Motion
import Definitions.hex_ca.hex_79.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Parking
import Definitions.hex_24.hex_5d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Deformation
import Definitions.hex_0a.hex_7e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryMotion
import Definitions.hex_71.hex_1f.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryCalculus

open OAI OAI.BalancedTransport OAI.BalancedTransport.Effectivity
open BalancedTransport.Geometry Set
variable {ι : Type*} [Fintype ι]


theorem solution (a b : ι → Space) {D R : ℝ} (hD : 0 ≤ D) :
    RationalConstant D → RationalConstant R →
    ∃ p : ι → Space, RationalCenters p ∧
      (∀ i j, D < |a i 0 - p j 0|) ∧
      (∀ i j, D < |b i 0 - p j 0|) ∧
      (∀ i j, i ≠ j → D < |p i 0 - p j 0|) ∧
      (∀ i, 2 + R < p i 0) := by
  intro _ _
  obtain ⟨K, hK⟩ := exists_nat_gt (D + |R| + 2 + ∑ i, |a i 0| + ∑ i, |b i 0|)
  have hsa : ∀ i, |a i 0| ≤ ∑ j, |a j 0| := fun i =>
    Finset.single_le_sum (f := fun j => |a j 0|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hsb : ∀ i, |b i 0| ≤ ∑ j, |b j 0| := fun i =>
    Finset.single_le_sum (f := fun j => |b j 0|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hsa0 : 0 ≤ ∑ j, |a j 0| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hsb0 : 0 ≤ ∑ j, |b j 0| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  let idx : ι → ℕ := fun i => (Fintype.equivFin ι i).val
  let p : ι → Space := fun i => ![(K:ℝ) * ((idx i : ℝ) + 1), 0, 0]
  have hp0 : ∀ i, p i 0 = K * ((idx i : ℝ) + 1) := fun i => rfl
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hRa := le_abs_self R
  have hRb := abs_nonneg R
  have hpK : ∀ i, (K:ℝ) ≤ p i 0 := by
    intro i; rw [hp0]
    have : (0:ℝ) ≤ idx i := Nat.cast_nonneg _
    nlinarith
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    fin_cases k
    · exact ⟨(K:ℚ) * ((idx i : ℚ) + 1), by simp [p]⟩
    · exact ⟨0, by simp [p]⟩
    · exact ⟨0, by simp [p]⟩
  · intro i j
    have h1 := hsa i
    have h2 := hpK j
    have h3 := le_abs_self (a i 0)
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  · intro i j
    have h1 := hsb i
    have h2 := hpK j
    have h3 := le_abs_self (b i 0)
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  · intro i j hij
    have hne : idx i ≠ idx j := fun h => hij ((Fintype.equivFin ι).injective (Fin.ext h))
    rw [hp0, hp0]
    have he : (K:ℝ) * ((idx i : ℝ) + 1) - K * ((idx j : ℝ) + 1) = K * ((idx i : ℝ) - idx j) := by ring
    rw [he, abs_mul, abs_of_nonneg hK0]
    have h1 : (1:ℝ) ≤ |(idx i : ℝ) - idx j| := by
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : (idx i : ℝ) + 1 ≤ idx j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have : (idx j : ℝ) + 1 ≤ idx i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    nlinarith
  · intro i
    have := hpK i
    linarith

