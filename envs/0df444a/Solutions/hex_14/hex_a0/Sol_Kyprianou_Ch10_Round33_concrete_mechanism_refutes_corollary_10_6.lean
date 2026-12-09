-- Prove2me | solution 1 for Kyprianou.Ch10.Round33.concrete_mechanism_refutes_corollary_10_6
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T20:00:37.370216+00:00
-- url     : https://prove2.me/submissions/afff4d43-0208-47d9-9e64-52b16c845f75

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_8b.hex_20.Thm_Kyprianou_Ch10_Grey_original106_fails_for_any_supercritical_witness
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
import Theorems.hex_14.hex_59.Thm_Kyprianou_Ch10_Round33_concrete_grey_tail_finite

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity extinctionProbability)

namespace Kyprianou.Ch10.Round33
theorem growth_of_quadratic_identity (T : Mechanism.Parameters)
    (hpsi : ∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) :
    MechanismGrows T := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [Filter.eventually_ge_atTop (Real.toNNReal (max b 0 + 3))] with theta htheta
  rw [hpsi theta]
  have hmax0 : (0:ℝ) ≤ max b 0 := le_max_right _ _
  have htheta' : max b 0 + 3 ≤ (theta:ℝ) := by
    have h1 : (Real.toNNReal (max b 0 + 3):ℝ) = max b 0 + 3 :=
      Real.coe_toNNReal _ (by linarith [hmax0])
    have h2 : (Real.toNNReal (max b 0 + 3):ℝ) ≤ (theta:ℝ) := by exact_mod_cast htheta
    linarith
  have htheta0 : (0:ℝ) ≤ (theta:ℝ) := theta.coe_nonneg
  have h2 : (2:ℝ) ≤ (theta:ℝ) := by linarith [hmax0]
  have hsub : max b 0 ≤ (theta:ℝ) - 2 := by linarith [hmax0]
  have hmul : 2 * max b 0 ≤ (theta:ℝ) * ((theta:ℝ) - 2) :=
    mul_le_mul h2 hsub (by linarith [hmax0]) htheta0
  calc
    b ≤ max b 0 := le_max_left _ _
    _ ≤ (theta:ℝ) * ((theta:ℝ) - 2) / 2 := by linarith
    _ = (theta:ℝ)^2 / 2 - (theta:ℝ) := by ring

theorem supercritical_of_quadratic_identity (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hpsi : ∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ))
    (hg : MechanismGrows T) : SupercriticalMechanism (Mechanism.psi T) := by
  obtain ⟨r, hr, hroot, hpos⟩ :=
    Kyprianou.Ch10.Grey.largest_mechanism_root_exists_and_tail_positive T hk hg
  have hr0 : 0 < r := by
    by_contra hn
    have hrz : r = 0 := le_antisymm (le_of_not_gt hn) r.2
    subst hrz
    have hone : (0 : Time) < 1 := by exact_mod_cast (show (0:ℝ) < 1 by norm_num)
    have h1 := hpos 1 hone
    rw [hpsi 1] at h1
    norm_num at h1
  have hrootpos : 0 < Progeny.rightmostRoot (Mechanism.psi T) := by
    rw [hroot]
    exact ENNReal.coe_pos.mpr hr0
  exact (Kyprianou.Ch10.Grey.positive_root_iff_supercritical T hk hg).mp hrootpos

theorem refutation_for_quadratic_mechanism :
    ∀ (Ω : Type) [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      T.killing = 0 →
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) →
      HasIdentifiedMechanism Y T →
      ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 := by
  intro Ω inst Y T hk hpsi hY
  have hg : MechanismGrows T := growth_of_quadratic_identity T hpsi
  have hs : SupercriticalMechanism (Mechanism.psi T) :=
    supercritical_of_quadratic_identity T hk hpsi hg
  have hG : GreyAtInfinity T :=
    Kyprianou.Ch10.Round33.concrete_grey_tail_finite T hk hpsi
  exact Kyprianou.Ch10.Grey.original106_fails_for_any_supercritical_witness Y T hY hk hg hG hs

end Kyprianou.Ch10.Round33

theorem solution :
    ∀ (Ω : Type) [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      T.killing = 0 →
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) →
      HasIdentifiedMechanism Y T →
      ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 := by
  exact Kyprianou.Ch10.Round33.refutation_for_quadratic_mechanism
