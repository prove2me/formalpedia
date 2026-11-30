-- Prove2me | solution 1 for OAI.LipschitzCounterexample.SeparatingStages.support_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T19:43:24.668906+00:00
-- url     : https://prove2.me/submissions/a56b53f5-c8d4-4b5f-94f6-b357d620f9cb

import Mathlib
import Definitions.hex_35.hex_5d.Def_LipschitzEquivalence
import Definitions.hex_13.hex_4b.Def_OAI_Analysis_LipschitzEquivalence_FreeSpace
import Definitions.hex_fa.hex_a4.Def_OAI_Analysis_LipschitzEquivalence_NullSequences
import Definitions.hex_00.hex_9e.Def_OAI_Analysis_LipschitzEquivalence_WeightedGraph
import Definitions.hex_b6.hex_47.Def_OAI_Analysis_LipschitzEquivalence_Schur
import Definitions.hex_99.hex_da.Def_OAI_Analysis_LipschitzEquivalence_WeakSums
import Definitions.hex_9f.hex_3e.Def_OAI_Analysis_LipschitzEquivalence_GraphObstruction
import Definitions.hex_0b.hex_9c.Def_OAI_Analysis_LipschitzEquivalence_Localization
import Definitions.hex_ab.hex_21.Def_OAI_Analysis_LipschitzEquivalence_GraphEquivalence
import Definitions.hex_76.hex_2b.Def_OAI_Analysis_LipschitzEquivalence_HilbertDecomposition
import Definitions.hex_6b.hex_6a.Def_OAI_Analysis_LipschitzEquivalence_InverseTails
import Definitions.hex_29.hex_3b.Def_OAI_Analysis_LipschitzEquivalence_SlotRadii
import Definitions.hex_d5.hex_c0.Def_OAI_Analysis_LipschitzEquivalence_GraphEmbedding
import Definitions.hex_19.hex_dc.Def_OAI_Analysis_LipschitzEquivalence_RadialBudget
import Definitions.hex_f5.hex_cb.Def_OAI_Analysis_LipschitzEquivalence_SlotBudget
import Definitions.hex_3a.hex_37.Def_OAI_Analysis_LipschitzEquivalence_BanachAssembly
import Definitions.hex_24.hex_05.Def_OAI_Analysis_LipschitzEquivalence_GlobalInverse
import Definitions.hex_d4.hex_40.Def_OAI_Analysis_LipschitzEquivalence_MovingSlots
import Definitions.hex_9d.hex_ae.Def_OAI_Analysis_LipschitzEquivalence_FiniteApproximants
import Definitions.hex_cb.hex_84.Def_OAI_Analysis_LipschitzEquivalence_SeparatingCoordinates

open OAI OAI.LipschitzCounterexample OAI.LipschitzCounterexample.SeparatingStages
universe uIndex uOtherIndex
open scoped BigOperators InnerProductSpace Topology ENNReal


theorem solution {k : ℕ} (hk : 0 < k) {s t : CubeSpace k} (j : Fin k)
    (hst : 2/(k : ℝ) < |s j-t j|) (a : Label k) :
    normalized k s a = 0 ∨ normalized k t a = 0 := by
  by_contra hne
  push_neg at hne
  obtain ⟨h1, h2⟩ := hne
  have key : ∀ u : CubeSpace k, normalized k u a ≠ 0 → |(k:ℝ) * u j - ((a j : ℤ) : ℝ)| < 1 := by
    intro u hu
    have hG : G k u a ≠ 0 := by
      intro h0
      apply hu
      change ‖G k u‖⁻¹ * G k u a = 0
      rw [h0, mul_zero]
    rw [G_apply] at hG
    have hpj : psi ((k:ℝ) * u j - ((a j : ℤ) : ℝ)) ≠ 0 :=
      fun h0 => hG (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hnn : 0 ≤ psi ((k:ℝ) * u j - ((a j : ℤ) : ℝ)) := expNegInvGlue.nonneg _
    exact psi_pos_iff.mp (lt_of_le_of_ne hnn (Ne.symm hpj))
  have hs := key s h1
  have ht := key t h2
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have h3 : |(k:ℝ) * (s j - t j)| < 2 := by
    calc |(k:ℝ) * (s j - t j)|
        = |((k:ℝ) * s j - ((a j : ℤ) : ℝ)) - ((k:ℝ) * t j - ((a j : ℤ) : ℝ))| := by ring_nf
      _ ≤ |(k:ℝ) * s j - ((a j : ℤ) : ℝ)| + |(k:ℝ) * t j - ((a j : ℤ) : ℝ)| := abs_sub _ _
      _ < 2 := by linarith
  rw [abs_mul, abs_of_pos hkpos] at h3
  rw [div_lt_iff₀ hkpos] at hst
  linarith

