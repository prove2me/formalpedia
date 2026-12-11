-- Prove2me | solution 1 for NevoPeevaHallEngine.globalMin_inter_and_lowLevel_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:58:16.309656+00:00
-- url     : https://prove2.me/submissions/ab97a627-89d2-4e36-ba88-fbb388ff83cd

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_73.hex_d9.Thm_NevoPeevaHallEngine_hallDefect_indep_meet_join_le
import Theorems.hex_1a.hex_9a.Thm_NevoPeevaHallEngine_indepJoin_isIndep
import Theorems.hex_08.hex_c6.Thm_NevoPeevaHallEngine_indepMeet_isIndep

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat)
    (K0 Z : Fin n → Bool) (μ : Int)
    (hK0 : IsGlobalMinimizer G a K0 μ) (hZ : IsIndep G Z) :
    IsIndep G (indepMeet Z K0) ∧
    hallDefect G a (indepMeet Z K0) ≤ hallDefect G a Z ∧
    (hallDefect G a Z = μ →
      IsGlobalMinimizer G a (indepMeet Z K0) μ ∧ IsGlobalMinimizer G a (indepJoin G Z K0) μ) := by
  have hM : IsIndep G (indepMeet Z K0) := indepMeet_isIndep G Z K0 hZ
  have hJ : IsIndep G (indepJoin G Z K0) := indepJoin_isIndep G Z K0 hZ hK0.1
  have hineq := hallDefect_indep_meet_join_le G a Z K0 hZ hK0.1
  have hJ_ge : μ ≤ hallDefect G a (indepJoin G Z K0) := hK0.2.2 _ hJ
  have hM_ge : μ ≤ hallDefect G a (indepMeet Z K0) := hK0.2.2 _ hM
  have hK0_eq : hallDefect G a K0 = μ := hK0.2.1
  refine ⟨hM, by omega, fun hZeq => ⟨⟨hM, by omega, hK0.2.2⟩, ⟨hJ, by omega, hK0.2.2⟩⟩⟩
