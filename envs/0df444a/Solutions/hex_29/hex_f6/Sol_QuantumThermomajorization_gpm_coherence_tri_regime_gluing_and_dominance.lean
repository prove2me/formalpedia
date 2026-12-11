-- Prove2me | solution 1 for QuantumThermomajorization.gpm_coherence_tri_regime_gluing_and_dominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:28:45.180931+00:00
-- url     : https://prove2.me/submissions/796b8972-9cf6-4b38-ad02-615827db8344

import Theorems.hex_4d.hex_cd.Thm_QuantumThermomajorization_sq_nonneg_int

open QuantumThermomajorization

theorem solution (ga gb M : Int)
    (hgt : gb < ga) :
    -- At M = H = 2*ga*gb/(ga+gb), cleared (ga - M)*(M - gb) equals ga*gb*(ga - gb)^2 / (ga+gb)^2:
    ((ga + gb) * ga - 2 * ga * gb) * (2 * ga * gb - (ga + gb) * gb)
      = ga * gb * ((ga - gb) * (ga - gb)) ∧
    -- At M = A = (ga + gb)/2, cleared 4*(ga - M)*(M - gb) = (ga - gb)^2:
    (2 * ga - (ga + gb)) * ((ga + gb) - 2 * gb) = (ga - gb) * (ga - gb) ∧
    -- Globally for all M: 4*(ga - M)*(M - gb) <= (ga - gb)^2 (so branch 2 <= G/(2*g_k)):
    (ga - gb) * (ga - gb) - 4 * (ga - M) * (M - gb)
      = (2 * M - (ga + gb)) * (2 * M - (ga + gb)) ∧
    4 * (ga - M) * (M - gb) ≤ (ga - gb) * (ga - gb) ∧
    -- And (M/(2*gk))^2 - (branch 2)^2 >= 0 with exact factorization:
    M * M * ((ga - gb) * (ga - gb)) - 4 * ga * gb * (ga - M) * (M - gb)
      = (M * (ga + gb) - 2 * ga * gb) * (M * (ga + gb) - 2 * ga * gb) ∧
    4 * ga * gb * (ga - M) * (M - gb) ≤ M * M * ((ga - gb) * (ga - gb)) ∧
    0 < ga - gb := by
  have hsq1 : 0 ≤ (2 * M - (ga + gb)) * (2 * M - (ga + gb)) := sq_nonneg_int (2 * M - (ga + gb))
  have hsq2 : 0 ≤ (M * (ga + gb) - 2 * ga * gb) * (M * (ga + gb) - 2 * ga * gb) :=
    sq_nonneg_int (M * (ga + gb) - 2 * ga * gb)
  have hid3 : (ga - gb) * (ga - gb) - 4 * (ga - M) * (M - gb)
      = (2 * M - (ga + gb)) * (2 * M - (ga + gb)) := by grind
  have hid5 : M * M * ((ga - gb) * (ga - gb)) - 4 * ga * gb * (ga - M) * (M - gb)
      = (M * (ga + gb) - 2 * ga * gb) * (M * (ga + gb) - 2 * ga * gb) := by grind
  exact ⟨by grind, by grind, hid3, by omega, hid5, by omega, by omega⟩
