-- Prove2me | solution 1 for ConvexBodyAffineGeometry.choose_sym_aux
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:47:12.887178+00:00
-- url     : https://prove2.me/submissions/30fe79d0-00d8-46ce-b085-2a358e99cb73

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_69.hex_1c.Thm_ConvexBodyAffineGeometry_choose_base_laws

open ConvexBodyAffineGeometry

theorem solution : ∀ N r, r ≤ N → choose N r = choose N (N - r)
  | 0, r, hr => by
    have : r = 0 := by omega
    subst this; rfl
  | N + 1, 0, _ => by
    simp only [Nat.sub_zero]
    rw [choose_base_laws.1 (N + 1), choose_base_laws.2.1 (N + 1)]
  | N + 1, r + 1, hr => by
    by_cases htop : r + 1 = N + 1
    · rw [htop, Nat.sub_self, choose_base_laws.2.1 (N + 1), choose_base_laws.1 (N + 1)]
    · have hrN : r < N := by omega
      have hsub1 : N + 1 - (r + 1) = (N - r - 1) + 1 := by omega
      rw [hsub1]
      simp only [choose]
      have h1 := solution N r (by omega)
      have h2 := solution N (r + 1) (by omega)
      have heq1 : N - (r + 1) = N - r - 1 := by omega
      have heq2 : N - r = (N - r - 1) + 1 := by omega
      rw [heq1] at h2
      rw [heq2] at h1
      omega
