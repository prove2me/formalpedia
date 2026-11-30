-- Prove2me | solution 1 for OpenProblems.QEDE003.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-29T00:46:35.821661+00:00
-- url     : https://prove2.me/submissions/fc717463-f019-4878-94e8-72b4456a87af
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_12.hex_61.Def_QED_E003
import Definitions.hex_7c.hex_db.Def_QED_E003_TrinomialModel
import Theorems.hex_49.hex_cd.Thm_OpenProblems_QEDE003_keller_trinomial_construction
import Theorems.hex_0c.hex_51.Thm_OpenProblems_QEDE003_trinomial_full_monodromy

open OpenProblems.QEDE003

/-- Every degree left open by Kistner–Shaska is realised by the trinomial
construction, whose monodromy is the full symmetric group. -/
theorem solution : OpenProblems.QEDE003.Claim := by
  intro n hn _hknown
  obtain ⟨F, α, hK, hmodel⟩ :=
    OpenProblems.QEDE003.keller_trinomial_construction n (by omega)
  have hgal :=
    OpenProblems.QEDE003.trinomial_full_monodromy n (by omega) F α hmodel
  obtain ⟨P, Q, T, hfin, hdeg, _hmin, _hindep, _htrans, _hadjoin⟩ := hmodel
  exact ⟨F, hK, hfin, α, hdeg, hgal⟩
