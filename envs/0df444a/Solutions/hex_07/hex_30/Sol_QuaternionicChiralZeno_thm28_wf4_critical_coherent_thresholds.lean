-- Prove2me | solution 1 for QuaternionicChiralZeno.thm28_wf4_critical_coherent_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:59:27.764453+00:00
-- url     : https://prove2.me/submissions/55583579-2557-4aff-93dc-3c172dfbf430

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution :
    -- Isotropic (1,1) bare 2x2 and 4x4 (adding c^2 = 9 to (59/2)*(463/50) -> 27317 + 900 = 28217):
    (59 * 42 - 2 * 36 = 2 * 1203) ∧
    (1203 * 100 = 120300 ∧ 59 * 463 = 27317 ∧ 27317 + 9 * 100 = 28217) ∧
    -- Isotropic (1,1) 2-hop Schur 2x2 [[37/2, -15], [-15, 33]] and 4x4 (+900 -> 18031):
    (37 * 33 - 2 * 225 = 771) ∧
    (771 * 50 = 38550 ∧ 37 * 463 = 17131 ∧ 17131 + 9 * 100 = 18031) ∧
    -- Tricritical L (12, 25/3) bare 2x2:
    (1511 * 4068 - 2 * 1128 * 1128 = 3601980) ∧
    (3601980 * 50 = 180099000 ∧ 1511 * 463 = 699593) ∧
    -- Tricritical S (12, 25/3) bare 2x2:
    (1423 * 3375 - 2 * 1150 * 1150 = 2157625) ∧
    (2157625 * 50 = 107881250 ∧ 1423 * 463 = 658849) ∧
    -- Tricritical L & S 2-hop Schur 2x2:
    -- L: det = (137651*343596 - 2*121800^2) / (202*101) = 17451339600 / (202*101) -> / ((137651/202)*(463/50))
    (137651 * 343596 - 2 * 121800 * 121800 = 17625852996) ∧
    (17625852996 * 50 = 101 * 8725669800 ∧ 137651 * 463 = 63732413) ∧
    -- S: det = (133207*275825 - 2*121800^2) / (202*101)
    (133207 * 275825 - 2 * 121800 * 121800 = 7071340775) ∧
    (7071340775 * 50 = 101 * 3500663750 ∧ 133207 * 463 = 61674841) ∧
    -- Strict Short-Root Tighter Threshold in both bare and 2-hop Schur:
    (107881250 * 699593 < 180099000 * 658849) ∧
    (3500663750 * 63732413 < 8725669800 * 61674841) := by
  decide
