-- Prove2me | Definitions.hex_ba.hex_ab.Def_QStab_Sec9_Cell_Interface
-- name    : QStab_Sec9_Cell_Interface
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T00:57:08.793994+00:00
-- url     : https://prove2.me/theorems/baabf52b-3023-5f95-812c-ef0725d49b4d
-- title:
--   Section-9 cell interface: the ten Section-9 correlation cells and the membership predicate InCell
-- statement:
--   The ten Section-9 correlation cells of the symmetric q-stability proof, ported from the upstream Lean release (file QStab/Stage2/Defs.lean:94-239).  A cell carries the r-range [r0, r1] of the profile variable r = D rho, the parameters alpha, Lambda, mu, the dyadic delta-range [d0, d1], and the twelve profile coefficients 10^9 c_j.  InCell c rho says that rho is in (0,1) and that D rho lies in the cell r-range.  The numbers are the ROWS and COEFS tables of upstream induction.py.
-- source:
--   google-research/symmetric-q-stability-lean @ d891d0d792fccc54fb9d4cd7a61ac6756678141d (Apache-2.0); Javanmard-Mirrokni-Woodruff, arXiv:2612.11578, Section 9.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec

set_option autoImplicit false

namespace QStab.Sec9.Cells

open SymQStab.Spec (D)

structure Cell where
  /-- left end of the `r`-range -/
  r0 : ℚ
  /-- right end of the `r`-range -/
  r1 : ℚ
  /-- `alpha` -/
  alpha : ℚ
  /-- `Lambda` -/
  Lam : ℚ
  /-- `mu` -/
  mu : ℚ
  /-- left end of the `delta`-range -/
  d0 : ℚ
  /-- right end of the `delta`-range -/
  d1 : ℚ
  /-- the twelve profile coefficients `10^9 c_{j+1}` -/
  coef : Fin 12 → ℤ

/-- Cell 0: `induction.py` `ROWS[0]` = ('1.1139', '1.1270', '.681', '1.091', '.20414',
'15/1024', '77/4096'), `COEFS[0]` (upstream `QStab/Stage2/Defs.lean:114`). -/
def cell0 : Cell where
  r0 := 11139 / 10000
  r1 := 11270 / 10000
  alpha := 681 / 1000
  Lam := 1091 / 1000
  mu := 20414 / 100000
  d0 := 15 / 1024
  d1 := 77 / 4096
  coef := ![264670981, 228606882, -5719068, 89920525, 1152315223, -812498686, -3429772965, 4540961293,
    4303981751, -6904162262, -1667199233, 3615317480]

/-- Cell 1: `ROWS[1]` = ('1.1270', '1.1550', '.667', '1.127', '.20498', '19/1024', '59/2048'). -/
def cell1 : Cell where
  r0 := 11270 / 10000
  r1 := 11550 / 10000
  alpha := 667 / 1000
  Lam := 1127 / 1000
  mu := 20498 / 100000
  d0 := 19 / 1024
  d1 := 59 / 2048
  coef := ![285332075, 224439952, 48108221, 230688361, 757734549, -1066550367, -2141352413, 4407304257,
    2720213240, -6302691559, -964876438, 3291007765]

/-- Cell 2: `ROWS[2]` = ('1.1550', '1.2000', '.634', '1.248', '.20755', '117/4096', '209/4096'). -/
def cell2 : Cell where
  r0 := 11550 / 10000
  r1 := 12000 / 10000
  alpha := 634 / 1000
  Lam := 1248 / 1000
  mu := 20755 / 100000
  d0 := 117 / 4096
  d1 := 209 / 4096
  coef := ![328079478, 204663299, 145262260, 710739422, 57069301, -2495675384, 366988746, 6137658204,
    -675712181, -6926286156, 670919798, 3251353580]

/-- Cell 3: `ROWS[3]` = ('1.2000', '1.2600', '.609', '1.227', '.20877', '13/256', '391/4096'). -/
def cell3 : Cell where
  r0 := 12000 / 10000
  r1 := 12600 / 10000
  alpha := 609 / 1000
  Lam := 1227 / 1000
  mu := 20877 / 100000
  d0 := 13 / 256
  d1 := 391 / 4096
  coef := ![408490111, 258943480, 145052956, 552585619, 188894730, -1676807553, 484719146, 4652531082,
    -1143338639, -5626654164, 1096119584, 2912417237]

/-- Cell 4: `ROWS[4]` = ('1.2600', '1.3050', '.577', '1.226', '.20991', '195/2048', '37/256'). -/
def cell4 : Cell where
  r0 := 12600 / 10000
  r1 := 13050 / 10000
  alpha := 577 / 1000
  Lam := 1226 / 1000
  mu := 20991 / 100000
  d0 := 195 / 2048
  d1 := 37 / 256
  coef := ![480803907, 341086560, 248731597, 429456150, -138236335, -1066535258, 1865641547, 3921619034,
    -3254130389, -5472990391, 2398894516, 3273669600]

/-- Cell 5: `ROWS[5]` = ('1.3050', '1.3330', '.559', '1.207', '.21050', '591/4096', '759/4096'). -/
def cell5 : Cell where
  r0 := 13050 / 10000
  r1 := 13330 / 10000
  alpha := 559 / 1000
  Lam := 1207 / 1000
  mu := 21050 / 100000
  d0 := 591 / 4096
  d1 := 759 / 4096
  coef := ![527048118, 399019768, 352504423, 420696519, -438787892, -909118217, 2926976775, 3903778879,
    -4732003696, -5733790294, 3317057392, 3658212902]

/-- Cell 6: `ROWS[6]` = ('1.3330', '1.3500', '.538', '1.218', '.21128', '379/2048', '221/1024'). -/
def cell6 : Cell where
  r0 := 13330 / 10000
  r1 := 13500 / 10000
  alpha := 538 / 1000
  Lam := 1218 / 1000
  mu := 21128 / 100000
  d0 := 379 / 2048
  d1 := 221 / 1024
  coef := ![552295655, 432433998, 383845433, 370082405, -406372575, -479870138, 2968547181, 2978238071,
    -4895357858, -4816778242, 3552162501, 3436627211]

/-- Cell 7: `ROWS[7]` = ('1.3500', '1.3560', '.524', '1.227', '.21161', '883/4096', '933/4096'). -/
def cell7 : Cell where
  r0 := 13500 / 10000
  r1 := 13560 / 10000
  alpha := 524 / 1000
  Lam := 1227 / 1000
  mu := 21161 / 100000
  d0 := 883 / 4096
  d1 := 933 / 4096
  coef := ![564695852, 449919573, 392577756, 346962528, -300565912, -213264491, 2694153254, 2290986335,
    -4537947575, -3981628016, 3438529936, 3113854368]

/-- Cell 8: `ROWS[8]` = ('1.3560', '1.3610', '.519', '1.229', '.21160', '233/1024', '977/4096'). -/
def cell8 : Cell where
  r0 := 13560 / 10000
  r1 := 13610 / 10000
  alpha := 519 / 1000
  Lam := 1229 / 1000
  mu := 21160 / 100000
  d0 := 233 / 1024
  d1 := 977 / 4096
  coef := ![570057005, 456345581, 393192664, 336942586, -247489835, -106651842, 2548375382, 2007949555,
    -4352099493, -3635024282, 3376964421, 2981241909]

/-- Cell 9: `ROWS[9]` = ('1.3610', '1.3635', '.515', '1.231', '.21156', '61/256', '125/512'). -/
def cell9 : Cell where
  r0 := 13610 / 10000
  r1 := 13635 / 10000
  alpha := 515 / 1000
  Lam := 1231 / 1000
  mu := 21156 / 100000
  d0 := 61 / 256
  d1 := 125 / 512
  coef := ![573657000, 461015649, 394068223, 334003193, -201710554, -47723910, 2418076060, 1842081436,
    -4184364350, -3417715265, 3319712332, 2897080115]

/-- The ten cells (upstream `QStab/Stage2/Defs.lean:234`). -/
def cell : Fin 10 → Cell :=
  ![cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9]

/-- `rho` belongs to the cell `c`: `0 < rho < 1` and `r = D rho` lies in
`[r0, r1]` (upstream `QStab/Stage2/Defs.lean:238`, `InCell`). -/
def InCell (c : Cell) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ (c.r0 : ℝ) ≤ D ρ ∧ D ρ ≤ (c.r1 : ℝ)


end QStab.Sec9.Cells


