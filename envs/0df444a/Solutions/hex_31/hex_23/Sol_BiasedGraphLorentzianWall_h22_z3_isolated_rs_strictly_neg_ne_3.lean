-- Prove2me | solution 1 for BiasedGraphLorentzianWall.h22_z3_isolated_rs_strictly_neg_ne_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:02:23.047355+00:00
-- url     : https://prove2.me/submissions/e9011aaf-9ba2-483b-812a-65bbaa3ba933

theorem solution
    (a d : Int) (ha : a > 0) (hne : a ≠ 3 * d) :
    -(16 * a * a * (3 * d - a) * (3 * d - a) * (3 * d - a) * (3 * d - a)) < 0 := by
  have ha2 : a * a > 0 := Int.mul_pos ha ha
  have hdiff : (3 * d - a) * (3 * d - a) > 0 := by
    have hcases : 3 * d - a > 0 ∨ 3 * d - a < 0 := by omega
    rcases hcases with hp | hn
    · exact Int.mul_pos hp hp
    · have hp : -(3 * d - a) > 0 := by omega
      have hsq : (-(3 * d - a)) * (-(3 * d - a)) > 0 := Int.mul_pos hp hp
      have heq : (3 * d - a) * (3 * d - a) = (-(3 * d - a)) * (-(3 * d - a)) := by grind
      omega
  have hdiff4 : (3 * d - a) * (3 * d - a) * ((3 * d - a) * (3 * d - a)) > 0 :=
    Int.mul_pos hdiff hdiff
  have hprod : a * a * ((3 * d - a) * (3 * d - a) * ((3 * d - a) * (3 * d - a))) > 0 :=
    Int.mul_pos ha2 hdiff4
  have h16 : 16 * a * a * (3 * d - a) * (3 * d - a) * (3 * d - a) * (3 * d - a)
      = 16 * (a * a * ((3 * d - a) * (3 * d - a) * ((3 * d - a) * (3 * d - a)))) := by
    grind
  omega
