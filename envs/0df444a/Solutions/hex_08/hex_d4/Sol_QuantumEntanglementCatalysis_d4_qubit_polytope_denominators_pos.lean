-- Prove2me | solution 1 for QuantumEntanglementCatalysis.d4_qubit_polytope_denominators_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:32:12.873468+00:00
-- url     : https://prove2.me/submissions/ac563557-f8c3-42fc-a7fe-38101bb0adda

theorem solution (p1 p2 p3 p4 q1 q2 q3 q4 : Int)
    (hp14 : p4 ≤ p1) (hp34 : p4 ≤ p3) (hq4 : 0 ≤ q4) (h1 : p1 < q1)
    (h2 : q1 + q2 < p1 + p2) (h4 : q4 < p4) (hsum : p1 + p2 + p3 + p4 = q1 + q2 + q3 + q4) :
    0 < q1 ∧
    0 < q1 - p1 ∧
    0 < (p1 + p2) - (q1 + q2) ∧
    0 < p3 + p4 - q4 ∧
    (q3 + q4) - (p3 + p4) = (p1 + p2) - (q1 + q2) := by
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩
