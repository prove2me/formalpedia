-- Prove2me | solution 1 for P03_ThreeOutputParity
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:37:57.717093+00:00
-- url     : https://prove2.me/submissions/ebbbd5ca-3aea-4e0d-8daa-966709e19751

import Definitions.hex_34.hex_91.Def_P03_ThreeOutputParityModel

namespace P13A.P03

theorem parity_iff (x : Columns) (n : Nat) : x.parity n ↔ x.meets n := by
  simp [Columns.parity, Bits, Prod.forall, Bool.forall_bool, Columns.weight, dot, Columns.meets,
    and_assoc]

/-- For minimum parity weight 4k+1, the three-mask incidence bound improves
    the plain seven-weight average by one. -/
theorem lower (x : Columns) (k : Nat) (h : x.meets (4*k+1)) :
    7*k+3 ≤ x.total := by
  rcases x with ⟨z,a,b,c,d,e,f,g⟩
  simp only [Columns.meets] at h
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7⟩
  simp only [Columns.total]
  by_cases hn : 7*k+3 ≤ z+a+b+c+d+e+f+g
  · exact hn
  · have e1 : (a+c+e+g)+(a+b+e+f)+(a+c+d+f)+(a+b+d+g) =
        2*(a+(a+b+c+d+e+f+g)) := by omega
    have e2 : (b+c+f+g)+(a+b+e+f)+(b+c+d+e)+(a+b+d+g) =
        2*(b+(a+b+c+d+e+f+g)) := by omega
    have e4 : (d+e+f+g)+(a+c+d+f)+(b+c+d+e)+(a+b+d+g) =
        2*(d+(a+b+c+d+e+f+g)) := by omega
    omega

theorem sharp (k : Nat) :
    (construction k).meets (4*k+1) ∧ (construction k).total = 7*k+3 := by
  unfold construction
  constructor
  · simp only [Columns.meets]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · simp only [Columns.total]
    omega

end P13A.P03

open P13A.P03

theorem solution : P13A.P03.Statement := by
  refine ⟨parity_iff, ?_⟩
  intro k
  exact ⟨fun x h => lower x k ((parity_iff x _).mp h),
    (parity_iff _ _).mpr (sharp k).1, (sharp k).2⟩

#print axioms parity_iff
#print axioms lower
#print axioms sharp
#print axioms solution
