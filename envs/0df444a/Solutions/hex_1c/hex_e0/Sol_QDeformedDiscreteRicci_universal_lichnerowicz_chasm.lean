-- Prove2me | solution 1 for QDeformedDiscreteRicci.universal_lichnerowicz_chasm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:14:08.038579+00:00
-- url     : https://prove2.me/submissions/febd268a-1c96-4026-b532-fb101e1b4016

theorem solution (b al be BD1 : Int) :
    let BD := 1 + b * BD1
    let k := be * BD
    let a1 := al * (BD - 1) + be - 1
    let th1 := BD1 * (be - al) - 1
    (k - th1) - (2 + a1) = (b - 1) * (be - al) * BD1 := by
  intro BD k a1 th1
  dsimp [BD, k, a1, th1]
  have h1 : be * (1 + b * BD1) = be + be * b * BD1 := by
    rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc]
  have h2 : al * (1 + b * BD1 - 1) = al * b * BD1 := by
    have : 1 + b * BD1 - 1 = b * BD1 := by omega
    rw [this, ← Int.mul_assoc]
  have h3 : BD1 * (be - al) = be * BD1 - al * BD1 := by
    rw [Int.mul_sub, Int.mul_comm BD1 be, Int.mul_comm BD1 al]
  have h4 : (b - 1) * (be - al) * BD1
      = be * b * BD1 - al * b * BD1 - be * BD1 + al * BD1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.one_mul]
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    rw [Int.mul_comm b be, Int.mul_comm b al]
    omega
  rw [h1, h2, h3, h4]
  omega
