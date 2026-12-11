-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.blowup_b_taylor_trace_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:06:18.328506+00:00
-- url     : https://prove2.me/submissions/21f553ef-3baa-43bd-a668-4a85782f4dbc

theorem solution (q b : Int) :
    let r_q := q * q - q + 1
    let k_q := q * r_q
    let n_q := q * q * q + 1
    r_q * (b * q * q + b - 1) = k_q * (b * q - b + 1) + (b - 1) * n_q := by
  dsimp only
  have hkq : q * (q * q - q + 1) = q * q * q - q * q + q := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_one]
    have hq3 : q * (q * q) = q * q * q := (Int.mul_assoc q q q).symm
    omega
  have hlhs : (q * q - q + 1) * (b * q * q + b - 1) =
      b * (q * q * q * q) - b * (q * q * q) + 2 * (b * (q * q)) - b * q + b - q * q + q - 1 := by
    have hfac : b * q * q + b = b * (q * q + 1) := by
      rw [Int.mul_add, Int.mul_one, Int.mul_assoc]
    have hsub : (q * q - q + 1) * (b * q * q + b - 1) =
        b * ((q * q - q + 1) * (q * q + 1)) - (q * q - q + 1) := by
      rw [hfac, Int.mul_sub, Int.mul_one, ← Int.mul_assoc, Int.mul_comm (q * q - q + 1) b, Int.mul_assoc]
    have hex : (q * q - q + 1) * (q * q + 1) =
        q * q * q * q - q * q * q + 2 * (q * q) - q + 1 := by
      rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      have ha : q * q * (q * q) = q * q * q * q := (Int.mul_assoc (q * q) q q).symm
      have hb : q * (q * q) = q * q * q := (Int.mul_assoc q q q).symm
      omega
    have hbm : b * (q * q * q * q - q * q * q + 2 * (q * q) - q + 1) =
        b * (q * q * q * q) - b * (q * q * q) + 2 * (b * (q * q)) - b * q + b := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_one]
      have h2 : b * (2 * (q * q)) = 2 * (b * (q * q)) := by
        rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc]
      omega
    rw [hsub, hex, hbm]
    omega
  have hrhs : (q * (q * q - q + 1)) * (b * q - b + 1) + (b - 1) * (q * q * q + 1) =
      b * (q * q * q * q) - b * (q * q * q) + 2 * (b * (q * q)) - b * q + b - q * q + q - 1 := by
    rw [hkq]
    have h1 : (q * q * q - q * q + q) * (b * q - b + 1) =
        b * (q * q * q * q) - 2 * (b * (q * q * q)) + 2 * (b * (q * q)) - b * q +
        q * q * q - q * q + q := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_one]
      rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
      have c1 : q * q * q * (b * q) = b * (q * q * q * q) := by
        have hq4 : q * (q * q * q) = q * q * q * q := by
          rw [← Int.mul_assoc q (q * q) q, ← Int.mul_assoc q q q]
        calc q * q * q * (b * q) = (b * q) * (q * q * q) := Int.mul_comm _ _
          _ = b * (q * (q * q * q)) := Int.mul_assoc b q _
          _ = b * (q * q * q * q) := by rw [hq4]
      have c2 : q * q * (b * q) = b * (q * q * q) := by
        calc q * q * (b * q) = (b * q) * (q * q) := Int.mul_comm _ _
          _ = b * (q * (q * q)) := Int.mul_assoc b q _
          _ = b * (q * q * q) := by rw [← Int.mul_assoc q q q]
      have c3 : q * (b * q) = b * (q * q) := by
        calc q * (b * q) = (b * q) * q := Int.mul_comm _ _
          _ = b * (q * q) := Int.mul_assoc b q q
      have c4 : q * q * q * b = b * (q * q * q) := Int.mul_comm _ _
      have c5 : q * q * b = b * (q * q) := Int.mul_comm _ _
      have c6 : q * b = b * q := Int.mul_comm _ _
      omega
    have h2 : (b - 1) * (q * q * q + 1) = b * (q * q * q) + b - q * q * q - 1 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]
      omega
    omega
  omega
