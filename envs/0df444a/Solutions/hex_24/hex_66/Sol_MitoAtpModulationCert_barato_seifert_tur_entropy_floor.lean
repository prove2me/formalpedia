-- Prove2me | solution 1 for MitoAtpModulationCert.barato_seifert_tur_entropy_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:01:17.379146+00:00
-- url     : https://prove2.me/submissions/741a5266-b05b-453b-b7c3-99898cc93c7f

theorem solution (VarJ sigma kB J2 eN eD : Int)
    (_hVar : 0 < VarJ) (_heN : 0 < eN) (heD : 0 < eD) (hSig : 0 <= sigma)
    (hTUR : 2 * kB * J2 <= VarJ * sigma)
    (hNoise : VarJ * eD <= eN * J2) :
    2 * kB * J2 * eD <= eN * J2 * sigma := by
  have h1 : 2 * kB * J2 * eD <= (VarJ * sigma) * eD :=
    Int.mul_le_mul_of_nonneg_right hTUR (by omega)
  have h2 : (VarJ * eD) * sigma <= (eN * J2) * sigma :=
    Int.mul_le_mul_of_nonneg_right hNoise hSig
  have hSwap : (VarJ * sigma) * eD = (VarJ * eD) * sigma := by
    calc (VarJ * sigma) * eD = VarJ * (sigma * eD) := Int.mul_assoc VarJ sigma eD
      _ = VarJ * (eD * sigma) := by rw [Int.mul_comm sigma eD]
      _ = (VarJ * eD) * sigma := (Int.mul_assoc VarJ eD sigma).symm
  rw [hSwap] at h1
  omega
