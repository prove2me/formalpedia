-- Prove2me | solution 1 for QuantumEcology.T06_psd_cone_invariance_boundary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:14:20.978642+00:00
-- url     : https://prove2.me/submissions/1729efc2-c44c-4451-8839-2c1e75dd1f0f

theorem solution (lam_v gphi diag_term : Int)
    (hlam : lam_v > 0) (hg : gphi ≥ 0) (hd : diag_term ≥ 0) :
    lam_v + gphi * diag_term > 0 := by
  have hprod : gphi * diag_term ≥ 0 := Int.mul_nonneg hg hd
  omega
