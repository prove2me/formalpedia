-- Prove2me | solution 1 for QuantumEcology.T12_isotropic_lyapunov_dissipation_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:16:06.923279+00:00
-- url     : https://prove2.me/submissions/a04e667e-99e4-4bdd-bdbc-d0a929b45c78

theorem solution (g0 gphi norm_sq deph_sq tr_Hx_D2 : Int)
    (hg0 : g0 ≥ 0) (hgphi : gphi ≥ 0) (hn : norm_sq ≥ 0) (hd : deph_sq ≥ 0) (hh : tr_Hx_D2 ≥ 0) :
    -(g0 * norm_sq + gphi * deph_sq + tr_Hx_D2) ≤ -(g0 * norm_sq) ∧ -(g0 * norm_sq) ≤ 0 := by
  have h1 : g0 * norm_sq ≥ 0 := Int.mul_nonneg hg0 hn
  have h2 : gphi * deph_sq ≥ 0 := Int.mul_nonneg hgphi hd
  refine ⟨by omega, by omega⟩
