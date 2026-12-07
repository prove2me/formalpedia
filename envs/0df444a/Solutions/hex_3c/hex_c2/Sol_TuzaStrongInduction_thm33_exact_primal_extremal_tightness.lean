-- Prove2me | solution 1 for TuzaStrongInduction.thm33_exact_primal_extremal_tightness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:45:41.455734+00:00
-- url     : https://prove2.me/submissions/37b6d265-fe19-4d80-b219-b2b01b73b372

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution :
    let n_p     : ZSqrt := ZSqrt.ofInt 5832
    let tau_p   : ZSqrt := ⟨35559, -81⟩
    let a_p     : ZSqrt := ⟨-18063, 81⟩
    let b_p     : ZSqrt := ⟨-54189, 243⟩
    let m_p     : ZSqrt := ⟨23895, -81⟩
    let c_p     : ZSqrt := a_p
    let db_p    : ZSqrt := ⟨-248364, 1044⟩
    let hb_p    : ZSqrt := ⟨727029, -3051⟩
    let mruin_p : ZSqrt := ⟨-496728, 2088⟩
    -- 1. tau_p = alpha* * n_p  <=>  72 * tau_p = alphaStar72 * n_p
    ZSqrt.scale 72 tau_p = ZSqrt.mul alphaStar72 n_p ∧
    -- 2. (I1) tight: tau + a = 3*n
    ZSqrt.add tau_p a_p = ZSqrt.scale 3 n_p ∧
    -- 3. (I2_big**) tight: 32*tau = 48*n + 80*a + 48*b - 32*c + 8*hb + 3*mruin
    ZSqrt.scale 32 tau_p =
      ZSqrt.add (ZSqrt.add (ZSqrt.add (ZSqrt.sub
        (ZSqrt.add (ZSqrt.add (ZSqrt.scale 48 n_p) (ZSqrt.scale 80 a_p)) (ZSqrt.scale 48 b_p))
        (ZSqrt.scale 32 c_p)) (ZSqrt.scale 8 hb_p)) (ZSqrt.scale 3 mruin_p)) (ZSqrt.ofInt 0) ∧
    -- 4. (I3) tight: tau = 3*a + 3*m - c
    tau_p = ZSqrt.sub (ZSqrt.add (ZSqrt.scale 3 a_p) (ZSqrt.scale 3 m_p)) c_p ∧
    -- 5. (I3*) tight: tau = 3*a + 3*m - 2*c + c
    tau_p = ZSqrt.add (ZSqrt.sub (ZSqrt.add (ZSqrt.scale 3 a_p) (ZSqrt.scale 3 m_p)) (ZSqrt.scale 2 c_p)) c_p ∧
    -- 6. (I4a) tight: tau = 3*a + 3*m - b + 3*c - c
    tau_p = ZSqrt.sub (ZSqrt.add (ZSqrt.sub (ZSqrt.add (ZSqrt.scale 3 a_p) (ZSqrt.scale 3 m_p)) b_p) (ZSqrt.scale 3 c_p)) c_p ∧
    -- 7. (I4a_ind) tight: 72*tau = 72*(3a + 2b + 3c - db - hb) + alphaStar72*(m - b)
    ZSqrt.scale 72 tau_p =
      ZSqrt.add
        (ZSqrt.scale 72 (ZSqrt.sub (ZSqrt.sub (ZSqrt.add (ZSqrt.add (ZSqrt.scale 3 a_p) (ZSqrt.scale 2 b_p)) (ZSqrt.scale 3 c_p)) db_p) hb_p))
        (ZSqrt.mul alphaStar72 (ZSqrt.sub m_p b_p)) ∧
    -- 8. (I4b_ind) tight: 72*tau = 72*(3a + 2b + 2c + 2*db) + alphaStar72*(m - b)
    ZSqrt.scale 72 tau_p =
      ZSqrt.add
        (ZSqrt.scale 72 (ZSqrt.add (ZSqrt.add (ZSqrt.add (ZSqrt.scale 3 a_p) (ZSqrt.scale 2 b_p)) (ZSqrt.scale 2 c_p)) (ZSqrt.scale 2 db_p)))
        (ZSqrt.mul alphaStar72 (ZSqrt.sub m_p b_p)) ∧
    -- 9. Structural tight: a + m = n, hb + db + mruin = c
    ZSqrt.add a_p m_p = n_p ∧
    ZSqrt.add (ZSqrt.add hb_p db_p) mruin_p = c_p := by
  decide
