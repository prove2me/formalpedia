-- Prove2me | solution 1 for TuzaBelowEightThirds.Tuza.Counts.combine_bootstrapped
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:03.21635+00:00
-- url     : https://prove2.me/submissions/1c625be4-c6c2-43b2-a0e1-c6ba7ef42e68

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza

open TuzaBelowEightThirds TuzaBelowEightThirds.Tuza TuzaBelowEightThirds.Tuza.Counts
variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]
variable (c : Counts)

theorem solution (z : Covers c) (extra : ℤ)
    (col_slack : 8*c.tau + extra ≤
      4*(3*c.k+3*c.a+c.p) + 8*(c.p-z.s-z.h) + z.boundary + z.contacts)
    (hs : 2*(z.b + z.lam_safe) ≤ c.V + z.v_T_ex + c.j + 5*c.B - 5*c.eta)
    (f : ℤ) (hf : f ≤ c.u + 2*c.j + 2*c.B - 5*c.eta)
    (res : 1857*(c.tau+c.p) ≤ 5571*(c.a+c.m) + 3714*z.L + 4949*(f-z.L)) :
    1149087*c.tau + 43315*extra ≤ 3062375*c.k := by
  let S_reg := c.t - c.u - z.mu
  let C := c.d - 3*c.eta + z.h + z.M24 + z.M3 + z.L - c.p
  let D := c.d - 3*c.eta + c.j - z.L - z.h - z.b
  let S_col := 4*(3*c.k+3*c.a+c.p) + 8*(c.p-z.s-z.h) + 4*z.mu + 4*c.u + 2*z.u_sa +
    8*(z.s-z.L) - 10*z.M24 - 12*z.M3 + z.b + 2*c.j - 8*c.tau - extra
  let S_usa_uv := (c.u - c.v) - z.u_sa
  let S_usa_lm := (z.lam_safe + 2*z.M24 + 3*z.M3) - z.u_sa
  let S_vT := (z.b - c.j + z.lam_safe) - z.v_T_ex
  let S_sw := c.V + z.v_T_ex + c.j + 5*c.B - 5*c.eta - 2*(z.b + z.lam_safe)
  let S_free' := 16713*(c.a+c.m) + 11142*z.L + 14847*(f-z.L) - 5571*(c.tau+c.p)
  let S_f := c.d + 9*c.eta - c.a + c.u + 2*(c.m-c.p) + c.t - f
  have hS_reg : 0 ≤ S_reg := by
    dsimp only [S_reg]; unfold t d; linarith only [z.regional]
  have hC : 0 ≤ C := by
    dsimp only [C]; unfold d eta; linarith only [z.residual, z.y_eq]
  have hD : 0 ≤ D := by
    dsimp only [D]; unfold d eta; linarith only [z.pages]
  have hS_col : 0 ≤ S_col := by
    dsimp only [S_col]
    linarith only [col_slack, z.boundary_cost, z.contact_cost]
  have hS_usa_uv : 0 ≤ S_usa_uv := by
    dsimp only [S_usa_uv]; linarith only [z.set_aside_links]
  have hS_usa_lm : 0 ≤ S_usa_lm := by
    dsimp only [S_usa_lm]; linarith only [z.set_aside_groups]
  have hS_vT : 0 ≤ S_vT := by
    dsimp only [S_vT]; linarith only [z.extra_toggled]
  have hS_sw : 0 ≤ S_sw := by
    dsimp only [S_sw]; linarith only [hs]
  have hS_free' : 0 ≤ S_free' := by
    dsimp only [S_free']; linarith only [res]
  have hS_f : 0 ≤ S_f := by
    dsimp only [S_f]; unfold B d eta at hf; unfold t d eta; linarith only [hf]
  have hid :
      228952*S_reg + 379315*C + 32795*D + 43315*S_col + 61885*S_usa_uv + 24745*S_usa_lm +
        3705*z.lam_root + 21040*S_vT + 21040*S_sw + 1*S_free' + 14847*S_f +
        623114*c.eta + 4345*z.M24 + 66230*z.M3 + 14225*(z.b - c.j) + 40845*c.v + 55692*z.mu =
      3062375*c.k - 1149087*c.tau - 43315*extra := by
    dsimp only [S_reg, C, D, S_col, S_usa_uv, S_usa_lm, S_vT, S_sw, S_free', S_f]
    unfold B V t d eta
    linarith only [z.L_eq]
  linarith only [hid, hS_reg, hC, hD, hS_col, hS_usa_uv, hS_usa_lm, z.root_pages,
    hS_vT, hS_sw, hS_free', hS_f, z.deficit, z.groups24, z.groups3,
    z.hinges, z.private_links, z.matching]
