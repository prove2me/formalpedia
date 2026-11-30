-- Prove2me | Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
-- name    : ColomboGeneralK2_OddTwoFanLargeSeam
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:44:07.153592+00:00
-- url     : https://prove2.me/theorems/ae954898-19ab-5c53-aa20-9291a5274631
-- title:
--   Odd Two Fan Large Seam
-- statement:
--   Definitions and structural lemmas for Odd Two Fan Large Seam, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
namespace ColomboGeneralK2.Odd
noncomputable section
namespace FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
def leftOneFan (W : FanMinorWindow D) : OneFanWindow D where
  side := .left
  c := m - W.ell
  q := W.ell
  rho := W.rho
  cq_le := by
    have := W.ell_le
    omega
  rows_le := by
    have := W.rows_le
    omega
def rightOneFan (W : FanMinorWindow D) : OneFanWindow D where
  side := .right
  c := W.c
  q := W.b
  rho := W.rho
  cq_le := W.cb_le
  rows_le := by
    have := W.rows_le
    omega
end FanMinorWindow
namespace OneFanWindow
variable {m : Nat} {D : TwoFanData m}
end OneFanWindow
namespace FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
end FanMinorWindow
end
end ColomboGeneralK2.Odd


