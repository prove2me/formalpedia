-- Prove2me | Definitions.hex_88.hex_7a.Def_ColomboGeneralK2_OddTwoFanWindowDJ
-- name    : ColomboGeneralK2_OddTwoFanWindowDJ
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:40:59.782937+00:00
-- url     : https://prove2.me/theorems/887a4fb8-0cfb-5224-bb69-a41e70f7ad7e
-- title:
--   Odd Two Fan Window DJ
-- statement:
--   Definitions and structural lemmas for Odd Two Fan Window DJ, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindowDJ.lean

import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Topology.Instances.Matrix
set_option autoImplicit true
namespace ColomboGeneralK2.Odd
noncomputable section
open Matrix Polynomial
open ColomboGeneralK2.OddDesnanotJacobi
open ColomboGeneralK2.OddPlucker
namespace OddDesnanotJacobi
def bottomEmb (n : Nat) : Fin (n + 1) ↪o Fin (n + 2) :=
  Fin.succOrderEmb (n + 1)
def lastSingleFrameIndex (n : Nat) : Fin 1 ⊕ Fin n → Fin (n + 2) :=
  Sum.elim (fun _ ↦ Fin.last (n + 1)) (middleEmb n)
end OddDesnanotJacobi
namespace FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
structure IsTwoSided (W : FanMinorWindow D) : Prop where
  ell_pos : 0 < W.ell
  b_pos : 0 < W.b
def tl (W : FanMinorWindow D) (hb : 0 < W.b) : FanMinorWindow D where
  ell := W.ell
  c := W.c
  b := W.b - 1
  rho := W.rho
  ell_le := W.ell_le
  cb_le := by
    exact le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) W.cb_le
  rows_le := by
    have h := W.rows_le
    omega
def br (W : FanMinorWindow D) (hell : 0 < W.ell) : FanMinorWindow D where
  ell := W.ell - 1
  c := W.c
  b := W.b
  rho := W.rho + 1
  ell_le := le_trans (Nat.sub_le _ _) W.ell_le
  cb_le := W.cb_le
  rows_le := by
    have h := W.rows_le
    omega
def tr (W : FanMinorWindow D) (hell : 0 < W.ell) : FanMinorWindow D where
  ell := W.ell - 1
  c := W.c
  b := W.b
  rho := W.rho
  ell_le := le_trans (Nat.sub_le _ _) W.ell_le
  cb_le := W.cb_le
  rows_le := by
    have h := W.rows_le
    omega
def bl (W : FanMinorWindow D) (hb : 0 < W.b) : FanMinorWindow D where
  ell := W.ell
  c := W.c
  b := W.b - 1
  rho := W.rho + 1
  ell_le := W.ell_le
  cb_le := by
    exact le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) W.cb_le
  rows_le := by
    have h := W.rows_le
    omega
def mid (W : FanMinorWindow D) (hell : 0 < W.ell) (hb : 0 < W.b) :
    FanMinorWindow D where
  ell := W.ell - 1
  c := W.c
  b := W.b - 1
  rho := W.rho + 1
  ell_le := le_trans (Nat.sub_le _ _) W.ell_le
  cb_le := by
    exact le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) W.cb_le
  rows_le := by
    have h := W.rows_le
    omega
end FanMinorWindow
end
end ColomboGeneralK2.Odd


