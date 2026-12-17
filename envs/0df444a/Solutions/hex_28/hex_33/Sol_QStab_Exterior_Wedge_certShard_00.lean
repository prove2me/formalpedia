-- Prove2me | solution 1 for QStab.Exterior.Wedge.certShard_00
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T05:50:13.131491+00:00
-- url     : https://prove2.me/submissions/b2e09453-dd9d-4fb2-9c05-126e23f11e24

import Definitions.hex_59.hex_c6.Def_QStab_Exterior_Poly3D_Kernel
import Definitions.hex_ce.hex_11.Def_QStab_Exterior_WedgeCert_S00

set_option autoImplicit false

namespace YuQ9.Exterior.HighRhoPoly3D.S00

open YuQ9.Cert.Poly3D
open YuQ9.Exterior.HighRhoPoly3D.S00

theorem leaf13_cm1_ok : checkPoly3D leaf13_cm1_spec leaf13_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=27, max_ctxBits=160

theorem leaf13_c0_ok : checkPoly3D leaf13_c0_spec leaf13_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=28, max_ctxBits=160

theorem leaf13_cp1_ok : checkPoly3D leaf13_cp1_spec leaf13_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf27_cm1_ok : checkPoly3D leaf27_cm1_spec leaf27_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=35, sq2=27, max_ctxBits=160

theorem leaf27_c0_ok : checkPoly3D leaf27_c0_spec leaf27_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf27_cp1_ok : checkPoly3D leaf27_cp1_spec leaf27_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf36_cm1_ok : checkPoly3D leaf36_cm1_spec leaf36_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=27, max_ctxBits=160

theorem leaf36_c0_ok : checkPoly3D leaf36_c0_spec leaf36_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf36_cp1_ok : checkPoly3D leaf36_cp1_spec leaf36_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=34, sq2=28, max_ctxBits=160

theorem leaf38_cm1_ok : checkPoly3D leaf38_cm1_spec leaf38_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=34, sq2=27, max_ctxBits=160

theorem leaf38_c0_ok : checkPoly3D leaf38_c0_spec leaf38_c0_cert = true := by
  decide +kernel

-- State c = 1: 8 leaves (7 Bern + 1 SOS), sq3=33, sq2=30, max_ctxBits=160

theorem leaf38_cp1_ok : checkPoly3D leaf38_cp1_spec leaf38_cp1_cert = true := by
  decide +kernel


private theorem all_cons_ok {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp only [List.all_cons, hx, hxs, Bool.and_true]

theorem entries_ok : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true :=
  all_cons_ok leaf13_cm1_ok (
  all_cons_ok leaf13_c0_ok (
  all_cons_ok leaf13_cp1_ok (
  all_cons_ok leaf27_cm1_ok (
  all_cons_ok leaf27_c0_ok (
  all_cons_ok leaf27_cp1_ok (
  all_cons_ok leaf36_cm1_ok (
  all_cons_ok leaf36_c0_ok (
  all_cons_ok leaf36_cp1_ok (
  all_cons_ok leaf38_cm1_ok (
  all_cons_ok leaf38_c0_ok (
  all_cons_ok leaf38_cp1_ok (
  rfl))))))))))))

end YuQ9.Exterior.HighRhoPoly3D.S00

theorem solution :
YuQ9.Exterior.HighRhoPoly3D.S00.entries.all
        (fun e => YuQ9.Cert.Poly3D.checkPoly3D e.2.2.1 e.2.2.2) = true := by
  exact YuQ9.Exterior.HighRhoPoly3D.S00.entries_ok
