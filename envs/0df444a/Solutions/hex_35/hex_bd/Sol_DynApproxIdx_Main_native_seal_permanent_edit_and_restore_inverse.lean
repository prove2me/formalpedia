-- Prove2me | solution 1 for DynApproxIdx.Main.native_seal_permanent_edit_and_restore_inverse
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:05:18.844165+00:00
-- url     : https://prove2.me/submissions/b6a820cd-6774-448b-a234-497073401ffd

import Definitions.hex_30.hex_09.Def_DynApproxIdx_Main_NativeSealPermanentEdit
import Theorems.hex_e1.hex_ba.Thm_DynApproxIdx_Main_native_seal_fixed_scale_parse_edit

open DynApproxIdx.Main DynApproxIdx.Main.NativeSealPermanentEdit DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativePermanentEditLayout (inverse start)
open DynApproxIdx.Main.FixedScaleController (header)

theorem solution : NativeSealPermanentEdit.Spec := by
  constructor
  · intro R cut source U H root n before removed added after s uLower invFit physicalH physicalU ready
    have cap : 161 < R := ready.room.1
    have startGe : 96*U ≤ start U H := by unfold start;exact Nat.mul_le_mul_right _ (by omega)
    have heightGe : H ≤ start U H := by
      unfold start
      exact (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
    have bounds : H < R ∧ U < R := by unfold inverse at invFit;omega
    let u:=s.put 48 (inverse U H)
    have reload : BEval R restoreInverse s 1 u := by
      let code : Expr:=(104+2*Expr.load (.lit (header+5)))*Expr.load (.lit (header+7))
      have expr : code.eval s.mem=inverse U H := by
        change (104+2*s.mem (header+5))*s.mem (header+7)=_
        rw [physicalH,physicalU]
        unfold inverse start
        ring
      change BEval R (.set 48 code) s 1 (s.put 48 (inverse U H))
      rw [←expr]
      exact .set ⟨⟨by change 104 < R;omega,by change 2 < R;omega,
        by change 133 < R;omega,Or.inr (by change 128 ≤ 133;decide),physicalH.symm ▸ bounds.1⟩,
        by change 135 < R;omega,Or.inr (by change 128 ≤ 135;decide),physicalU.symm ▸ bounds.2⟩
    obtain ⟨c,d,cb,finishCode,count,flag,top,cfg,di,doo,frame⟩:=native_seal_fixed_scale_parse_edit.1 R cut source U (inverse U H)
      root n before removed added after u ready
    refine ⟨1+c,d,by omega,.seq reload finishCode,count,flag,top,cfg,di,doo,?_⟩
    intro j low safe outside
    exact (frame _ low safe outside).trans (by simp [u,NatState.put,Function.update_of_ne (by omega : j≠48)])
  · refine ⟨?_,native_seal_fixed_scale_parse_edit.2⟩
    dsimp [restoreInverse,Cmd.room,Expr.need]
    decide
