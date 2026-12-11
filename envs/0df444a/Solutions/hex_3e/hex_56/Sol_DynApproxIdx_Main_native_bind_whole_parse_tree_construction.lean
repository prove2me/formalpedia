-- Prove2me | solution 1 for DynApproxIdx.Main.native_bind_whole_parse_tree_construction
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:54:24.921321+00:00
-- url     : https://prove2.me/submissions/90c5c473-d76d-434f-8091-56c27fe33ede

import Definitions.hex_0e.hex_e5.Def_DynApproxIdx_Main_NativeBindWholeParseTree
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeBindWholeParseTree DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.FixedScaleController (setAll)

private theorem keep (u : NatState) (p v j : ℕ) (off : j≠p) : (u.put p v).mem j=u.mem j := by
  simp [NatState.put,Function.update_of_ne off]
private theorem assign {R r v : ℕ} {u : NatState} {e : Expr} (fit : e.small R u.mem) (eq : e.eval u.mem=v) :
    BEval R (.set r e) u 1 (u.put r v) := by subst v;exact .set fit
private theorem small {R r v : ℕ} {u : NatState} (idx : r < 64) (fit : v < R) (atR : u.mem r=v) :
    (reg r).small R u.mem := ⟨Or.inl idx,atR.symm ▸ fit⟩
private theorem fits (r : ℕ) (inRegs : r∈registers) : r < 63 := by
  simp [registers] at inRegs
  omega

theorem solution : NativeBindWholeParseTree.Spec := by
  constructor
  · intro R frame q endAt dict bit C depth jobs s low fit ptr dAt eAt qAt bounded cfg
    have dSmall := bounded dict (by simp)
    have eSmall := bounded endAt (by simp)
    have qSmall := bounded q (by simp)
    obtain ⟨u,save,spilled,u63,ui,uo,heapU⟩:=native_save_and_restore_errata_call_frame.1 R frame 4 [50] s
      low (by change frame+5 < R;exact fit) ptr (by intro j h;simp at h;subst j;exact ⟨by decide,dAt.symm ▸ dSmall⟩)
    have uDict : u.mem (frame+4)=dict := by
      simpa [dAt] using spilled 0 (by change 0 < 1;decide)
    have uEnd : u.mem 59=endAt := (heapU _ (.inl (by omega))).trans eAt
    have uStart : u.mem 61=q := (heapU _ (.inl (by omega))).trans qAt
    let a:=u.put 57 endAt
    let b:=a.put 58 q
    let c:=b.put 44 0
    let k:=c.put 45 0
    let v:=k.put 47 0
    have s₁ : BEval R (.set 57 (reg 59)) u 1 a := assign (small (by decide) eSmall uEnd) uEnd
    have aStart : a.mem 61=q := (keep _ _ _ _ (by decide)).trans uStart
    have s₂ : BEval R (.set 58 (reg 61)) a 1 b := assign (small (by decide) qSmall aStart) aStart
    have s₃ : BEval R (.set 44 0) b 1 c := .set (by change 0 < R;omega)
    have s₄ : BEval R (.set 45 0) c 1 k := .set (by change 0 < R;omega)
    have s₅ : BEval R (.set 47 0) k 1 v := .set (by change 0 < R;omega)
    have localTrace : BEval R (setAll localArgs) u 5 v := .seq s₁ (.seq s₂ (.seq s₃ (.seq s₄ (.seq s₅ (.skip _)))))
    have locals (j : ℕ) (no : j≠57 ∧ j≠58 ∧ j≠44 ∧ j≠45 ∧ j≠47) : v.mem j=u.mem j :=
      (keep _ _ _ _ no.2.2.2.2).trans ((keep _ _ _ _ no.2.2.2.1).trans
        ((keep _ _ _ _ no.2.2.1).trans ((keep _ _ _ _ no.2.1).trans (keep _ _ _ _ no.1))))
    have vframe : v.mem 63=frame := (locals _ (by decide)).trans u63
    have image : wordsAt v.mem (frame+0) [bit,C,depth,jobs] := by
      intro j jb
      have j4 : j < 4 := jb
      rw [Nat.add_zero,locals _ (by omega),heapU _ (.inl (by omega))]
      exact cfg j jb
    have outputVal : ∀v∈[bit,C,depth,jobs],v < R := by simp at *;tauto
    obtain ⟨d,restore,args,d63,di,doo,heapD⟩:=native_save_and_restore_errata_call_frame.2.1 R frame 0 registers
      [bit,C,depth,jobs] v low (by change frame+4 < R;omega) vframe rfl (by decide) fits outputVal image
    have safe (j : ℕ) (high : 128 ≤ j) : d.mem j=u.mem j :=
      (heapD _ (by simp [registers];omega)).trans (locals _ (by omega))
    refine ⟨d,.seq save (.seq localTrace restore),d63,(safe _ (by omega)).trans uDict,
      (heapD _ (by decide)).trans (by simp [v,k,c,b,a,NatState.put]),
      (heapD _ (by decide)).trans (by simp [v,k,c,b,NatState.put]),
      (heapD _ (by decide)).trans (by simp [v,k,c,NatState.put]),
      (heapD _ (by decide)).trans (by simp [v,k,NatState.put]),
      (heapD _ (by decide)).trans (by simp [v,NatState.put]),
      args 0 46 bit rfl rfl,args 1 48 C rfl rfl,args 2 49 depth rfl rfl,args 3 59 jobs rfl rfl,
      (heapD _ (by decide)).trans ((locals _ (by decide)).trans (heapU _ (.inl (by omega)))),
      di.trans ui,doo.trans uo,?_⟩
    intro j high no
    exact (safe j high).trans (heapU j (by simp;omega))
  · exact ⟨(native_save_and_restore_errata_call_frame.2.2 4 [50] (by intro j h;simp at h;omega)).1,
      by dsimp [setAll,localArgs,Cmd.room,Expr.need];decide,(native_save_and_restore_errata_call_frame.2.2 0 registers fits).2⟩
