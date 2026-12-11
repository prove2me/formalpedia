-- Prove2me | solution 1 for DynApproxIdx.Main.native_dispatch_errata_catalog_tasks
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:19.300263+00:00
-- url     : https://prove2.me/submissions/f260e031-62c3-46de-a22f-e9c6c0a19653

import Definitions.hex_79.hex_e3.Def_DynApproxIdx_Main_NativeErrataTaskDispatch
import Theorems.hex_ad.hex_8f.Thm_DynApproxIdx_Main_native_push_pop_errata_catalog_tasks

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataTaskDispatch DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeErrataTaskStackIO (fields layout ofTask slot Job)
open DynApproxIdx.Main.NativeErrataCatalogTasks (Task)

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem convertJob {edit : Bool} {R table k reach count : ℕ} (s : NatState)
    (root : fields.map s.mem=[0,k+1,0,reach,table,count]) (kFit : k+1 < R) (reachFit : reach+1 < R) :
    ∃ d,BEval R (convert edit) s 3 d ∧ fields.map d.mem=[1,k,reach+(if edit then 1 else 0),reach,table,count] ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀ j,j≠47 → j≠48 → j≠49 → d.mem j=s.mem j := by
  have regs : s.mem 47=0 ∧ s.mem 48=k+1 ∧ s.mem 49=0 ∧ s.mem 50=reach ∧ s.mem 51=table ∧ s.mem 52=count := by
    simpa [fields] using root
  let a:=s.put 47 1
  let b:=a.put 48 k
  let add:=if edit then 1 else 0
  let d:=b.put 49 (reach+add)
  have first : BEval R (.set 47 1) s 1 a := .set (by change 1 < R;omega)
  have sub : val R a (reg 48-1) k := by
    have bound : a.mem 48=k+1 := by simpa [a,NatState.put] using regs.2.1
    refine ⟨?_,(regVal a 48 _ (by decide) bound kFit).2,by change 1 < R;omega⟩
    change a.mem 48-1=k
    omega
  have second : BEval R (.set 48 (reg 48-1)) a 1 b := putValue sub
  have addFit : add < R := by cases edit <;> simp [add] <;> omega
  have reachB : b.mem 50=reach := by simpa [b,a,NatState.put] using regs.2.2.2.1
  have expr : val R b (reg 50+Expr.lit add) (reach+add) := by
    refine ⟨?_,(regVal b 50 _ (by decide) reachB (by omega)).2,addFit⟩
    change b.mem 50+add=reach+add
    rw [reachB]
  have third : BEval R (.set 49 (reg 50+Expr.lit add)) b 1 d := putValue expr
  refine ⟨d,.seq first (.seq second (.seq third (.skip _))),?_,rfl,rfl,?_⟩
  · simp [fields,d,b,a,NatState.put,regs.2.2.2.1,regs.2.2.2.2.1,regs.2.2.2.2.2,add]
  · intro j aNe bNe dNe
    simp [d,b,a,NatState.put,Function.update_of_ne aNe,Function.update_of_ne bNe,Function.update_of_ne dNe]

private theorem hop {R s : ℕ} {a b : Cmd} {u d : NatState} {cost : ℕ} (r : ℕ) (room : r < 64)
    (regNow : u.mem r=s) (fit : s < R) (pos : 0 < R) :
    (0 < s → BEval R a u cost d → BEval R (.ifLt 0 (reg r) a b) u (1+cost) d) ∧
    (s=0 → BEval R b u cost d → BEval R (.ifLt 0 (reg r) a b) u (1+cost) d) := by
  have test : (0 : Expr).small R u.mem ∧ (reg r).small R u.mem := ⟨pos,(regVal u r _ room regNow fit).2⟩
  constructor
  · intro yes body
    exact .yes test (by change 0 < u.mem r;rwa [regNow]) body
  · intro no body
    exact .no test (by change u.mem r ≤ 0;rw [regNow,no]) body

theorem solution : NativeErrataTaskDispatch.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro edit R base n frame table k reach rows s regs low hi frameFit root kFit reachFit tableFit countFit
    obtain ⟨u,prep,fieldsU,ui,uo,keep⟩:=convertJob (edit:=edit) s root kFit reachFit
    let child:=ofTask table (.layer k (reach+(if edit then 1 else 0)) reach rows)
    have data : fields.map u.mem=child.words := fieldsU
    have fits (w : ℕ) (h : w∈child.words) : w < R := by
      simp [child,ofTask,Job.words] at h
      cases edit <;> simp at h <;> omega
    have regsU : layout base n frame u :=
      ⟨(keep 59 (by decide) (by decide) (by decide)).trans regs.1,
        (keep 61 (by decide) (by decide) (by decide)).trans regs.2.1,
        (keep 63 (by decide) (by decide) (by decide)).trans regs.2.2⟩
    obtain ⟨d,run,final,out,di,doo,done⟩:=native_push_pop_errata_catalog_tasks.2.1 R base n frame child u
      regsU low hi frameFit data fits
    exact ⟨d,.seq prep run,final,out,di.trans ui,doo.trans uo,fun j lo off=>
      (done j (by omega) (by omega) off).trans (keep j (by omega) (by omega) (by omega))⟩
  · intro edit sorted leaf family R table cost t s d pos regs values body
    cases t with
    | root k reach rows =>
      have r : s.mem 47=0 ∧ s.mem 48=k ∧ s.mem 49=0 ∧ s.mem 50=reach ∧ s.mem 51=table ∧ s.mem 52=rows.length := by
        simpa [fields,ofTask,Job.words] using regs
      have kFit : k < R := values _ (by simp [ofTask,Job.words])
      have outer := (hop (R:=R) (a:=(Cmd.ifLt 0 (reg 50) family leaf)) (b:=Cmd.ifLt 0 (reg 48) (requeue edit) sorted)
        (cost:=1+cost) (d:=d) 47 (by decide) r.1 (by omega) (by omega)).2 rfl
      have inner := hop (R:=R) (a:=requeue edit) (b:=sorted) (cost:=cost) (d:=d) 48 (by decide) r.2.1 kFit (by omega)
      cases k with
      | zero => simpa only [program,←Nat.add_assoc,show (1 : ℕ)+1=2 by decide] using outer (inner.2 rfl body)
      | succ k => simpa only [program,←Nat.add_assoc,show (1 : ℕ)+1=2 by decide] using outer (inner.1 (by omega) body)
    | layer k lowerReach reach rows =>
      have r : s.mem 47=1 ∧ s.mem 48=k ∧ s.mem 49=lowerReach ∧ s.mem 50=reach ∧ s.mem 51=table ∧ s.mem 52=rows.length := by
        simpa [fields,ofTask,Job.words] using regs
      have reachFit : reach < R := values _ (by simp [ofTask,Job.words])
      have outer := (hop (R:=R) (a:=(Cmd.ifLt 0 (reg 50) family leaf)) (b:=Cmd.ifLt 0 (reg 48) (requeue edit) sorted)
        (cost:=1+cost) (d:=d) 47 (by decide) r.1 pos (by omega)).1 (by decide)
      have inner := hop (R:=R) (a:=family) (b:=leaf) (cost:=cost) (d:=d) 50 (by decide) r.2.2.2.1 reachFit (by omega)
      cases reach with
      | zero => simpa only [program,←Nat.add_assoc,show (1 : ℕ)+1=2 by decide] using outer (inner.2 rfl body)
      | succ n => simpa only [program,←Nat.add_assoc,show (1 : ℕ)+1=2 by decide] using outer (inner.1 (by omega) body)
  · intro edit sorted leaf family a b c
    have conversion : (convert edit).room := by cases edit <;> dsimp [convert,cmds,Cmd.room,Expr.need] <;> decide
    exact ⟨by decide,⟨by decide,c,b⟩,⟨by decide,⟨conversion,native_push_pop_errata_catalog_tasks.2.2.2⟩,a⟩⟩
