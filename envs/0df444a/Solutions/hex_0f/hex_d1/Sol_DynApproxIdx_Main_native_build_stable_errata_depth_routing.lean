-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_stable_errata_depth_routing
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:01.717897+00:00
-- url     : https://prove2.me/submissions/2f68c4e3-be14-477e-bdb7-c5c5197b9326

import Definitions.hex_74.hex_8d.Def_DynApproxIdx_Main_NativePackedStableDepthRouting
import Theorems.hex_58.hex_32.Thm_DynApproxIdx_Main_native_emit_all_errata_divergence_depths
import Theorems.hex_9b.hex_8e.Thm_DynApproxIdx_Main_native_route_packed_catalog_tags_stably

open DynApproxIdx.Main DynApproxIdx.Main.NativePackedStableDepthRouting DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value slot)
open DynApproxIdx.Main.NativePackedSymbolRouting (arenaEnd model tags ranks other projection buckets queue nodes)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r < R) (hit : s.mem (g+r)=v) (fit : v < R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r < R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem lcpBound (r w : List ℕ) : ErrataDivergence.lcp r w ≤ r.length := by
  induction r generalizing w with
  | nil => simp [ErrataDivergence.lcp]
  | cons a r ih =>
    cases w with
    | nil => simp [ErrataDivergence.lcp]
    | cons b w =>
      simp only [ErrataDivergence.lcp,List.length_cons]
      split
      · have rest:=ih w
        omega
      · omega

private theorem loadRouting {R g n : ℕ} (s : NatState) (lo : 128 ≤ g) (hi : g+25 < R) (sizeFits : n < R)
    (base : s.mem 6=g) (count : s.mem (g+25)=n) :
    ∃ d,BEval R launch s 2 d ∧ d.mem 47=g ∧ d.mem 9=n ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,128 ≤ j → d.mem j=s.mem j := by
  let a:=s.put 47 g
  let d:=a.put 9 n
  have nA : a.mem (g+25)=n := by
    simpa [a,NatState.put,Function.update_of_ne (by omega : g+25≠47)] using count
  have first : BEval R (.set 47 (reg 6)) s 1 a := putValue (regVal s 6 g (by decide) base (by omega))
  have second : BEval R (.set 9 (value 25)) a 1 d := putValue (stored a 25 n base lo hi nA sizeFits)
  refine ⟨d,.seq first (.seq second (.skip _)),by simp [d,a,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j hj
  simp [d,a,NatState.put,Function.update_of_ne (by omega : j≠47),Function.update_of_ne (by omega : j≠9)]

theorem solution : NativePackedStableDepthRouting.Spec := by
  constructor
  · intro back σ g h q table ref keep probe depth parts name inv x ys I s ready n ts m
    let R:=cap σ
    have lo:=ready.tagsInput.low
    have high:=ready.tagsInput.room
    have sizefit:=ready.tagsInput.sizeFit
    obtain ⟨a,u,ab,scan,valuesU,core,_,ip,ot,preserve⟩:=native_emit_all_errata_divergence_depths.1
      back σ g h q table (tags g) ref keep probe depth parts name inv x ys I s ready.tagsInput
    obtain ⟨gU,nU⟩:=ready.tagsInput.config u core
    obtain ⟨v,start,gV,nV,vi,vo,frame⟩:=loadRouting u lo (by omega) sizefit gU nU
    have len : ts.length=n := by simp [ts,n]
    have tagWords : wordsAt v.mem (tags g) ts := by
      intro j jb
      exact (frame _ (by unfold tags;omega)).trans (valuesU j jb)
    have fits (a : ℕ) (mem : a∈ts) : a < R := by
      obtain ⟨k,_,rfl⟩:=List.mem_map.mp mem
      have use := lcpBound ((x.text back).take keep) (k.text back)
      simp only [List.length_take] at use
      change ErrataDivergence.lcp ((x.text back).take keep) (k.text back) < R
      have keepFit:=ready.keepFit
      omega
    obtain ⟨b,base,d,order,visit,bb,run,bank,chosen,perm,stableOrder,indices,good,tagEq,rows,tree,trace,visited,allJobs,stored,shapes,di,doo,h20,h22,h24,done⟩:=
      native_route_packed_catalog_tags_stably.1 σ g ts v lo (by rw [len];exact ready.rows) (by rw [len];exact ready.arena)
      gV (by rw [len];exact nV) tagWords fits
    rw [len] at bb done bank rows tree perm trace allJobs stored shapes
    change b ≤ 26+6*n+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n at bb
    change a ≤ NativeErrataDepthTags.work n probe parts at ab
    have carry (j : ℕ) (members : j∈([g+20,g+22,g+24] : List ℕ)) : v.mem j=s.mem j := by
      have some : g+20 ≤ j := by simp at members;omega
      exact (frame _ (by omega)).trans (preserve _ (ready.control _ members))
    refine ⟨a+(2+b),base,d,order,visit,by omega,.seq scan (.seq start run),
      bank,chosen,perm,stableOrder,indices,good,tagEq,rows,tree,trace,visited,allJobs,stored,shapes,di.trans (vi.trans ip),doo.trans (vo.trans ot),?_,?_⟩
    · intro j mem
      have equal : d.mem j=v.mem j := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl
        · exact h20
        · exact h22
        · exact h24
      exact equal.trans (carry j mem)
    · intro j low apart held
      exact (done j low apart).trans ((frame j low).trans (preserve j held))
  · intro back
    have go : launch.room := by dsimp [launch,value,slot,cmds,Cmd.room,Expr.need];decide
    exact ⟨native_emit_all_errata_divergence_depths.2 back,go,native_route_packed_catalog_tags_stably.2⟩
