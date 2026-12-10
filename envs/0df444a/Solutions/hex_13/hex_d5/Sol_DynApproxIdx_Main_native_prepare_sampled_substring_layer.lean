-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_sampled_substring_layer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:10:16.40916+00:00
-- url     : https://prove2.me/submissions/7284aa81-cecb-4326-a2fb-d87bcf17da65

import Definitions.hex_6d.hex_9d.Def_DynApproxIdx_Main_NativePrepareSampledLayer
import Theorems.hex_d2.hex_e8.Thm_DynApproxIdx_Main_native_split_substring_compression_jobs
import Theorems.hex_68.hex_9f.Thm_DynApproxIdx_Main_native_read_fringe_cache_arguments
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM SignatureArena TemporarySideJournal NativeLazyParseSide NativeNumericFormation
open NativeFragmentSplit NativeFragmentEndpoint NativeSubstringLayerSplit NativeFringeLayerController NativeHalfFringeDispatch SubstringFringeView NativePrepareSampledLayer
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

private theorem jobsLen (name : ParseSymbol→ℕ) (j : Tasks) : (j.words name).length ≤ 19 := by
  cases j <;> simp [Tasks.words,Arm.words]

private theorem observed {w : ℕ} (s : Config w) : Matches (TemporarySideJournal.observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

theorem solution : NativePrepareSampledLayer.Spec := by
  intro σ w pc j S C h P ω s ready wide here entry
  let u:=TemporarySideJournal.observe s
  obtain ⟨mode,out,lo,order,fit,lp,rp,lf,rf,vs,sw,r16,r17,r18,r19,r20,r36,r37,r44,r45,r50,r46,front,hl,hf,hrg,r63,h13,h14,h15,h16,f13,f14,f15,f16⟩:=ready
  obtain ⟨a,v,ac,tr,words,next,growth,token,coord,endBound,vi,vo,frame⟩:=
    native_split_substring_compression_jobs.1 j.step (cap σ) j.C j.q j.root j.out j.lp j.rp j.decode j.name j.tree u j.view
      lo order fit lp rp lf rf vs sw r16 r17 r18 r19 r20 r36 r37 r44 r45 r50 r46 front
  rw [mode] at tr
  have keepH (i : ℕ) (first:13 ≤ i) (last:i ≤ 16) : v.mem (h+i)=u.mem (h+i) := by
    apply frame _
    · simp [NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch];omega
    · rcases hrg with before|after
      · exact .inl (by omega)
      · exact .inr (by omega)
    · have lg:=jobsLen j.name j.jobs
      change (Tasks.words j.name (tasks j.step (NativeFragmentEndpoint.words j.decode j.tree) j.view j.lp j.rp)).length ≤ 19 at lg
      rcases hrg with before|after
      · exact .inl (by omega)
      · exact .inr (by omega)
  have keep63 : v.mem 63=u.mem 63 := frame 63 (by decide) (.inl (by omega)) (.inl (by omega))
  obtain ⟨d,tr',g40,g41,g42,g43,di,doo,frame'⟩:=native_read_fringe_cache_arguments.1 (cap σ) h C.planes v hl hf
    (keep63.trans r63) ((keepH 13 (by decide) (by decide)).trans h13) ((keepH 14 (by decide) (by decide)).trans h14)
    ((keepH 15 (by decide) (by decide)).trans h15) ((keepH 16 (by decide) (by decide)).trans h16) f13 f14 f15 f16
  have exec : BEval (cap σ) program u (a+4) d := .seq tr tr'
  have room : program.room := ⟨native_split_substring_compression_jobs.2 .pairs,native_read_fringe_cache_arguments.2⟩
  obtain ⟨n,nt,stop,match_,progress,peaks⟩:=native_command_link _ room σ w wide u d (a+4) exec P ω pc s entry here (observed s)
  let z:=run P ω s n
  have amount : n ≤ budget j := by
    apply nt.trans
    exact Nat.mul_le_mul_left _ (by omega)
  have restore (i : ℕ) (nr:i∉NativeFringeCacheArguments.changed) : d.mem i=v.mem i := frame' _ nr
  have phys (i : ℕ) (a:Outside 64 i) : (z.mem i).toNat=d.mem i := match_.mem i a
  have copy (i : ℕ) (lt:i<(j.jobs.words j.name).length) : (TemporarySideJournal.observe z).mem (j.out+i)=(j.jobs.words j.name)[i]! := by
    change (z.mem (j.out+i)).toNat=(_[i]!)
    exact (phys _ (.inr (by omega))).trans ((restore _ (by simp [NativeFringeCacheArguments.changed];omega)).trans (words i lt))
  have nextEq : (tasks j.step (NativeFragmentEndpoint.words j.decode j.tree) j.view j.lp j.rp).view j.step=j.next := next
  rw [nextEq] at growth token coord endBound
  refine ⟨n,amount,stop,⟨copy,next,growth,token,coord,endBound,?_,?_,?_,?_,match_.input.trans (di.trans vi),match_.output.trans (doo.trans vo),?_⟩,
    fun _ hi=>(progress _ hi).2.2,?_⟩
  · exact (phys 40 (.inl (by decide))).trans g40
  · exact (phys 41 (.inl (by decide))).trans g41
  · exact (phys 42 (.inl (by decide))).trans g42
  · exact (phys 43 (.inl (by decide))).trans g43
  · intro i outside free away out_
    have nf := Finset.notMem_union.mp free
    exact BitVec.eq_of_toNat_eq ((phys i outside).trans ((restore i nf.2).trans (frame i nf.1 away out_)))
  · intro k hk
    exact ⟨(peaks k hk).1,(peaks k hk).2.trans (add_le_add le_rfl (by exact_mod_cast hk))⟩
