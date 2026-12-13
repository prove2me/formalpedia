-- Prove2me | Definitions.hex_2a.hex_99.Def_DSubmissionAdaptiveNativeFreeFrameFrequencyRoute
-- name    : DSubmissionAdaptiveNativeFreeFrameFrequencyRoute
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T22:02:33.740019+00:00
-- url     : https://prove2.me/theorems/2a993e3b-3f8c-5ba2-a77c-a8c59096caa3
-- title:
--   D module Submission.AdaptiveNative.FreeFrameFrequencyRoute
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_cb.hex_41.Def_DSubmissionAdaptiveNativeFreeFrameEndpointEntry

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The physical free alignment chart at an actual Walsh frequency

Only the adapted prefix changes across the supported child outputs. The
query-selected native bit and the unswapped count spectators remain in their
physical positions. -/
namespace AdaptiveDFT.FreeFrameFrequencyRoute
open OAI.PowerSaving hiding Vec
open OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit)
open AdaptiveProductChart (Anchors)
open PairedWalshProduct (Address PackedHalf selectPaired phase left right)
open ChargedFrameKernel (aux column)
open LinearAuxiliaryMatrixRAM (pack pack_bound Vec)
open FreeFrameCompiledKernel (Geometry)
open FreeFramePhysicalKernel (Coord)
open FreeFrameAuxiliaryCode (counts side extras chirp pack_split bitsWidth)
open FreeFrameWalshAxes (Word)
open LinearPhysicalRouteRAM (Shape active spectator join)
noncomputable section
variable {L a m f : ℕ} {H K : Type*} {C : Coord H K L a} {S : Anchors L a}

def shape (g : Geometry C S) (j : Fin m) (dst : Bool) : Shape := ⟨g.layout,j.val,m-1-j.val,dst⟩
def frequency (g : Geometry C S) (u : Space (Fin f×H)) (c : Fin f) := fun i => u (c,g.front.symm i)
def halfWord (g : Geometry C S) (ha : Even a) (j : Fin m) (x : Address (PackedHalf m (aux L a) f))
    (r : Bool) (u : Space (Fin f×H)) : Word m g.layout.h (g.layout.r+g.layout.tailBits) f :=
  { FreeFrameNumericEntry.word g ha j x r with front := fun i => frequency g u i.1 i.2 }
def candidate (g : Geometry C S) (ha : Even a) (j : Fin m) (x : Address (PackedHalf m (aux L a) f))
    (u v : Space (Fin f×H)) := (halfWord g ha j x false u).pair (halfWord g ha j x true v)
def body (g : Geometry C S) (ha : Even a) (j : Fin m) (x : Address (PackedHalf m (aux L a) f))
    (r : Bool) (u : Space (Fin f×H)) (c : Fin f) := pack (fun i => (halfWord g ha j x r u).half (c,i))
def native (j : Fin m) (x : Address (PackedHalf m (aux L a) f)) (r : Bool) (c : Fin f) :=
  column (side r (selectPaired j x).1) c
def index (g : Geometry C S) (ha : Even a) (j : Fin m) (x : Address (PackedHalf m (aux L a) f))
    (r : Bool) (u : Space (Fin f×H)) (c : Fin f) :=
  let z := native j x r c
  FreeFramePackedIngress.address g.layout (z 0) (g.short ha r z) ⟨pack (frequency g u c),pack_bound _⟩

theorem pack_word {h b : ℕ} (A : Word m h b f) (c : Fin f) :
    pack (fun i => A.half (c,i))=pack (fun i => A.counts (c,i))+
      2^m*(pack (fun i => A.front (c,i))+2^h*pack (fun i => A.rest (c,i))) := by
  let e : Fin m ⊕ (Fin h ⊕ Fin b) ≃ Fin (m+(h+b)) := (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  have hr (t : Fin m ⊕ (Fin h ⊕ Fin b)) : A.half (c,e t)=
      t.elim (fun i => A.counts (c,i)) (Sum.elim (fun i => A.front (c,i)) (fun i => A.rest (c,i))) := by
    change (e.symm (e t)).elim _ _=_
    rw [Equiv.symm_apply_apply]
  rw [pack_split (p:=m) (q:=h+b) _ rfl]
  congr 1
  · apply congrArg pack; funext i; exact hr (.inl i)
  · congr 1
    rw [pack_split (p:=h) (q:=b) _ rfl]
    congr 1
    · apply congrArg pack; funext i; exact hr (.inr (.inl i))
    · congr 1; apply congrArg pack; funext i; exact hr (.inr (.inr i))

theorem body_formula (g : Geometry C S) (ha : Even a) (j : Fin m) (x : Address (PackedHalf m (aux L a) f))
    (r : Bool) (u : Space (Fin f×H)) (c : Fin f) :
    body g ha j x r u c=pack (counts x r c)+2^m*
      (pack (frequency g u c)+g.layout.F*(pack (g.short ha r (native j x r c))/g.layout.F)) := by
  let z := g.short ha r (native j x r c)
  let low := FreeFramePackedIngress.inputPrefix g.layout z
  let high := fun i : Fin (g.layout.r+g.layout.tailBits) =>
    z ⟨g.layout.h+i,by have := i.isLt; unfold FreeFramePackedIngress.width; omega⟩
  have hs := pack_split (p:=g.layout.h) (q:=g.layout.r+g.layout.tailBits) z (Nat.add_assoc ..).symm
  change pack z=pack low+g.layout.F*pack high at hs
  have hl : pack low<g.layout.F := pack_bound _
  have he : pack z/g.layout.F=pack high := by
    rw [hs,Nat.add_mul_div_left _ _ (show 0<g.layout.F from Nat.two_pow_pos _),Nat.div_eq_of_lt hl,zero_add]
  rw [body,pack_word]
  change _=pack (counts x r c)+2^m*(pack (frequency g u c)+g.layout.F*(pack z/g.layout.F))
  rw [he]
  rfl

theorem stride (j : Fin m) : 2^m=2^j.val*(2*2^(m-1-j.val)) := by
  have hm : m=j.val+((m-1-j.val)+1) := by have := j.isLt; omega
  calc _=2^(j.val+((m-1-j.val)+1)) := congrArg (2^·) hm
       _=_ := by rw [pow_add,pow_succ']

theorem parts {J K B cnt z : ℕ} (hJ : 0<J) (hB : B=J*(2*K)) (hp : 0<B) (hc : cnt<B) :
    let x := cnt+B*z
    x/J%2=cnt/J%2 ∧ x/J/2/K=z ∧ spectator J K x=spectator J K cnt := by
  intro x
  have h1 : x/J=cnt/J+2*(K*z) := by
    change (cnt+B*z)/J=_
    rw [hB,mul_assoc,mul_assoc,Nat.add_mul_div_left _ _ hJ]
  have h2 : x/J/2=cnt/J/2+K*z := by rw [h1,Nat.add_mul_div_left _ _ (by decide : 0<2)]
  have ht : x/J/2/K=z := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,←hB]
    exact (Nat.add_mul_div_left _ _ hp).trans (by rw [Nat.div_eq_of_lt hc,zero_add])
  have h0 : x%J=cnt%J := by change (cnt+B*z)%J=_; rw [hB,mul_assoc,Nat.add_mul_mod_self_left]
  exact ⟨by rw [h1,Nat.add_mul_mod_self_left],ht,by simp only [spectator,h0,h2,Nat.add_mul_mod_self_left]⟩

/-- The actual frequency word reaches exactly the numeric alignment row of
the typed kernel and preserves all original count spectators. -/
theorem address_parts (g : Geometry C S) (ha : Even a) (j : Fin m) (dst : Bool) (x : Address (PackedHalf m (aux L a) f))
    (r : Bool) (u : Space (Fin f×H)) (c : Fin f) :
    let s := shape g j dst
    let b := body g ha j x r u c
    active s.J s.K b=index g ha j x r u c ∧ b/s.J%2=(native j x r c 0).val ∧
      spectator s.J s.K b=spectator s.J s.K (pack (counts x r c)) := by
  intro s b
  let z := pack (frequency g u c)+g.layout.F*(pack (g.short ha r (native j x r c))/g.layout.F)
  have h := parts (z:=z) (Nat.two_pow_pos j.val) (stride j) (Nat.two_pow_pos m) (pack_bound (counts x r c))
  have hb : b=pack (counts x r c)+2^m*z := body_formula ..
  rw [←hb] at h
  have he : (counts x r c j).val=(native j x r c 0).val := by cases r <;> rfl
  have h0 := h.1.trans ((bits_div _ (counts x r c) j).trans he)
  exact ⟨congrArg₂ (join 2) h0 h.2.1,h0,h.2.2⟩

theorem span (g : Geometry C S) (j : Fin m) (dst : Bool) :
    (shape g j dst).span=2^(m+(g.layout.h+(g.layout.r+g.layout.tailBits))) := by
  rw [pow_add,stride j]
  change 2^j.val*(2*(2^(m-1-j.val)*2^(g.layout.h+g.layout.r+g.layout.tailBits)))=_
  rw [Nat.add_assoc g.layout.h]
  ring

theorem row_lt (g : Geometry C S) (ha : Even a) (j : Fin m) (dst : Bool) (x : Address (PackedHalf m (aux L a) f))
    (r : Bool) (u : Space (Fin f×H)) (c : Fin f) : body g ha j x r u c<(shape g j dst).span := by
  rw [span]; exact pack_bound _

theorem candidate_loc (g : Geometry C S) (ha : Even a) (j : Fin m) (dst : Bool)
    (x : Address (PackedHalf m (aux L a) f)) (u v : Space (Fin f×H)) :
    let s := shape g j dst
    (bits _).loc (FreeFrameEndpointEntry.packed g m f (candidate g ha j x u v))=
      FreeFrameSignedAddresses.serial s.V (fun c => join s.span (body g ha j x false u c) (body g ha j x true v c)) := by
  intro s
  rw [FreeFrameEndpointEntry.packed_loc,PackedWalshGauge.location_columns]
  change _=∑ c, (body g ha j x false u c+s.span*body g ha j x true v c)*(s.span*s.span)^c.val
  rw [show s.span=_ from span g j dst]
  rfl

/-- Alignment lookup sign at the scheduler address of the supported Walsh
output. The untransformed count bit supplies the missing head chirp. -/
theorem route_phase (g : Geometry C S) (ha : Even a) (j : Fin m) (dst : Bool) (hv : g.layout.Valid)
    (x : Address (PackedHalf m (aux L a) f)) (u v : Space (Fin f×H)) :
    let s := shape g j dst
    let Y := FreeFrameEndpointEntry.packed g m f (candidate g ha j x u v)
    (((s.table f).look ((bits _).loc Y) (0,0)).2:Bit)=
      FreeFrameNumericEntry.alignment g ha j x false u+FreeFrameNumericEntry.alignment g ha j x true v+
      ∑ c, native j x false c 0*native j x true c 0 := by
  intro s Y
  let b := body g ha j x
  let z := fun c => join s.span (b false u c) (b true v c)
  have hz (c : Fin f) : z c<s.V := by
    have hl := row_lt g ha j dst x false u c
    have hr := row_lt g ha j dst x true v c
    change b true v c<s.span at hr
    have hm := Nat.mul_le_mul_left s.span (Nat.succ_le_of_lt hr)
    rw [Nat.mul_succ] at hm
    change b false u c+s.span*b true v c<s.span*s.span
    change b false u c<s.span at hl; omega
  have ht := (FreeFrameSignedAddresses.compiled_columns s hv f z hz).2
  rw [(LinearPhysicalRouteRAM.compile_ok s hv f).result] at ht
  rw [show (bits _).loc Y=_ from candidate_loc g ha j dst x u v,ht]
  simp only [FreeFrameNumericEntry.alignment,←sum_add_distrib]
  apply sum_congr rfl; intro c _
  have hr := FreeFramePackedAlign.compiled_phase s hv (b false u c) (b true v c)
    (row_lt g ha j dst x false u c) (row_lt g ha j dst x true v c) 0 0
  let t := index g ha j x
  have hp := address_parts g ha j dst x false u c
  have hd := address_parts g ha j dst x true v c
  change _=dot _ _ + dot _ _ + _ at hr
  rw [hp.1,hd.1,hp.2.1,hd.2.1,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hr
  change _= (((LinearPhysicalChartsRAM.align _ _ _ _ (t false u c)).2:Bit)+
    ((LinearPhysicalChartsRAM.align _ _ _ _ (t true v c)).2:Bit))+_
  rw [FreeFramePackedAlign.align_phase _ 0 (t false u c),FreeFramePackedAlign.align_phase _ 0 (t true v c)]
  exact hr

end
end AdaptiveDFT.FreeFrameFrequencyRoute


