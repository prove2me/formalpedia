-- Prove2me | Definitions.hex_21.hex_e9.Def_DSubmissionAdaptiveNativeFreeFrameMatchedEntry
-- name    : DSubmissionAdaptiveNativeFreeFrameMatchedEntry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T22:03:32.049283+00:00
-- url     : https://prove2.me/theorems/21e9d954-2beb-5482-aa18-aa77d3c68937
-- title:
--   D module Submission.AdaptiveNative.FreeFrameMatchedEntry
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_2a.hex_99.Def_DSubmissionAdaptiveNativeFreeFrameFrequencyRoute

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The supported physical entries and their common-address test -/
namespace AdaptiveDFT.FreeFrameMatchedEntry
open OAI.PowerSaving hiding Vec
open OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit)
open AdaptiveProductChart (Anchors)
open PairedWalshProduct (Address PackedHalf selectPaired phase)
open ChargedFrameKernel (aux)
open LinearAuxiliaryMatrixRAM (pack pack_bound Vec)
open FreeFrameCompiledKernel (Geometry)
open FreeFramePhysicalKernel (Coord)
open FreeFrameAuxiliaryCode (counts chirp pack_split bitsWidth)
open FreeFrameEndpointEntry (original packed chart)
open FreeFrameFrequencyRoute (shape native body candidate index frequency)
open LinearPhysicalRouteRAM (Shape join spectator)
noncomputable section
variable {L a m f : ℕ} {H K : Type*} {C : Coord H K L a} {S : Anchors L a}

def route (g : Geometry C S) (j : Fin m) (dst : Bool) (hv : g.layout.Valid) (f : ℕ) :
    ChargedBundleSemantics.Chart (f*(2*(m+aux L a))) where
  tape := (shape g j dst).table f
  length := by
    rw [LinearPhysicalRouteRAM.Shape.table,AdaptiveSignedRoutingRAM.liftColumns_len]
    change ((shape g j dst).span*(shape g j dst).span)^f=_
    rw [FreeFrameFrequencyRoute.span,bitsWidth,←pow_add,←pow_mul]
    congr 1; ring
  bounded := (LinearPhysicalRouteRAM.table_permutation (shape g j dst) hv f).1
  injective := (LinearPhysicalRouteRAM.table_permutation (shape g j dst) hv f).2

def routing (g : Geometry C S) (ha : Even a) (j : Fin m) (dst : Bool) (hv : g.layout.Valid)
    (x : Address (PackedHalf m (aux L a) f)) (u v : Space (Fin f×H)) :=
  ChargedBundleSemantics.code (route g j dst hv f) (packed g m f (candidate g ha j x u v))

def contribution (g : Geometry C S) (ha : Even a) (j : Fin m) (dst : Bool) (hv : g.layout.Valid)
    (x : Address (PackedHalf m (aux L a) f)) (u v : Space (Fin f×H)) : ℂ :=
  let A := chart g ha m f
  let Y := packed g m f (candidate g ha j x u v)
  let X := original m (aux L a) f x
  let t := if dst then FreeBundleSemantics.targetEntry (m:=m) (h:=g.layout.h) A X Y
    else FreeBundleSemantics.sourceEntry (m:=m) (h:=g.layout.h) A Y X
  FreeQueryMixingRAM.signedValue (routing g ha j dst hv x u v).2 t

theorem signs (n : ℕ) (hn : n<2) (v : ℂ) :
    FreeQueryMixingRAM.signedValue n v=sign (n:Bit)*v := by
  interval_cases n <;> simp [FreeQueryMixingRAM.signedValue,sign]

theorem phase_eq (j : Fin m) (x : Address (PackedHalf m (aux L a) f)) :
    phase (selectPaired j x).1=(∑ c, native j x false c 0*native j x true c 0)+chirp x := by
  rw [FreeFrameNativeCoordinates.packed_phase,sum_add_distrib]
  congr 1
  apply sum_congr rfl; intro c _
  simp only [LinearAuxiliaryMatrixRAM.parity_pack,ZMod.natCast_zmod_val]
  rfl

/-- The actual signed scatter or gather coefficient at its supported child
word has the full native phase and typed translated prefix character. -/
theorem contribution_eq (g : Geometry C S) (ha : Even a) (j : Fin m) (dst : Bool) (hv : g.layout.Valid)
    (x : Address (PackedHalf m (aux L a) f)) (u v : Space (Fin f×H)) :
    contribution g ha j dst hv x u v=
      sign (phase (selectPaired j x).1)*FreeFrameNumericEntry.signed g ha j x u v := by
  let R := route g j dst hv f
  let Y := packed g m f (candidate g ha j x u v)
  have hn : (routing g ha j dst hv x u v).2<2 := (R.bounded _ (((bits _).bd Y).trans_eq R.length.symm)).2
  have h := FreeFrameEndpointEntry.entries g ha j x (candidate g ha j x u v)
  have e := FreeFrameFrequencyRoute.route_phase g ha j dst hv x u v
  change ((routing g ha j dst hv x u v).2:Bit)=_ at e
  unfold contribution
  rw [signs _ hn,e,phase_eq]
  let A := FreeFrameNumericEntry.alignment g ha j x false u+FreeFrameNumericEntry.alignment g ha j x true v
  let b := ∑ c, native j x false c 0*native j x true c 0
  let N := m+(g.layout.h+(g.layout.r+g.layout.tailBits))
  let W := BundleFiberSemantics.entry (FreeBundleSemantics.pick N m g.layout.h)
    (PackedWalshGauge.reaxis N f (candidate g ha j x u v)) (PackedWalshGauge.reaxis N f (FreeFrameAuxiliaryCode.preword g ha j x))
  cases dst <;> simp only [Bool.false_eq_true,ite_false,ite_true,h.1,h.2]
  all_goals change sign (A+b)*(sign (chirp x)*W)=sign (b+chirp x)*(sign A*W); rw [sign_add A b,sign_add b (chirp x)]; ring

def low (j : Fin m) (x : Vec m) : Vec j.val := fun i => x ⟨i,by have := i.isLt; have := j.isLt; omega⟩
def high (j : Fin m) (x : Vec m) : Vec (m-1-j.val) := fun i => x ⟨j.val+1+i,by have := i.isLt; have := j.isLt; omega⟩
theorem pack_cons {n : ℕ} (x : Bit) (v : Vec n) : pack (Fin.cases x v)=x.val+2*pack v := by
  simp only [pack,bits_loc,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ,mul_sum]
  congr 1; apply sum_congr rfl; intro i _; ring
theorem spectator_pack (j : Fin m) (x : Vec m) :
    spectator (2^j.val) (2^(m-1-j.val)) (pack x)=join (2^j.val) (pack (low j x)) (pack (high j x)) := by
  let q := m-1-j.val
  have hm : j.val+(q+1)=m := by dsimp [q]; have := j.isLt; omega
  let t : Vec (q+1) := fun i => x ⟨j.val+i,by have := i.isLt; omega⟩
  have ht : t=Fin.cases (x j) (high j x) := by
    funext i; induction i using Fin.cases with
    | zero => rfl
    | succ i => apply congrArg x; apply Fin.ext; change j.val+(i.val+1)=j.val+1+i.val; omega
  have h := pack_split x hm
  change pack x=pack (low j x)+2^j.val*pack t at h
  rw [h,ht,pack_cons]
  simp [spectator,Nat.mod_eq_of_lt (pack_bound _),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (pack_bound _),Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.div_eq_of_lt (x j).val_lt,Nat.mod_eq_of_lt (pack_bound (high j x))]

theorem same_spectator (j : Fin m) (x y : Vec m) :
    spectator (2^j.val) (2^(m-1-j.val)) (pack x)=spectator (2^j.val) (2^(m-1-j.val)) (pack y) ↔
      ∀ k : Fin m,k≠j → x k=y k := by
  rw [spectator_pack,spectator_pack]
  constructor
  · intro e k hk
    have el := congrArg (·%2^j.val) e
    have eh := congrArg (·/2^j.val) e
    simp only [join,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (pack_bound _)] at el
    simp only [join,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (pack_bound _),zero_add] at eh
    by_cases h : k.val<j.val
    · exact congrFun ((bits _).inj el) ⟨k,h⟩
    · have hne : k.val≠j.val := fun eq => hk (Fin.ext eq)
      let i : Fin (m-1-j.val) := ⟨k.val-(j.val+1),by have := k.isLt; omega⟩
      have eq : j.val+1+i.val=k.val := by dsimp [i]; omega
      have hh := congrFun ((bits _).inj eh) i
      simpa only [high,Fin.mk.injEq,eq] using hh
  · intro he
    have eq {n : ℕ} (v : Fin n → Fin m) (hv : ∀ i, v i≠j) : (fun i => x (v i))=fun i => y (v i) :=
      funext fun i => he _ (hv i)
    unfold low high
    congr 2 <;> apply eq <;> intro i hi <;> have := congrArg Fin.val hi <;> have := i.isLt <;> simp only at * <;> omega

def keep (j : Fin m) (x : Address (PackedHalf m (aux L a) f)) (c : Fin f) :=
  let k := fun r => spectator (2^j.val) (2^(m-1-j.val)) (pack (counts x r c))
  (k false,k true)

theorem keep_iff (j : Fin m) (x y : Address (PackedHalf m (aux L a) f)) :
    (∀ c,keep j x c=keep j y c) ↔ (selectPaired j x).2=(selectPaired j y).2 := by
  constructor
  · intro he; funext i
    rcases i with ⟨c,k,hk⟩|⟨c,k,hk⟩
    · exact (same_spectator j _ _).mp (congrArg Prod.fst (he c)) k hk
    · exact (same_spectator j _ _).mp (congrArg Prod.snd (he c)) k hk
  · intro he c
    apply Prod.ext
    · exact (same_spectator j _ _).mpr fun k hk => congrFun he (.inl (c,⟨k,hk⟩))
    · exact (same_spectator j _ _).mpr fun k hk => congrFun he (.inr (c,⟨k,hk⟩))

def residual (g : Geometry C S) (ha : Even a) (j : Fin m) (x : Address (PackedHalf m (aux L a) f))
    (r : Bool) : Space (Fin f×K) := fun i =>
  (g.row ha r (native j x r i.1) ⟨0,Nat.two_pow_pos _⟩).rest i.2

theorem live (g : Geometry C S) (ha : Even a) (j : Fin m) (dst : Bool) (x : Address (PackedHalf m (aux L a) f))
    (r : Bool) (u : Space (Fin f×H)) (c : Fin f) :
    FreeFrameCommonAddress.live (shape g j dst) g.front g.back (body g ha j x r u c)=
      (fun i => u (c,i),fun i => residual g ha j x r (c,i)) := by
  let l := g.layout
  let v := native j x r c
  let z := g.short ha r v
  let k : Fin l.F := ⟨pack (frequency g u c),pack_bound _⟩
  let b : Fin l.F := ⟨0,Nat.two_pow_pos _⟩
  have h := FreeFrameFrequencyRoute.address_parts g ha j dst x r u c
  unfold FreeFrameCommonAddress.live
  rw [h.1]
  apply Prod.ext
  · change (FreeFramePackedAlign.freq l (FreeFramePackedIngress.address l (v 0) z k)) ∘ g.front=_
    rw [FreeFramePackedIngress.frequency]; funext t; simp [frequency]
  · have hh := FreeFramePackedIngress.slice_frequency l 0 (v 0) z k b
    exact congrArg (fun A => A.rest ∘ g.back) hh

open FreeFrameCommonAddress (Compatible)
variable {T : Anchors L a} {D : Coord K H L a}

/-- Equality of the two actual signed router output addresses is equivalent
to the four opposite residual equations and equality of the native spectators. -/
theorem matching (src : Geometry C S) (dst : Geometry D T) (ha : Even a) (j : Fin m)
    (hs : src.layout.Valid) (ht : dst.layout.Valid)
    (hc : Compatible (shape src j false) (shape dst j true) src.front src.back dst.front dst.back)
    (x y : Address (PackedHalf m (aux L a) f)) (u v : Space (Fin f×H)) (p q : Space (Fin f×K)) :
    (routing src ha j false hs x u v).1=(routing dst ha j true ht y p q).1 ↔
      u=residual dst ha j y true ∧ v=residual dst ha j y false ∧
      p=residual src ha j x true ∧ q=residual src ha j x false ∧ (selectPaired j x).2=(selectPaired j y).2 := by
  let s := shape src j false
  let t := shape dst j true
  let B := body src ha j x
  let G := body dst ha j y
  have h := FreeFrameCommonAddress.compiler_columns_matching s t hs ht rfl rfl rfl rfl src.front src.back dst.front dst.back hc
    (B false u) (B true v) (G false p) (G true q) (FreeFrameFrequencyRoute.row_lt src ha j false x false u) (FreeFrameFrequencyRoute.row_lt src ha j false x true v)
    (FreeFrameFrequencyRoute.row_lt dst ha j true y false p) (FreeFrameFrequencyRoute.row_lt dst ha j true y true q)
  rw [(LinearPhysicalRouteRAM.compile_ok s hs f).result,(LinearPhysicalRouteRAM.compile_ok t ht f).result] at h
  unfold routing ChargedBundleSemantics.code
  rw [FreeFrameFrequencyRoute.candidate_loc src ha j false,FreeFrameFrequencyRoute.candidate_loc dst ha j true]
  refine h.trans ?_
  dsimp only
  simp only [B,G,s,t,live,(FreeFrameFrequencyRoute.address_parts ..).2.2]
  rw [←keep_iff]
  change (∀ i, ((_ = _ ∧ _ = _) ∧ (_ = _ ∧ _ = _) ∧ keep j x i=keep j y i)) ↔ _
  constructor
  · intro h
    exact ⟨funext fun ⟨i,k⟩ => congrFun (h i).1.1 k,funext fun ⟨i,k⟩ => congrFun (h i).2.1.1 k,
      funext fun ⟨i,k⟩ => (congrFun (h i).2.1.2 k).symm,funext fun ⟨i,k⟩ => (congrFun (h i).1.2 k).symm,fun i => (h i).2.2⟩
  · rintro ⟨rfl,rfl,rfl,rfl,he⟩ i
    exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,he i⟩

end
end AdaptiveDFT.FreeFrameMatchedEntry


