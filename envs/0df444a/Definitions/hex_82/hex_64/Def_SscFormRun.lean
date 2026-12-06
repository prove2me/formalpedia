-- Prove2me | Definitions.hex_82.hex_64.Def_SscFormRun
-- name    : SscFormRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:29.290553+00:00
-- url     : https://prove2.me/theorems/8264b514-3ea8-5244-80f5-b02c05f1eb24
-- title:
--   Correctness of the port-form accumulator
-- statement:
--   The compiled loop consumes all serialized terms and its accumulator decodes to the value of the packet's linear form.

import Definitions.hex_53.hex_03.Def_SscFormMachine

namespace Ssc.D1.FormMachine

open WordCode WordCode.Block WordRing WordPlan CoefficientProgram

def term {A} (enc : A→List Bool) (x : ℕ×A) := TapeCodec.natural.write x.1++enc x.2

def update {A} (ops : RingCode A) (bits : List Bool) (acc : A) (x : ℕ×A) :=
  if bits[x.1]?.getD false then ops.add acc x.2 else acc

structure Holds {v A} (K : Kernel v) (params : Store v) (enc : A→List Bool) (bits : List Bool) (w : ℕ)
    (s : Store (v+32)) (raw : List Bool) (acc : A) : Prop where
  env : Agrees K.settings (s ∘ internal v) params
  input : s (publicPort v 0)=raw
  args : s (publicPort v 1)=bits
  width : (s (publicPort v 2)).length=w
  current : s (publicPort v 4)=enc acc

theorem takeOne {v w A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (fixed : ∀ z,(enc z).length=w) (bits rest : List Bool) (j : ℕ) (val acc : A)
    (s : Store (v+32)) (h : Holds K params enc bits w s (term enc (j,val)++rest) acc) :
    Holds K params enc bits w ((step K).proc.result s) rest (update ops bits acc (j,val)) := by
  let t := (words K row).proc.result s
  let src := s ∘ publicPort v
  let out := t ∘ publicPort v
  let b := bits[j]?.getD false
  have real := wordRun K params ops enc valid row s h.env
  have input : src 0=TapeCodec.natural.write j++(enc val++rest) := by simpa [src,term,List.append_assoc] using h.input
  have size : (src 2).length=(enc val).length := h.width.trans (fixed val).symm
  have ⟨tr,tv,tb⟩ := rowView src j (enc val) rest input size
  have r : out 0=rest := (real.visible 0).trans tr
  have y : out 5=enc val := (real.visible 5).trans tv
  have bit : out 6=[b] := (real.visible 6).trans (tb.trans (by change [(src 1)[j]?.getD false]=[bits[j]?.getD false]; rw [show src 1=bits from h.args]))
  have same (i : Reg) (h : i∉([0,5,6]:List Reg)) : out i=src i :=
    (words K row).frame _ (by rw [wordWrites]; simp [row] at h ⊢; tauto) s
  have aa : out 4=enc acc := (same 4 (by decide)).trans h.current
  have bb : out 1=bits := (same 1 (by decide)).trans h.args
  have ww : (out 2).length=w := (congrArg List.length (same 2 (by decide))).trans h.width
  have switch_ : (step K).proc.result s=(adding K b).proc.result t :=
    WordArithmetic.selectRun (publicPort v 6) (adding K) t b [] bit
  rw [switch_]
  cases hb : b with
  | false =>
    have f : bits[j]?.getD false=false := hb
    simpa only [adding,Bool.false_eq_true,if_false,skip,Proc.skip_result,update,f] using
      (show Holds K params enc bits w t rest acc from ⟨real.settings,r,bb,ww,aa⟩)
  | true =>
    let cmd := Cmd.ring .add 4 4 5
    let c := (call K cmd).proc.result t
    have add := WordPlan.runOne K params ops enc valid (s:=t) (x:=out) ⟨fun _=>rfl,real.settings⟩
      (One.ring acc val .add 4 4 5 aa y)
    have keep (i : Reg) (ne : i≠4) : c (publicPort v i)=out i :=
      (call K cmd).frame _ (by rw [callWrites]; exact ne) t
    have dest_ : c (publicPort v 4)=enc (ops.add acc val) := (add.visible 4).trans (Function.update_self ..)
    have f : bits[j]?.getD false=true := hb
    have ready : Holds K params enc bits w c rest (ops.add acc val) :=
      ⟨add.settings,(keep 0 (by decide)).trans r,(keep 1 (by decide)).trans bb,
       (congrArg List.length (keep 2 (by decide))).trans ww,dest_⟩
    simpa only [adding,if_true,update,f] using ready

private theorem dropCount {v w A} (K : Kernel v) (params : Store v) (enc : A→List Bool)
    (bits raw : List Bool) (acc : A) (s : Store (v+32)) (state : Holds K params enc bits w s raw acc) (count : List Bool) :
    Holds K params enc bits w (Function.update s (publicPort v 7) count) raw acc := by
  have same (i : Reg) (ne : i≠7) := Function.update_of_ne ((publicPort v).injective.ne ne) count s
  refine ⟨?_,(same 0 (by decide)).trans state.input,(same 1 (by decide)).trans state.args,
    (congrArg List.length (same 2 (by decide))).trans state.width,(same 4 (by decide)).trans state.current⟩
  intro j hj
  exact (Function.update_of_ne (ip j 7) count s).trans (state.env j hj)

theorem many {v w A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (fixed : ∀ z,(enc z).length=w) (bits rest : List Bool)
    (xs : List (ℕ×A)) (acc : A) (s : Store (v+32)) (count : (s (publicPort v 7)).length=xs.length)
    (h : Holds K params enc bits w s (xs.flatMap (term enc)++rest) acc) :
    Holds K params enc bits w ((loop K).proc.result s) rest (xs.foldl (update ops bits) acc) := by
  induction xs generalizing acc s with
  | nil =>
    have z := (Proc.repeat_empty _ (step K).proc ((step K).frame _ (safe K)) s (List.length_eq_zero_iff.mp count)).1
    change (loop K).proc.result s=s at z
    simpa only [z,List.foldl_nil,List.flatMap_nil,List.nil_append] using h
  | cons x xs ih =>
    obtain ⟨j,val⟩ := x
    obtain ⟨b,bs,eq⟩ := List.exists_cons_of_ne_nil (l:=s (publicPort v 7)) (by intro h; simp [h] at count)
    let a := Function.update s (publicPort v 7) bs
    let t := (step K).proc.result a
    have step_ := (Proc.repeat_step _ (step K).proc ((step K).frame _ (safe K)) s b bs eq).1
    change (loop K).proc.result s=(loop K).proc.result t at step_
    have old := dropCount K params enc bits _ acc s h bs
    have now := takeOne K params ops enc valid fixed bits (xs.flatMap (term enc)++rest) j val acc a
      (by simpa only [List.flatMap_cons,List.append_assoc] using old)
    have size : (t (publicPort v 7)).length=xs.length := by
      rw [show t (publicPort v 7)=bs from ((step K).frame _ (safe K) a).trans (Function.update_self ..)]
      simpa [eq] using count
    rw [step_]
    exact ih _ t size now

theorem run {v w A} (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (valid : Implements K params ops codec.write) (fixed : ∀ z,(codec.write z).length=w)
    (bits tail : List Bool) (form : PortForm A) (s : Store (v+32))
    (config : Agrees K.settings (s ∘ internal v) params)
    (input : s (publicPort v 0)=(TapeCodec.form codec).write form++tail)
    (assignment : s (publicPort v 1)=bits) (width : (s (publicPort v 2)).length=w)
    (zero : s (publicPort v 3)=codec.write ops.zero) :
    Holds K params codec.write bits w ((program K).proc.result s) tail (form.foldl (update ops bits) ops.zero) := by
  let t := (words K header).proc.result s
  let src := s ∘ publicPort v
  let rest := form.flatMap (term codec.write)++tail
  have raw : src 0=TapeCodec.natural.write form.length++rest := by
    have words : term codec.write=(fun x=>TapeCodec.natural.write x.1++codec.write x.2) := rfl
    simpa [rest,src,TapeCodec.form,TapeCodec.list,TapeCodec.pair,words,List.append_assoc] using input
  have h := headerView src form.length rest raw
  have ready := wordRun K params ops codec.write valid header s config
  have count : t (publicPort v 7)=List.replicate form.length true := (ready.visible 7).trans h.2.1
  have preserved (i : Reg) (ne : i∉([7,0,4]:List Reg)) := (words K header).frame (publicPort v i)
    (by rw [wordWrites]; simpa [header] using ne) s
  have rep : Holds K params codec.write bits w t rest ops.zero := ⟨ready.settings,(ready.visible 0).trans h.1,
     (preserved 1 (by decide)).trans assignment,(congrArg List.length (preserved 2 (by decide))).trans width,
     (ready.visible 4).trans (h.2.2.trans zero)⟩
  exact many K params ops codec.write valid fixed bits tail form ops.zero t (by rw [count,List.length_replicate]) rep

theorem value {A R} [CommRing R] (ops : RingCode A) (read : A→R) (alg : ops.Correct read)
    (bits : List Bool) (form : PortForm A) (acc : A) :
    read (form.foldl (update ops bits) acc)=read acc+read (ops.formAt bits form) := by
  induction form generalizing acc with
  | nil => simpa [RingCode.formAt,alg.1]
  | cons pair rest ih =>
    obtain ⟨i,y⟩ := pair
    change read (rest.foldl _ (update ops bits acc (i,y)))=read acc+
      read (if bits[i]?.getD false then ops.add y (ops.formAt bits rest) else ops.formAt bits rest)
    rw [ih]; cases b : bits[i]?.getD false <;> simp [b,update,alg.2.1,add_assoc]

end Ssc.D1.FormMachine


