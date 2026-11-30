-- Prove2me | Definitions.hex_58.hex_65.Def_CB_80
-- name    : CB_80
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:59:42.427402+00:00
-- url     : https://prove2.me/theorems/5865a837-616e-527f-af93-eb88ab253747
-- title:
--   Coordinating Boundaries library, part 80
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Poly1` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_71`, `Definitions.Def_CB_22`, `Definitions.Def_CB_23`, `Definitions.Def_CB_26`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_8f.hex_e8.Def_CB_71
import Definitions.hex_96.hex_96.Def_CB_22
import Definitions.hex_01.hex_3d.Def_CB_23
import Definitions.hex_f5.hex_33.Def_CB_26

section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.CC
open Alg Alg.Exact
abbrev encJ : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)
abbrev encSt : St ↪ List Bool := encPair encNat (encPair encNat encS)
abbrev encOSt : Option St ↪ List Bool := encOption encSt
section
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem feasB_np {L : γ → LInst} {s : γ → LSched}
    (hL : ComputableInPolyTime L encIn encL) (hs : ComputableInPolyTime s encIn encS) :
    ComputableInPolyTime (fun x => Alg.feasB (L x) (s x)) encIn encBool := by
  have h := Alg.feasB_polytime'.comp (hL.prod hs)
  exact h
@[fun_prop] theorem better_np {L : γ → LInst} {s t : γ → LSched}
    (hL : ComputableInPolyTime L encIn encL) (hs : ComputableInPolyTime s encIn encS)
    (ht : ComputableInPolyTime t encIn encS) :
    ComputableInPolyTime (fun x => Alg.better (L x) (s x) (t x)) encIn encS := by
  have h := Alg.better_polytime'.comp (hL.prod (hs.prod ht))
  exact h
@[fun_prop] theorem some_np {β : Type} {encB : β ↪ List Bool} {v : γ → β}
    (hv : ComputableInPolyTime v encIn encB) :
    ComputableInPolyTime (fun x => some (v x)) encIn (encOption encB) := by
  have h := (ComputableTidilyInPolyTime.optionSome encB).computableInPolyTime.comp hv
  exact h
@[fun_prop] theorem append_single_np {β : Type} {encB : β ↪ List Bool} {l : γ → List β} {v : γ → β}
    (hl : ComputableInPolyTime l encIn (encList encB)) (hv : ComputableInPolyTime v encIn encB) :
    ComputableInPolyTime (fun x => l x ++ [v x]) encIn (encList encB) := by
  fun_prop
end
def ext' (L : LInst) (st : St) (j : ℕ) : Option St :=
  if max st.2.1 (job L j).2.1 + (job L j).1 ≤ (job L j).2.2 then
    some (st.1, max st.2.1 (job L j).2.1 + (job L j).1,
      st.2.2 ++ [(j, st.1, max st.2.1 (job L j).2.1)])
  else if st.1 + 1 < L.1 then
    (if (job L j).2.1 + (job L j).1 ≤ (job L j).2.2 then
      some (st.1 + 1, (job L j).2.1 + (job L j).1, st.2.2 ++ [(j, st.1 + 1, (job L j).2.1)])
    else none)
  else none
theorem ext_eq' : ext = ext' := by
  funext L st j
  unfold ext ext'
  split_ifs <;> simp_all
local notation "CT" => ComputableTidilyInPolyTime
section
variable {γ : Type} {enc : γ ↪ List Bool}
theorem maxT {a b : γ → ℕ} (ha : CT a enc encNat) (hb : CT b enc encNat) :
    CT (fun x => max (a x) (b x)) enc encNat := by
  have : (fun x => max (a x) (b x)) = fun x => if a x ≤ b x then b x else a x := by
    funext x; exact max_def _ _
  rw [this]
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' ha hb) hb ha
theorem appendT {β : Type} {encB : β ↪ List Bool} {l : γ → List β} {v : γ → β}
    (hl : CT l enc (encList encB)) (hv : CT v enc encB) :
    CT (fun x => l x ++ [v x]) enc (encList encB) := by
  fun_prop
theorem someT {β : Type} {encB : β ↪ List Bool} {v : γ → β} (hv : CT v enc encB) :
    CT (fun x => some (v x)) enc (encOption encB) :=
  (ComputableTidilyInPolyTime.optionSome encB).comp hv
theorem addT {a b : γ → ℕ} (ha : CT a enc encNat) (hb : CT b enc encNat) :
    CT (fun x => a x + b x) enc encNat := ComputableTidilyInPolyTime.binary_add' ha hb
end
abbrev encE : (LInst × St × ℕ) ↪ List Bool := encPair encL (encPair encSt encNat)
theorem ext_tidy : CT (fun x : LInst × St × ℕ => ext x.1 x.2.1 x.2.2) encE encOSt := by
  rw [ext_eq']
  unfold ext'
  have hL : CT (fun x : LInst × St × ℕ => x.1) encE encL := by fun_prop
  have hi : CT (fun x : LInst × St × ℕ => x.2.1.1) encE encNat := by fun_prop
  have hf : CT (fun x : LInst × St × ℕ => x.2.1.2.1) encE encNat := by fun_prop
  have hs : CT (fun x : LInst × St × ℕ => x.2.1.2.2) encE encS := by fun_prop
  have hj : CT (fun x : LInst × St × ℕ => x.2.2) encE encNat := by fun_prop
  have hjob := Alg.job_poly hL hj
  have hp : CT (fun x : LInst × St × ℕ => (job x.1 x.2.2).1) encE encNat :=
    (ComputableTidilyInPolyTime.fst _ _).comp hjob
  have hr : CT (fun x : LInst × St × ℕ => (job x.1 x.2.2).2.1) encE encNat :=
    (ComputableTidilyInPolyTime.fst _ _).comp ((ComputableTidilyInPolyTime.snd _ _).comp hjob)
  have hd : CT (fun x : LInst × St × ℕ => (job x.1 x.2.2).2.2) encE encNat :=
    (ComputableTidilyInPolyTime.snd _ _).comp ((ComputableTidilyInPolyTime.snd _ _).comp hjob)
  have hm := maxT hf hr
  have hfin := addT hm hp
  have hm1 : CT (fun x : LInst × St × ℕ => x.1.1) encE encNat := by fun_prop
  have hi1 := addT hi (ComputableTidilyInPolyTime.const 1)
  have hrp := addT hr hp
  have hA := someT (hi.prod (hfin.prod (appendT hs (hj.prod (hi.prod hm)))))
  have hB := someT (hi1.prod (hrp.prod (appendT hs (hj.prod (hi1.prod hr)))))
  have hnone : CT (fun _ : LInst × St × ℕ => (none : Option St)) encE encOSt :=
    ComputableTidilyInPolyTime.const _
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' hfin hd) hA
    (ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_lt' hi1 hm1)
      (ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' hrp hd) hB hnone)
      hnone)
section
variable {γ : Type} {enc : γ ↪ List Bool}
theorem fstT {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool} {f : γ → α × β}
    (hf : CT f enc (encPair eA eB)) : CT (fun x => (f x).1) enc eA :=
  (ComputableTidilyInPolyTime.fst _ _).comp hf
theorem sndT {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool} {f : γ → α × β}
    (hf : CT f enc (encPair eA eB)) : CT (fun x => (f x).2) enc eB :=
  (ComputableTidilyInPolyTime.snd _ _).comp hf
theorem okSt_tidy {L : γ → LInst} {st : γ → St} (hL : CT L enc encL) (hst : CT st enc encSt) :
    CT (fun x => okSt (L x) (st x)) enc encBool := by
  unfold okSt
  have h1 := Alg.feasB_poly hL (sndT (sndT hst))
  have h2 := ComputableTidilyInPolyTime.binary_lt' (fstT hst) (fstT hL)
  have hc : CT (fun x => capOf (L x)) enc encNat := capOf_poly.tidy.comp hL
  have h3 := ComputableTidilyInPolyTime.binary_le' (fstT (sndT hst)) hc
  exact ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.bool_and' h1 h2) h3
theorem keyLt_eq (a b : St) : keyLt a b =
    (if a.1 < b.1 then true else (decide (a.1 ≤ b.1) && decide (a.2.1 < b.2.1))) := by
  unfold keyLt
  by_cases h : a.1 < b.1
  · simp [h]
  · rw [if_neg h]
    by_cases h2 : a.1 ≤ b.1
    · have : a.1 = b.1 := by omega
      simp [h, this]
    · simp [h, h2]; omega
theorem keyLt_tidy {a b : γ → St} (ha : CT a enc encSt) (hb : CT b enc encSt) :
    CT (fun x => keyLt (a x) (b x)) enc encBool := by
  simp only [keyLt_eq]
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_lt' (fstT ha) (fstT hb))
    (ComputableTidilyInPolyTime.const true)
    (ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.binary_le' (fstT ha) (fstT hb))
      (ComputableTidilyInPolyTime.binary_lt' (fstT (sndT ha)) (fstT (sndT hb))))
theorem pickB_tidy {b c : γ → Option St} (hb : CT b enc encOSt) (hc : CT c enc encOSt) :
    CT (fun x => pickB (b x) (c x)) enc encOSt := by
  unfold pickB
  refine ComputableTidilyInPolyTime.optionElimWithInput hc hb ?_
  have hb' : CT (fun p : γ × St => b p.1) (encPair enc encSt) encOSt := hb.comp (fstT ComputableTidilyInPolyTime.id')
  have hcv : CT (fun p : γ × St => p.2) (encPair enc encSt) encSt := sndT ComputableTidilyInPolyTime.id'
  refine ComputableTidilyInPolyTime.optionElimWithInput hb' (someT hcv) ?_
  have hc2 : CT (fun p : (γ × St) × St => p.1.2) (encPair (encPair enc encSt) encSt) encSt :=
    sndT (fstT ComputableTidilyInPolyTime.id')
  have hb2 : CT (fun p : (γ × St) × St => p.2) (encPair (encPair enc encSt) encSt) encSt :=
    sndT ComputableTidilyInPolyTime.id'
  exact ComputableTidilyInPolyTime.cond (keyLt_tidy hc2 hb2) (someT hc2) (someT hb2)
end
section
variable {γ : Type} {enc : γ ↪ List Bool}
theorem minUT {a b : γ → ℕ} (ha : CT a enc encUnary) (hb : CT b enc encNat) :
    CT (fun x => min (a x) (b x)) enc encUnary :=
  ComputableInPolyTime.binary_min_unary.tidy.comp (ha.prod hb)
theorem xorT {a b : γ → ℕ} (ha : CT a enc encNat) (hb : CT b enc encNat) :
    CT (fun x => a x ^^^ b x) enc encNat :=
  ComputableInPolyTime.binary_xor.tidy.comp (ha.prod hb)
theorem extT {L : γ → LInst} {st : γ → St} {j : γ → ℕ} (hL : CT L enc encL) (hst : CT st enc encSt)
    (hj : CT j enc encNat) : CT (fun x => ext (L x) (st x) (j x)) enc encOSt :=
  ext_tidy.comp (hL.prod (hst.prod hj))
end
def candAt' (L : LInst) (K : ℕ) (col : List ℕ) (tab : List (Option St)) (S j : ℕ) : Option St :=
  if min K (col.getD j 0) < K then
    (if S.testBit (min K (col.getD j 0)) then
      (tab.getD (S ^^^ 2 ^ min K (col.getD j 0)) none).elim none
        (fun st => (ext L st j).elim none (fun st' => if okSt L st' then some st' else none))
    else none)
  else none
theorem candAt_eq' : candAt = candAt' := by
  funext L K col tab S j
  unfold candAt candAt' colr
  rw [min_comm (col.getD j 0) K]
  by_cases h1 : min K (col.getD j 0) < K
  · rw [if_pos h1]
    by_cases h2 : S.testBit (min K (col.getD j 0)) = true
    · rw [if_pos ⟨h1, h2⟩, if_pos h2]
      rcases tab.getD (S ^^^ 2 ^ min K (col.getD j 0)) none with _ | st
      · rfl
      · simp only [Option.bind_some, Option.elim]
        rcases ext L st j with _ | st'
        · rfl
        · simp only [Option.filter]
    · rw [if_neg (fun h => h2 h.2), if_neg h2]
  · rw [if_neg (fun h => h1 h.1), if_neg h1]
abbrev encC : (LInst × ℕ × List ℕ × List (Option St) × ℕ × ℕ) ↪ List Bool :=
  encPair encL (encPair encUnary (encPair (encList encNat) (encPair (encList encOSt) (encPair encNat encNat))))
theorem candAt_tidy : CT (fun x : LInst × ℕ × List ℕ × List (Option St) × ℕ × ℕ =>
    candAt x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encC encOSt := by
  rw [candAt_eq']
  unfold candAt'
  have hid := ComputableTidilyInPolyTime.id' (encIn := encC)
  have hL := fstT hid
  have hK := fstT (sndT hid)
  have hcol := fstT (sndT (sndT hid))
  have htab := fstT (sndT (sndT (sndT hid)))
  have hS := fstT (sndT (sndT (sndT (sndT hid))))
  have hj := sndT (sndT (sndT (sndT (sndT hid))))
  have hg := ComputableTidilyInPolyTime.listGetD_binary (encA := encNat) (0 : ℕ) hcol hj
  have hc := minUT hK hg
  have hpow := ComputableTidilyInPolyTime.binary_two_pow.comp hc
  have hidx := xorT hS hpow
  have hlook := ComputableTidilyInPolyTime.listGetD_binary (encA := encOSt) (none : Option St) htab hidx
  have hnone : CT (fun _ : LInst × ℕ × List ℕ × List (Option St) × ℕ × ℕ => (none : Option St))
    encC encOSt := ComputableTidilyInPolyTime.const _
  have hbody : CT (fun p : (LInst × ℕ × List ℕ × List (Option St) × ℕ × ℕ) × St =>
      (ext p.1.1 p.2 p.1.2.2.2.2.2).elim none (fun st' => if okSt p.1.1 st' then some st' else none))
      (encPair encC encSt) encOSt := by
    have hid2 := ComputableTidilyInPolyTime.id' (encIn := encPair encC encSt)
    have hL2 := fstT (fstT hid2)
    have hj2 := sndT (sndT (sndT (sndT (sndT (fstT hid2)))))
    have hst2 := sndT hid2
    refine ComputableTidilyInPolyTime.optionElimWithInput (extT hL2 hst2 hj2)
      (ComputableTidilyInPolyTime.const _) ?_
    have hid3 := ComputableTidilyInPolyTime.id' (encIn := encPair (encPair encC encSt) encSt)
    have hL3 := fstT (fstT (fstT hid3))
    have hs3 := sndT hid3
    exact ComputableTidilyInPolyTime.cond (okSt_tidy hL3 hs3) (someT hs3)
      (ComputableTidilyInPolyTime.const _)
  have hel := ComputableTidilyInPolyTime.optionElimWithInput
    (body := fun (x : LInst × ℕ × List ℕ × List (Option St) × ℕ × ℕ) (st : St) =>
      (ext x.1 st x.2.2.2.2.2).elim none (fun st' => if okSt x.1 st' then some st' else none))
    hlook hnone hbody
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt' hc hK)
    (ComputableTidilyInPolyTime.cond (ComputableTidilyInPolyTime.binary_testBit hS hc) hel hnone) hnone
end CoordBoundaries.Throughput.CC
end


