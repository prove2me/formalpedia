-- Prove2me | Definitions.hex_5a.hex_86.Def_SscJetBounds
-- name    : SscJetBounds
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:11:46.654171+00:00
-- url     : https://prove2.me/theorems/5a860f13-3293-5cd1-967d-543fd85bece2
-- title:
--   Binary lengths of exact rational arrays
-- statement:
--   A shared denominator and a bound on the sum of absolute coefficients control the length of every numerator and denominator.

import Definitions.hex_8a.hex_67.Def_SscJetTape

namespace Ssc.D1.JetBounds

open WordCode WordFunction WordRecords JetTape RationalJet

def denominator (xs : List ℚ) := (xs.map Rat.den).prod
def payload (xs : List ℚ) := (stream (xs.map BinaryRat.write) []).length

theorem absolute (q : ℚ) : (q.num.natAbs:ℚ)=|q| * (q.den:ℚ) := by
  have nz : (q.den:ℚ)≠0 := by exact_mod_cast q.den_nz
  have eq : q*(q.den:ℚ)=q.num := (eq_div_iff nz).mp q.num_div_den.symm
  rw [Nat.cast_natAbs,Int.cast_abs,←eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) q.den)]

theorem numSmall (q : ℚ) : q.num.natAbs<2^(BinaryRat.write q).length := by
  let z := q.num
  have bits : z.natAbs.size≤(BinaryInt.write z).length := by
    cases z with
    | ofNat a => simp [BinaryInt.write,framed]
    | negSucc a =>
      change (a+1).size≤(framed (BinaryNat.write 0) (BinaryNat.write (a+1))).length
      simp [framed]
  have large : (BinaryInt.write q.num).length≤(BinaryRat.write q).length := by simp [BinaryRat.write,framed]
  exact Nat.size_le.mp (bits.trans large)

theorem denSmall (q : ℚ) : q.den<2^(BinaryRat.write q).length := by
  apply Nat.size_le.mp; simp [BinaryRat.write,framed]; omega

theorem weightSmall (q : ℚ) : |q|≤(2:ℚ)^(BinaryRat.write q).length := by
  have d : (1:ℚ)≤q.den := by exact_mod_cast (show 1≤q.den from q.den_pos)
  have num := numSmall q
  have up : (q.num.natAbs:ℚ)≤(2:ℚ)^(BinaryRat.write q).length := by exact_mod_cast num.le
  exact (le_mul_of_one_le_right (abs_nonneg q) d).trans ((absolute q).symm.le.trans up)

theorem payloadCons (q : ℚ) (xs : List ℚ) :
    payload (q::xs)=2*(BinaryRat.write q).length+1+payload xs := by
  change (framed (BinaryRat.write q) (stream (xs.map BinaryRat.write) [])).length=
    2*(BinaryRat.write q).length+1+(stream (xs.map BinaryRat.write) []).length
  simp only [framed,List.length_append,List.length_replicate,List.length_cons]; omega

theorem payloadArray (xs : List ℚ) : (array xs).length=2*xs.length+1+payload xs := by
  simp [array,CoefficientList.table,framed,payload]; omega

theorem commonDen (xs : List ℚ) : common (denominator xs) xs := by
  intro q h
  exact List.dvd_prod (List.mem_map.mpr ⟨q,h,rfl⟩)

theorem denPos (xs : List ℚ) : 0<denominator xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos x.den_pos ih

theorem denFits (xs : List ℚ) : denominator xs≤2^(payload xs) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [payloadCons]
    change x.den*denominator xs≤_
    have small := Nat.mul_le_mul (denSmall x).le ih
    rw [←pow_add] at small
    exact small.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem massFits (xs : List ℚ) : mass xs≤(2:ℚ)^(payload xs) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [payloadCons,mass]
    let u := (BinaryRat.write x).length
    let v := payload xs
    have one : |x|≤(2:ℚ)^(u+v) := (weightSmall x).trans (pow_le_pow_right₀ (by decide) (by dsimp [u]; omega))
    have two : mass xs≤(2:ℚ)^(u+v) := ih.trans (pow_le_pow_right₀ (by decide) (by dsimp [v]; omega))
    have raised : (2:ℚ)^((u+v)+1)≤2^(2*u+1+v) := pow_le_pow_right₀ (by decide) (by omega)
    rw [pow_succ] at raised
    exact (by linarith : |x|+mass xs≤(2:ℚ)^(u+v)*2).trans raised

structure Envelope (xs : List ℚ) (bits : ℕ) : Prop where
  bounded : ∃D:ℕ,0<D ∧ D≤2^bits ∧ common D xs
  norm : mass xs≤(2:ℚ)^bits

theorem enlarge {xs w b} (h : Envelope xs w) (more : w≤b) : Envelope xs b := by
  obtain ⟨D,pos,bound,ok⟩ := h.bounded
  exact ⟨⟨D,pos,bound.trans (Nat.pow_le_pow_right (by decide) more),ok⟩,h.norm.trans (pow_le_pow_right₀ (by decide) more)⟩

theorem stored (xs : List ℚ) : Envelope xs (array xs).length :=
  enlarge (⟨⟨_,denPos xs,denFits xs,commonDen xs⟩,massFits xs⟩ : Envelope xs (payload xs))
    (by rw [payloadArray]; omega)

theorem nonnegative (xs : List ℚ) : 0≤mass xs := by induction xs with | nil => rfl | cons x xs ih => exact add_nonneg (abs_nonneg _) ih

theorem absoluteLe {xs : List ℚ} {q : ℚ} (h : q∈xs) : |q|≤mass xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|k
    · exact le_add_of_nonneg_right (nonnegative xs)
    · exact (ih k).trans (le_add_of_nonneg_left (abs_nonneg x))

theorem elementBits {xs b} (E : Envelope xs b) {q : ℚ} (h : q∈xs) :
    q.den<2^(2*b+1) ∧ q.num.natAbs<2^(2*b+1) := by
  obtain ⟨D,pos,bound,ok⟩ := E.bounded
  have hd := (Nat.le_of_dvd pos (ok q h)).trans bound
  have ht := (absoluteLe h).trans E.norm
  have den : (q.den:ℚ)≤(2:ℚ)^b := by exact_mod_cast hd
  have num := mul_le_mul ht den (Nat.cast_nonneg q.den) (by positivity : (0:ℚ)≤2^b)
  rw [←absolute q,←pow_add] at num
  have qnum : q.num.natAbs≤2^(b+b) := by exact_mod_cast num
  refine ⟨hd.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),qnum.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))⟩

def room (width bits : ℕ) := (14*(2*bits+1)+9)*width+1

theorem tableBound {xs b} (E : Envelope xs b) : (array xs).length≤room xs.length b := by
  let c := 2*b+1
  have small (q : ℚ) (h : q∈xs) : (BinaryRat.write q).length≤7*c+3 := by
    obtain ⟨den,num⟩ := elementBits E h
    have bi := GridConstruction.intWidth q.num c num
    have dn := Nat.size_le.mpr den
    simp only [BinaryRat.write,framed,List.length_append,List.length_replicate,List.length_cons,BinaryNat.length]
    omega
  have aux (ys : List ℚ) (sub : ∀q∈ys,q∈xs) : payload ys≤(14*c+7)*ys.length := by
    induction ys with
    | nil => simp [payload,stream]
    | cons y ys ih =>
      have head := small y (sub _ List.mem_cons_self)
      have tail := ih (fun q h=>sub q (List.mem_cons_of_mem _ h))
      rw [payloadCons,List.length_cons,Nat.mul_succ]; omega
  have cap := aux xs (fun _ h=>h)
  rw [payloadArray]; change _≤(14*c+9)*xs.length+1
  nlinarith

end Ssc.D1.JetBounds


