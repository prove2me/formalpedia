-- Prove2me | Definitions.hex_1b.hex_b8.Def_SscGridConstruction
-- name    : SscGridConstruction
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:10:23.57779+00:00
-- url     : https://prove2.me/theorems/1bb834c7-f47a-5f63-b05a-975be4560600
-- title:
--   Construction of the shifted grid numerator
-- statement:
--   Compiles the product of the shifted integer factors and bounds the stored coefficient record throughout the computation.

import Definitions.hex_a2.hex_17.Def_SscGridPolynomial
import Definitions.hex_00.hex_70.Def_SscWordFold

namespace Ssc.D1.GridConstruction

open WordCode WordCode.WordFunction WordCode.WordRecords CoefficientList BinaryMagnitude

def bits (N t : ℕ) := (2*(N+t+1))*N+1
def room (N t : ℕ) := (6*bits N t+5)*(N+1)+1

theorem magnitude (z : ℤ) (N t k : ℕ) (h : k≤N) (bound : z.natAbs≤(2*(N+t+1))^k) : z.natAbs<2^bits N t := by
  let base := 2*(N+t+1)
  have a : base^k≤(2^base)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
  have b : 2^(base*k)≤2^(base*N) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)
  rw [←pow_mul] at a
  have last : 2^(base*N)<2^(base*N+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact bound.trans_lt ((a.trans b).trans_lt last)

theorem intWidth (z : ℤ) (c : ℕ) (bound : z.natAbs<2^c) : (BinaryInt.write z).length≤3*c+1 := by
  have a : z.toNat≤z.natAbs := by cases z <;> simp
  have b : (-z).toNat≤z.natAbs := by cases z <;> simp
  have pa := Nat.size_le.mpr (a.trans_lt bound)
  have pb := Nat.size_le.mpr (b.trans_lt bound)
  simp [BinaryInt.write,framed]; omega

theorem tableWidth (xs : List ℤ) (c : ℕ) (bound : ∀v∈xs,Int.natAbs v<2^c) :
    (table BinaryInt.write xs).length≤(6*c+5)*xs.length+1 := by
  have streamFit (ys : List ℤ) (ok : ∀v∈ys,Int.natAbs v<2^c) :
      (stream (ys.map BinaryInt.write) []).length≤(6*c+3)*ys.length := by
    induction ys with
    | nil => simp [stream]
    | cons z ys ih =>
      have p := intWidth z c (ok z (by simp))
      have t := ih (fun v hv=>ok v (List.mem_cons_of_mem _ hv))
      change (framed (BinaryInt.write z) (stream (ys.map BinaryInt.write) [])).length≤_
      simp only [framed,List.length_append,List.length_replicate,List.length_cons,Nat.mul_succ]
      omega
  have z := streamFit xs bound
  simp only [table,framed,List.length_append,List.length_replicate,List.length_cons,lengthNat]
  nlinarith

theorem traceSize (N t r i : ℕ) (h : i≤N) : (table BinaryInt.write (stages N t r i)).length≤room N t := by
  obtain ⟨len,values⟩ := stageBound N t r i h
  apply (tableWidth _ (bits N t) (fun v hv=>magnitude _ _ _ _ h (values _ hv))).trans
  unfold room; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

def difference {n} {a b : Store n→ℕ} (A : Number a) (B : Number b) : Number (fun s=>a s-b s) :=
  (size (skip A B)).convert (fun s=>by simp)

def step (N t r i : ℕ) (raw : List Bool) :=
  let j := N-1-i
  if j=r then raw else linearWord ((t:ℤ)-j) N raw

noncomputable def machine {n} {N t r i : Store n→ℕ} {x : Store n→List Bool}
    (sound : Sound) (D : Number N) (T : Number t) (R : Number r) (I : Number i) (X : Routine x) :
    Routine (fun s=>step (N s) (t s) (r s) (i s) (x s)) := by
  let j := difference (pred D) I
  let z := BinaryInt.balance sound (BinaryNat.fromNumber sound T) (BinaryNat.fromNumber sound j)
  let slope := BinaryInt.ofNat (BinaryNat.fromNumber sound D)
  apply (whenTrue (eqTest j R) X (row sound z slope X)).convert
  intro s; simp [step,linearWord]

noncomputable def build {n} {N t r : Store n→ℕ} (sound : Sound) (D : Number N) (T : Number t) (R : Number r) :
    Routine (fun s=>table BinaryInt.write (stages (N s) (t s) (r s) (N s))) := by
  let p := plus (times (times (constant 2) (plus (plus D T) (constant 1))) D) (constant 1)
  let c := plus (times (plus (times (constant 6) p) (constant 5)) (plus D (constant 1))) (constant 1)
  let f := machine sound (lift (lift D)) (lift (lift T)) (lift (lift R)) (size (argument (0:Fin (n+2)))) (argument 1)
  let seed := literal (n:=n) (table BinaryInt.write [1])
  apply (WordFold.routine f seed D c).convert
  intro s
  let N := N s
  let t := t s
  let r := r s
  let u := fun i=>table BinaryInt.write (stages N t r i)
  apply WordFold.trace (u:=u)
  · intro i hi
    change step N t r (natWord i).length (u i)=u (i+1)
    rw [lengthNat]
    change (if N-1-i=r then u i else linearWord ((t:ℤ)-(N-1-i:ℕ)) N (u i))=table BinaryInt.write (factor N t r (N-1-i) (stages N t r i))
    by_cases h : N-1-i=r
    · simp [h,factor,u]
    · simp only [h,if_false,factor]; exact linearTable .. 
  · intro i hi; exact traceSize _ _ _ _ hi

theorem numerator {a} (t r : Grid a) : stages (2^(a+1)) t.val r.val (2^(a+1))=gridNumerator t r := by
  let N := 2^(a+1)
  rw [stages,composition,gridNumerator]
  have run (ls : List ℕ) (small : ∀j∈ls,j<N) :
      ls.foldr (factor N t.val r.val) [1]=ls.foldr (fun (j : ℕ) xs=>if (j:Grid a)=r then xs else
        multiplyLinear ((t.val:ℤ)-(j:Grid a).val) ((2:ℤ)^(a+1)) xs) [1] := by
    induction ls with
    | nil => rfl
    | cons j ls ih =>
      have v : (j:Grid a).val=j := ZMod.val_natCast_of_lt (small j (by simp))
      have eq : (j:Grid a)=r ↔ j=r.val := ⟨fun h=>v.symm.trans (congrArg ZMod.val h), fun h=>ZMod.val_injective _ (v.trans h)⟩
      rw [List.foldr_cons,List.foldr_cons,factor,ih (fun j hj=>small j (List.mem_cons_of_mem _ hj))]
      simp only [eq,v,N,Nat.cast_pow,Nat.cast_ofNat]
  exact run (List.range N) (fun _ hj=>List.mem_range.mp hj)

end Ssc.D1.GridConstruction


