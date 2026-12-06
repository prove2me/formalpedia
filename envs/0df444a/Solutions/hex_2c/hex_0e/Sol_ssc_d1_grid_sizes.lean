-- Prove2me | solution 1 for ssc_d1_grid_sizes
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:36.618396+00:00
-- url     : https://prove2.me/submissions/be470a69-a95f-4685-b405-d5b74e29d68f

import Definitions.hex_f8.hex_82.Def_SscGridEvaluation
import Mathlib.Data.Int.Lemmas
namespace GridSizeProof
open Ssc.D1

private def mass : List ℤ → ℕ
  | [] => 0
  | x::xs => x.natAbs+mass xs

private theorem sumLength (xs ys : List ℤ) :
    (RingCode.addCoefficients integerCode xs ys).length=max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [RingCode.addCoefficients]
  | cons x xs ih =>
    cases ys with
    | nil => simp [RingCode.addCoefficients]
    | cons y ys => simp [RingCode.addCoefficients,ih]

private theorem sumMass (xs ys : List ℤ) :
    mass (RingCode.addCoefficients integerCode xs ys) ≤ mass xs+mass ys := by
  induction xs generalizing ys with
  | nil => simp [RingCode.addCoefficients,mass]
  | cons x xs ih =>
    cases ys with
    | nil => simp [RingCode.addCoefficients,mass]
    | cons y ys =>
      change (x+y).natAbs+mass (RingCode.addCoefficients integerCode xs ys) ≤ (x.natAbs+mass xs)+(y.natAbs+mass ys)
      exact (Nat.add_le_add (Int.natAbs_add_le x y) (ih ys)).trans_eq (by omega)

private theorem scaleMass (c : ℤ) (xs : List ℤ) : mass (xs.map (c*·))=c.natAbs*mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [List.map_cons,mass,Int.natAbs_mul,ih,Nat.mul_add]

private theorem linearBounds (b m : ℤ) (xs : List ℤ) :
    (multiplyLinear b m xs).length=xs.length+1 ∧ mass (multiplyLinear b m xs)≤(b.natAbs+m.natAbs)*mass xs := by
  unfold multiplyLinear
  refine ⟨by rw [sumLength]; simp,?_⟩
  apply (sumMass _ _).trans
  simp [mass,scaleMass,Nat.add_mul]

private theorem memberBound {c : ℤ} {xs : List ℤ} (h : c∈xs) : c.natAbs≤mass xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|mem
    · simp [mass]
    · have := ih mem
      simp only [mass]
      omega

end GridSizeProof

theorem solution {a : ℕ} (t r : Ssc.D1.Grid a) :
    let N := 2^(a+1)
    (Ssc.D1.gridNumerator t r).length ≤ N+1 ∧
      (∀ c ∈ Ssc.D1.gridNumerator t r, Int.natAbs c ≤ (2*N)^N) ∧
      (Ssc.D1.derivativeAt t).natAbs ≤ N^N := by
  classical
  let N := 2^(a+1)
  have pos : 0<N := Nat.two_pow_pos _
  have pos' : 0<2*N := by omega
  have diff (q : Ssc.D1.Grid a) : ((t.val:ℤ)-q.val).natAbs ≤ N :=
    Int.natAbs_coe_sub_coe_le_of_le t.val_lt.le q.val_lt.le
  let step := fun (k : ℕ) (xs : List ℤ) =>
    let q := (k:Ssc.D1.Grid a)
    if q=r then xs else Ssc.D1.multiplyLinear ((t.val:ℤ)-q.val) ((2:ℤ)^(a+1)) xs
  have bounded (js : List ℕ) : (js.foldr step [1]).length ≤ js.length+1 ∧
      GridSizeProof.mass (js.foldr step [1]) ≤ (2*N)^js.length := by
    induction js with
    | nil => simp [GridSizeProof.mass]
    | cons k ks ih =>
      let q := (k:Ssc.D1.Grid a)
      let xs := ks.foldr step [1]
      change (step k xs).length ≤ (ks.length+1)+1 ∧ GridSizeProof.mass (step k xs) ≤ (2*N)^(ks.length+1)
      by_cases eq : q=r
      · have skip : step k xs=xs := if_pos eq
        rw [skip]
        exact ⟨ih.1.trans (Nat.le_succ _),ih.2.trans (Nat.pow_le_pow_right pos' (Nat.le_succ _))⟩
      · have run : step k xs=Ssc.D1.multiplyLinear ((t.val:ℤ)-q.val) ((2:ℤ)^(a+1)) xs := if_neg eq
        rw [run]
        obtain ⟨len,norm⟩ := GridSizeProof.linearBounds ((t.val:ℤ)-q.val) ((2:ℤ)^(a+1)) xs
        refine ⟨len ▸ Nat.succ_le_succ ih.1,?_⟩
        rw [pow_succ' (2*N) ks.length]
        apply norm.trans (Nat.mul_le_mul ?_ ih.2)
        have slope : ((2:ℤ)^(a+1)).natAbs=N := by simp [N]
        rw [slope]
        have := diff q
        omega
  have all := bounded (List.range N)
  simp only [List.length_range] at all
  have denom (T : Finset (Ssc.D1.Grid a)) :
      (T.prod (fun q => (t.val:ℤ)-q.val)).natAbs ≤ N^T.card := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert q T fresh ih =>
      rw [Finset.prod_insert fresh,Finset.card_insert_of_notMem fresh,Int.natAbs_mul,pow_succ' N T.card]
      exact Nat.mul_le_mul (diff q) ih
  refine ⟨all.1,fun c h => (GridSizeProof.memberBound h).trans all.2,?_⟩
  apply (denom _).trans
  apply Nat.pow_le_pow_right pos
  exact (Finset.card_le_univ _).trans_eq (ZMod.card _)
