-- Prove2me | solution 1 for ssc_d1_tower_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:10.620379+00:00
-- url     : https://prove2.me/submissions/815d11c6-6eb8-4358-b87c-bebca5cc7ca7

import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array
import Theorems.hex_2b.hex_cb.Thm_ssc_d1_array_unit
import Theorems.hex_88.hex_2a.Thm_ssc_d1_array_interpolation
import Theorems.hex_79.hex_c0.Thm_ssc_d1_extension_points
namespace TowerInterpolationProof
open Ssc.D1.RingCode

private theorem wordList (n : ℕ) : (bitWords n).Nodup ∧ (bitWords n).length=2^n := by
  induction n with
  | zero => simp [bitWords]
  | succ n ih =>
    have inject (b : Bool) : Function.Injective (fun w : Fin n → Bool => Fin.cons (n:=n) (α:=fun _ => Bool) b w) := by
      intro x y eq
      funext i
      simpa using congrFun eq i.succ
    refine ⟨List.nodup_append.mpr ⟨ih.1.map (inject false),ih.1.map (inject true),?_⟩,
      by simp [bitWords,ih.2,pow_succ,Nat.mul_two]⟩
    intro f hf g hg eq
    subst g
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hf
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hg
    have h := congrFun (ha.trans hb.symm) 0
    simp at h

@[simp] private theorem lookup {A : Type} {n : ℕ} (a : Fin n → A) (i : Fin n) : (Vector.ofFn a).get i=a i := by
  change (Vector.ofFn a)[i.val]=_
  simp

@[simp] private theorem repeated {A : Type} {n : ℕ} (a : A) (i : Fin n) : (Vector.replicate n a).get i=a := by
  change (Vector.replicate n a)[i.val]=_
  simp

private theorem proper {R : Type} [CommRing R] [Nontrivial R] {f : Polynomial R} (mon : f.Monic)
    (pos : 0<f.natDegree) : Nontrivial (AdjoinRoot f) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro top
  have one := mon.eq_one_of_isUnit (Ideal.span_singleton_eq_top.mp top)
  simp [one] at pos

end TowerInterpolationProof

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (d t p : ℕ) (degree : f.natDegree=d+1)
    (low : Vector (ZMod (2^(p+1))) (d+1)) (coeff : ∀ i : Fin (d+1), low.get i=(f.coeff i.val : ZMod (2^(p+1))))
    (values : (Fin (d+1) → Bool) → Vector (Vector (ZMod (2^(p+1))) (d+1)) (t+1))
    (F : Polynomial (Ssc.D1.modularTower f (t+1) (p+1))) (enough : F.natDegree < 2^(d+1))
    (correct : ∀ w, Ssc.D1.RingCode.decodeTower f (p+1) (values w)=F.eval (Ssc.D1.samplePoint f (t+1) (p+1) w)) :
    Ssc.D1.RingCode.readPolynomial (Ssc.D1.RingCode.decodeTower f (p+1))
      (Ssc.D1.RingCode.towerInterpolant low values)=F := by
  classical
  let _ : Fact (1<2^(p+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)⟩
  let g := Ssc.D1.integralModulus f (ZMod (2^(p+1)))
  let v := (Polynomial.X : Polynomial (AdjoinRoot g))^(t+1)
  have monic : g.Monic := mon.map _
  have deg : g.natDegree=d+1 := (mon.natDegree_map _).trans degree
  let _ : Nontrivial (AdjoinRoot g) := TowerInterpolationProof.proper monic (deg ▸ Nat.succ_pos _)
  let _ : Nontrivial (AdjoinRoot v) := TowerInterpolationProof.proper (Polynomial.monic_X_pow _)
    (by rw [Polynomial.natDegree_X_pow]; omega)
  have same : g.map (Ssc.D1.reduction p)=f.map (Int.castRingHom (ZMod 2)) := by
    ext i
    simp [g,Ssc.D1.integralModulus]
  have reducedDegree : (g.map (Ssc.D1.reduction p)).natDegree=d+1 := by
    rw [same]
    exact (mon.natDegree_map _).trans degree
  have units := ssc_d1_extension_points (Nat.succ_pos d) p g (same ▸ irr) reducedDegree
  let base := (Ssc.D1.RingCode.residues (p+1)).quotient low
  let full := Ssc.D1.RingCode.tower (t:=t) (p+1) low
  let read1 := Ssc.D1.RingCode.evaluate (n:=d+1) (AdjoinRoot.of g) (AdjoinRoot.root g)
  let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=t) f (p+1)
  let ψ := AdjoinRoot.of v
  let embed := Ssc.D1.RingCode.constantRow base t
  let bitVec := Ssc.D1.RingCode.bitVector (p:=p+1) (n:=d+1)
  let invDiff := fun x y => embed ((Ssc.D1.RingCode.inverse low (base.sub x y)).getD base.zero)
  have arithmetic : full.Correct read := (ssc_d1_tower_array mon d t (p+1) degree (Nat.succ_pos _) low coeff).1
  have zero : read1 base.zero=0 := by
    simp [read1,base,Ssc.D1.RingCode.quotient,Ssc.D1.RingCode.residues,Ssc.D1.RingCode.evaluate]
  have sub (x y) : read1 (base.sub x y)=read1 x-read1 y := by
    simp [read1,base,Ssc.D1.RingCode.quotient,Ssc.D1.RingCode.residues,Ssc.D1.RingCode.evaluate,
      sub_mul,Finset.sum_sub_distrib]
  have binary (w) : read1 (bitVec w)=AdjoinRoot.mk g (Ssc.D1.binaryPoint w) := by
    unfold read1 Ssc.D1.RingCode.evaluate Ssc.D1.binaryPoint
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
    simp [bitVec,Ssc.D1.RingCode.bitVector]
  have embedded (b) : read (embed b)=ψ (read1 b) := by
    change (∑ i : Fin (t+1), ψ (read1 ((embed b).get i))*(AdjoinRoot.root v)^i.val)=_
    rw [Finset.sum_eq_single (0:Fin (t+1))]
    · simp [embed,Ssc.D1.RingCode.constantRow]
    · intro j _ ne
      simp [embed,Ssc.D1.RingCode.constantRow,ne,zero]
    · simp
  have point (w) : read (embed (bitVec w))=Ssc.D1.samplePoint f (t+1) (p+1) w :=
    (embedded _).trans (congrArg ψ (binary w))
  have lower (i : Fin (d+1)) : low.get i=g.coeff i.val := by simpa [g,Ssc.D1.integralModulus] using coeff i
  have difference (w u : Fin (d+1) → Bool) (ne : w≠u) :
      (read (embed (bitVec w))-read (embed (bitVec u)))*read (invDiff (bitVec w) (bitVec u))=1 := by
    let x := base.sub (bitVec w) (bitVec u)
    have hunit : IsUnit (read1 x) := by
      change IsUnit (read1 (base.sub (bitVec w) (bitVec u)))
      rw [sub,binary,binary]
      exact units _ _ ne
    have search := ssc_d1_array_unit (Nat.succ_pos p) g monic deg low x lower
    have yes := search.2.1.mpr hunit
    cases h : Ssc.D1.RingCode.inverse low x with
    | none => simp [h] at yes
    | some y =>
      have check : read1 x*read1 y=1 := search.2.2 y h
      change (read (embed (bitVec w))-read (embed (bitVec u)))*read (embed ((Ssc.D1.RingCode.inverse low x).getD base.zero))=1
      rw [h]
      simp only [Option.getD_some,embedded,←map_sub,←map_mul,←sub]
      exact (congrArg ψ check).trans (map_one ψ)
  let rows := (Ssc.D1.RingCode.bitWords (d+1)).map (fun w => (bitVec w,values w))
  apply ssc_d1_array_interpolation full read arithmetic embed invDiff rows F
  · exact Or.inr (by simpa [rows,(TowerInterpolationProof.wordList _).2] using enough)
  · apply List.pairwise_map.mpr
    exact (TowerInterpolationProof.wordList (d+1)).1.imp (fun h => difference _ _ h.symm)
  · intro pair hit
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hit
    exact (correct w).trans (congrArg F.eval (point w).symm)
