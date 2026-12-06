-- Prove2me | solution 1 for ssc_d1_leaf_record_sum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:20.344337+00:00
-- url     : https://prove2.me/submissions/1aaee2fe-8142-4b38-898a-7530a74c877a

import Definitions.hex_26.hex_83.Def_SscGraphRows
import Theorems.hex_96.hex_7b.Thm_ssc_d1_leaf_fold
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array
import Theorems.hex_21.hex_58.Thm_ssc_d1_tower_decoder_injective
import Theorems.hex_3b.hex_6c.Thm_ssc_d1_block_points
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial

open Ssc Ssc.D1 Ssc.D1.LeafProduct Ssc.D1.LeafSumMachine

private theorem readProducts {A R X : Type} [CommRing R] (ops : RingCode A) (read : A→R) (ok : ops.Correct read)
    (term : X→A) (xs : List X) (a : A) :
    read (xs.foldl (fun s x=>ops.mul s (term x)) a)=read a*(xs.map (fun x=>read (term x))).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,ok.2.2.2,List.map_cons,List.prod_cons,mul_assoc]

private theorem prefixRead {n d k} (I : Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (q : ℕ) (rows : List (Row n I.left I.right d k)) {R : Type} [CommRing R] (read : SampleBlock d k q→R)
    (ok : (RingCode.tower (t:=k) q (RingCode.bitVector w)).Correct read) (j : ℕ) :
    read (prefixSum I entry w mon q rows j)=∑ i∈Finset.range j, read (total I entry w mon q rows i) := by
  induction j with
  | zero => simp [prefixSum,ok.1]
  | succ j ih => rw [prefixSum,ok.2.1,ih,Finset.sum_range_succ]

/-- The physical enumeration of a graph frame has exactly the same value as the
mathematical contraction leaf, including empty sides, empty port lists and width zero
for the assignment counter. -/
theorem solution {d k} (I : Input) (entry : Entry I) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (p : ℕ) (G : PortNetwork (integralTower (wordPolynomial w) (k+1))) (refs : Fin G.left ⊕ Fin G.right→VertexRecord I.left I.right d k)
    (exact_ : ∀ i bits,(refs i).value mon (fun v=>RingCode.bitVector (p:=v) w) (GraphRows.root k I entry w mon) bits=G.entryOf i bits) :
    prefixSum I entry w mon (p+1) (GraphRows.rows G refs) (2^G.edges)=leafBlock mon d k (p+1) (RingCode.bitVector w) G := by
  classical
  let f := wordPolynomial (R:=ℤ) w
  let low := RingCode.bitVector (p:=p+1) w
  let ops := RingCode.tower (t:=k) (p+1) low
  let one := RingCode.towerScalar (t:=k) low 1
  let read := RingCode.decodeTower (d:=d) (t:=k) f (p+1)
  let arr := fun v=>RingCode.encodeTower d k mon (p+1) (towerTransfer (residueHom (p+1)) f (k+1) v)
  let L := fun i x=>arr (G.leftEntry i x)
  let R := fun i x=>arr (G.rightEntry i x)
  let g := fun x : Fin G.edges→Bool=>vertexProduct G.leftPort (fun i b=>read (L i b)) x * vertexProduct G.rightPort (fun i b=>read (R i b)) x
  let rows := GraphRows.rows G refs
  have data := ssc_d1_word_polynomial (R:=ℤ) w
  have ok := (ssc_d1_tower_array mon d k (p+1) data.2.1 (Nat.succ_pos p) low (GraphRows.modCoeff w _ data.2.2)).1
  have inject := ssc_d1_tower_decoder_injective mon p d k data.2.1
  have unit : read one=1 := ((ssc_d1_block_points f d k (p+1) low).1 1).trans (map_one _)
  have each (i : Fin G.left ⊕ Fin G.right) (args : List Bool) :
      VertexCall.value I entry w mon (refs i) args=G.entryOf i args := (GraphRows.entryEq ..).trans (exact_ i args)
  have result (j : ℕ) : read (total I entry w mon (p+1) rows j)=g (assignment G.edges j) := by
    let x := assignment G.edges j
    let h := factor (k:=k) I entry w mon (p+1) x
    change read (rows.foldl (fun s r=>ops.mul s (h r)) one)=_
    rw [readProducts ops read ok h rows one,unit,one_mul]
    have left (i : Fin G.left) : h (G.leftPort i,refs (.inl i))=L i ((G.leftPort i).map x) :=
      congrArg arr (each (.inl i) _)
    have right (i : Fin G.right) : h (G.rightPort i,refs (.inr i))=R i ((G.rightPort i).map x) :=
      congrArg arr (each (.inr i) _)
    simp only [rows,GraphRows.rows,List.map_append,List.map_map,Function.comp_apply,List.prod_append,Function.comp_def,left,right,
      g,vertexProduct,Fin.prod_univ_def,x]
  have bottom : read (leafBlock mon d k (p+1) low G)=∑ x : Fin G.edges→Bool,g x :=
    ssc_d1_leaf_fold ops read ok one unit G.leftPort G.rightPort L R
  apply inject
  change read (prefixSum I entry w mon (p+1) rows (2^G.edges))=read (leafBlock mon d k (p+1) low G)
  rw [prefixRead I entry w mon (p+1) rows read ok,bottom]
  simp only [result]
  rw [←Fin.sum_univ_eq_sum_range]
  exact (GraphRows.rankEquiv G.edges).sum_comp g
