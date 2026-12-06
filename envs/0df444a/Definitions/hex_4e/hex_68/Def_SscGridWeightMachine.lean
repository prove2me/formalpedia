-- Prove2me | Definitions.hex_4e.hex_68.Def_SscGridWeightMachine
-- name    : SscGridWeightMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:12:15.394356+00:00
-- url     : https://prove2.me/theorems/4e6802c0-e130-59fd-8914-34f354cd4f69
-- title:
--   Sampled weight input
-- statement:
--   Serialize the grid size, coordinates, precision, modulus and evaluation point for a uniform machine.

import Definitions.hex_bd.hex_b2.Def_SscGridHorner

namespace Ssc.D1.GridWeightMachine

open WordCode WordCode.WordFunction WordCode.WordRecords

def arguments (s : Store 8) : Store 5 :=
  ![s 0,s 1,s 2,s 3,GridFractions.compute (s 4).length (s 5).length (s 6).length (s 7).length]

noncomputable def program (sound : BinaryMagnitude.Sound) : Routine (fun s : Store 8=>GridSample.horner (arguments s)) := by
  let x := fun j : Fin 8=>argument j
  let coeff := GridFractions.generate sound (size (x 4)) (size (x 5)) (size (x 6)) (size (x 7))
  let q : ∀j : Fin 5,Routine (fun s : Store 8=>arguments s j) :=
    Fin.cases (x 0) (Fin.cases (x 1) (Fin.cases (x 2) (Fin.cases (x 3) (Fin.cases coeff (fun i=>Fin.elim0 i)))))
  exact compose (GridSample.evaluate sound) q

def raw (s : List Bool) : Store 8 := fun j=>PackingPair.index j.val s

noncomputable def machine (sound : BinaryMagnitude.Sound) :
    Routine (fun s : Store 1=>GridSample.horner (arguments (raw (s 0)))) :=
  compose (f:=fun s : Store 8=>GridSample.horner (arguments s)) (g:=fun (j : Fin 8) (s : Store 1)=>PackingPair.index j.val (s 0)) (program sound) (fun j=>selectWord (argument (0:Fin 1)) (constant j.val))

def input {a d k p : ℕ} (c h r : Grid a) (low : Fin (d+1)→Bool) (z : SampleBlock d k (p+1)) :=
  packed (![List.ofFn low,natWord (p+1),natWord (k+1),(TapeCodec.block d k (p+1)).write z,natWord (2^(a+1)),
    natWord c.val,natWord h.val,natWord r.val] : Store 8)

theorem correct (sound : TowerFunction.Sound) {a d k p : ℕ} (c h r : Grid a) (w : Fin (d+1)→Bool)
    (ok : ∀q∈gridCoefficients c h r,Odd (Rat.den q)) (z : SampleBlock d k (p+1)) :
    let low := RingCode.bitVector (p:=p+1) w
    let ops := RingCode.tower (t:=k) (p+1) low
    GridSample.horner (arguments (raw (input c h r w z)))=(TapeCodec.block d k (p+1)).write
      (ops.gridEvaluation (p+1) (RingCode.towerScalar low) c h r z) := by
  have decode (s : Store 8) : raw (packed s)=s := funext (PackingScore.atIndex s)
  rw [input,decode]
  change GridSample.horner ![List.ofFn w,natWord (p+1),natWord (k+1),(TapeCodec.block d k (p+1)).write z,
    GridFractions.compute (natWord (2^(a+1))).length (natWord c.val).length (natWord h.val).length (natWord r.val).length]=_
  simp only [lengthNat,GridFractions.correct]
  exact GridSample.fromTable sound w _ ok z

end Ssc.D1.GridWeightMachine


