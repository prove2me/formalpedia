-- Prove2me | solution 1 for ssc_d1_tower_decoder_injective
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:30.291185+00:00
-- url     : https://prove2.me/submissions/22d08416-5aab-4861-9d5e-87dcec36f92b

import Definitions.hex_4c.hex_58.Def_SscSampleInterpolation
import Theorems.hex_c6.hex_92.Thm_ssc_d1_array_basis

open Ssc.D1

private theorem mapped {A B} {n : ℕ} (f : A→B) (x : Vector A n) (i : Fin n) : (x.map f).get i=f (x.get i) := by
  change (x.map f)[i.val]=f x[i.val]
  simp

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (p d k : ℕ) (degree : f.natDegree=d+1) :
    Function.Injective (RingCode.decodeTower (d:=d) (t:=k) f (p+1)) := by
  letI : Fact (1<2^(p+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)⟩
  let g := integralModulus f (Scalars p)
  have gm : g.Monic := mon.map _
  have gd : g.natDegree=d+1 := (mon.natDegree_map _).trans degree
  letI : Nontrivial (AdjoinRoot g) := InterpolationMachine.quotientNontrivial g gm (gd ▸ Nat.succ_pos _)
  let h := (Polynomial.X : Polynomial (AdjoinRoot g))^(k+1)
  let lower := RingCode.evaluate (n:=d+1) (AdjoinRoot.of g) (AdjoinRoot.root g)
  let upper := RingCode.evaluate (n:=k+1) (AdjoinRoot.of h) (AdjoinRoot.root h)
  have first : Function.Injective lower := (ssc_d1_array_basis g gm _ gd).1.injective
  have second : Function.Injective upper := (ssc_d1_array_basis h (Polynomial.monic_X_pow _) _ (Polynomial.natDegree_X_pow _)).1.injective
  have project (x : SampleBlock d k (p+1)) : RingCode.decodeTower f (p+1) x=upper (x.map lower) := by
    simp [RingCode.decodeTower,upper,lower,h,g,RingCode.evaluate,mapped]
  intro x y hxy
  have eq := second ((project x).symm.trans (hxy.trans (project y)))
  apply Vector.ext
  intro j hj
  let i : Fin (k+1) := ⟨j,hj⟩
  have h := congrArg (fun v : Vector (AdjoinRoot g) (k+1)=>v.get i) eq
  simp only [mapped] at h
  exact first h
