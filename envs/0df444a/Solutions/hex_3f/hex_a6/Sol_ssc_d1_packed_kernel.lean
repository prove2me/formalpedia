-- Prove2me | solution 1 for ssc_d1_packed_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:45.418978+00:00
-- url     : https://prove2.me/submissions/9100c422-9937-4248-8da5-dd01d022cd6c

import Definitions.hex_1a.hex_ff.Def_SscPackedKernel


theorem solution {n a : ℕ} {K : Type} [DecidableEq K] (place : Fin n → K × Fin (2^a)) (injective : Function.Injective place) :
    (Ssc.D1.packetCenter a).val=2^a ∧
    (∀ x y : Fin (2^a), ((Ssc.D1.displacementIndex x y).val:ℤ)=(2:ℤ)^a+y.val-x.val) ∧
    ∀ i j, Ssc.D1.packedPort place i j=some (Ssc.D1.packetCenter a) ↔ i=j := by
  have center : (Ssc.D1.packetCenter a).val=2^a := by
    rw [Ssc.D1.packetCenter,ZMod.val_natCast,Nat.mod_eq_of_lt]
    rw [pow_succ]
    have := Nat.two_pow_pos a
    omega
  have index (x y : Fin (2^a)) : ((Ssc.D1.displacementIndex x y).val:ℤ)=(2:ℤ)^a+y.val-x.val := by
    have fit : 2^a+y.val-x.val < 2^(a+1) := by rw [pow_succ]; have := y.isLt; omega
    have sub : x.val≤2^a+y.val := by have := x.isLt; omega
    rw [Ssc.D1.displacementIndex,ZMod.val_natCast,Nat.mod_eq_of_lt fit, Nat.cast_sub sub]
    push_cast
    rfl
  refine ⟨center,index,?_⟩
  intro i j
  constructor
  · intro eq
    by_cases key : (place i).1=(place j).1
    · have loc : Ssc.D1.displacementIndex (place i).2 (place j).2=Ssc.D1.packetCenter a := by
        simpa [Ssc.D1.packedPort,key] using eq
      have same := index (place i).2 (place j).2
      rw [loc,center,Nat.cast_pow,Nat.cast_ofNat] at same
      exact injective (Prod.ext key (Fin.ext (by omega)))
    · simp [Ssc.D1.packedPort,key] at eq
  · rintro rfl
    simp [Ssc.D1.packedPort,Ssc.D1.displacementIndex,Ssc.D1.packetCenter]
