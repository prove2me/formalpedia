-- Prove2me | solution 1 for ssc_d1_machine_hermite_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:22.027033+00:00
-- url     : https://prove2.me/submissions/9338bc53-d819-441c-bd29-e2db0271e2ff

import Definitions.hex_52.hex_5d.Def_SscHermiteCoordinate
import Theorems.hex_74.hex_f0.Thm_ssc_tm_packed_function
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_d6.hex_6c.Thm_ssc_d1_fraction_operations
import Theorems.hex_7a.hex_03.Thm_ssc_d1_grid_fraction
import Theorems.hex_6b.hex_f9.Thm_ssc_d1_hermite_origin

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction

theorem solution :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧ ∀ (a u m p : ℕ) (c : Grid a)
      (data : ∀t : Grid a,ℕ→ZMod (2^nodePrecision u m p t)),
      let h := (3*m+u-1)/u
      let rows := HermiteCoordinate.rows u h (nodePrecision u m p) data
      let word := (packed (![natWord (2^(a+1)),natWord c.val,natWord u,natWord h,natWord p,rows] : Store 6)).map Ssc.bit
      ∃ steps≤(word.length+2)^D,HaltsUsing M word
        (fun out=>out=ResidueFunction.write p (RationalJet.recover u m p (centeredGridRep c) data)) steps ((word.length+2)^D) := by
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p _
  let A := fun j : Fin 6=>size (argument j)
  let f := fun s : Store 6=>ResidueFunction.write (s 4).length
    (rationalResidue (s 4).length (HermiteCoordinate.total (s 0).length (s 1).length (s 2).length (s 3).length (s 5)))
  let F : Routine f := HermiteCoordinate.routine alu (A 0) (A 1) (A 2) (A 3) (A 4) (argument 5)
  obtain ⟨q,M,D,pos,run⟩ := ssc_tm_packed_function F
  refine ⟨q,M,D,pos,?_⟩; intro a u m p c data
  let h := (3*m+u-1)/u
  let rows := HermiteCoordinate.rows u h (nodePrecision u m p) data
  let s : Store 6 := ![natWord (2^(a+1)),natWord c.val,natWord u,natWord h,natWord p,rows]
  let alg : JetProduct.Sound := fun x y D E=>⟨(ssc_d1_fraction_operations x y D E).2.1,(ssc_d1_fraction_operations x y D E).2.2.2⟩
  let add : JetUnits.Sound := fun x y D=>⟨(ssc_d1_fraction_operations x y D D).1,(ssc_d1_fraction_operations x y D D).2.2.1⟩
  have val := HermiteCoordinate.correct ssc_d1_grid_fraction alg add ssc_d1_hermite_origin c u m p data rows (by
    intro t i hi; rw [show CoefficientList.field rows t.val=_ from HermiteCoordinate.atRow _ _ _ _ _]
    exact HermiteQuotient.readData _ _ _ hi)
  have eq : f s=ResidueFunction.write p (RationalJet.recover u m p (centeredGridRep c) data) := by
    change ResidueFunction.write (natWord p).length (rationalResidue (natWord p).length
      (HermiteCoordinate.total (natWord (2^(a+1))).length (natWord c.val).length (natWord u).length (natWord h).length rows))=_
    rw [lengthNat,lengthNat,lengthNat,lengthNat,lengthNat]
    exact congrArg (ResidueFunction.write p) val
  simpa only [eq] using run s
