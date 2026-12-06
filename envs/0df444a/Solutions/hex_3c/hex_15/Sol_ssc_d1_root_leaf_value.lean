-- Prove2me | solution 1 for ssc_d1_root_leaf_value
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:17.274354+00:00
-- url     : https://prove2.me/submissions/333e400b-3f32-4e90-b1d6-f4d2c6f3814b

import Definitions.hex_e4.hex_48.Def_SscRootOutput
import Definitions.hex_89.hex_5c.Def_SscRootParameters
import Theorems.hex_7a.hex_87.Thm_ssc_d1_selected_block_output
import Theorems.hex_64.hex_17.Thm_ssc_d1_modulus_selection
import Theorems.hex_6a.hex_b8.Thm_ssc_d1_leaf_block
import Theorems.hex_46.hex_c3.Thm_ssc_d1_block_tree
import Theorems.hex_b1.hex_1f.Thm_ssc_d1_modulus_search
import Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial

open Ssc Ssc.D1

/-- On the original graph the constant inner coordinates of the direct leaf block
give all requested coefficients at the input precision, for the modulus chosen on tape. -/
theorem solution (C vdeg : ℕ) (density : 0<C) (I : Input) (entry : Entry I)
    (admiss : Admissible C vdeg I) :
    ∃ (d k p : ℕ) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic),
      I.ell=k+1 ∧ I.prec=p+1 ∧ RootParameters.selected C I.s=List.ofFn w ∧
      RootOutput.bits (leafBlock mon d k I.prec (RingCode.bitVector w) (GraphRows.root k I entry w mon))=record I (value I entry) := by
  obtain ⟨d,k,w,mon,len,degree,chosen,out⟩ := ssc_d1_selected_block_output C vdeg density I entry admiss
  obtain ⟨z,hit,_,_,_,irreducible⟩ := (ssc_d1_modulus_search (d+1) (Nat.succ_pos _)).1
  have eq : z=w := Option.some.inj (hit.symm.trans chosen)
  subst z
  let low := fun v=>RingCode.bitVector (p:=v) w
  let G := GraphRows.root k I entry w mon
  have f := ssc_d1_word_polynomial (R:=ℤ) w
  have coeff := GraphRows.modCoeff w
  have same := (ssc_d1_leaf_block mon d k I.prec f.2.1 admiss.2.1 (low I.prec) (coeff I.prec f.2.2) G).trans
    (ssc_d1_block_tree mon irreducible d k f.2.1 low (fun v=>coeff v f.2.2) (choosePlacement I.s) 0 G I.prec).symm
  let p := I.prec-1
  have pos := admiss.2.1
  refine ⟨d,k,p,w,mon,len,by dsimp [p]; omega,?_,?_⟩
  · unfold RootParameters.selected
    rw [←degree,ssc_d1_modulus_selection (d+1) _ _ List.length_replicate List.length_replicate,chosen]
    rfl
  · rw [same]
    unfold blockOutput at out
    rw [←GraphRows.rootEq I entry w mon len] at out
    exact out
