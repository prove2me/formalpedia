-- Prove2me | solution 1 for ssc_d1_block_output
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:16.583484+00:00
-- url     : https://prove2.me/submissions/8ea8c42b-c457-4583-919a-ae36b3e94e37

import Definitions.hex_a1.hex_40.Def_SscBlockOutput
import Theorems.hex_46.hex_c3.Thm_ssc_d1_block_tree
import Theorems.hex_f8.hex_34.Thm_ssc_d1_recursive_output
import Theorems.hex_ac.hex_f9.Thm_ssc_d1_recursive_value
namespace BlockOutputProof

@[simp] private theorem lookup {A : Type} {n : ℕ} (a : Fin n → A) (i : Fin n) : (Vector.ofFn a).get i=a i := by
  change (Vector.ofFn a)[i.val]=_
  simp

end BlockOutputProof

theorem solution (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I) {f : Polynomial ℤ}
    (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2)))) (d k : ℕ)
    (degree : f.natDegree=d+1) (len : I.ell=k+1) (pos : 0<I.prec)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (i : Fin (d+1)), (low v).get i=(f.coeff i.val : ZMod (2^v))) :
    Ssc.D1.blockOutput I entry mon d k len low=Ssc.D1.record I (Ssc.D1.value I entry) := by
  cases I with
  | mk s p ell l r e lp rp ld rd =>
    change ell=k+1 at len
    subst ell
    let I : Ssc.D1.Input := ⟨s,p,k+1,l,r,e,lp,rp,ld,rd⟩
    let G := Ssc.D1.rootNetwork I entry mon
    have fp : 0<f.natDegree := degree ▸ Nat.succ_pos _
    refine Eq.trans ?_ (ssc_d1_recursive_output I entry mon fp irr (Nat.succ_pos k) pos)
    unfold Ssc.D1.blockOutput Ssc.D1.treeOutput
    change ((List.finRange (k+1)).flatMap (fun j => (List.finRange p).map (fun b =>
      ((((Ssc.D1.blockTree mon d k low (Ssc.D1.choosePlacement s) 0 G p).get j).get 0).val).testBit b.val))) =
      (List.finRange (k+1)).flatMap (fun j => (List.finRange p).map (fun b =>
        ((Ssc.D1.baseCoordinate (mon.map _) (k+1) (Ssc.D1.evaluateTree mon (k+1) (Ssc.D1.choosePlacement s) 0 G p) j.val).val).testBit b.val))
    rw [ssc_d1_block_tree mon irr d k degree low coeff,ssc_d1_recursive_value mon fp irr (k+1) (Nat.succ_pos k)]
    simp only [Ssc.D1.RingCode.encodeTower,BlockOutputProof.lookup]
    rfl
