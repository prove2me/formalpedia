-- Prove2me | solution 1 for HKOT23.BHH.wordMultiplicity_eq_iff_permutation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:33:39.205511+00:00
-- url     : https://prove2.me/submissions/0239a701-53b7-4d76-b927-9503305e935c

import Definitions.hex_1f.hex_a0.Def_HKOT23Verified_HKOT23SymmetricTensorSpan
import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace HKOT23.BHH







theorem wordMultiplicity_fiber_card {K : Type*} [DecidableEq K] {r : ℕ}
    (w : Fin r → K) (k : K) :
    wordMultiplicity w k=Fintype.card {i : Fin r // w i=k} := by
  classical
  simp only [wordMultiplicity,Finsupp.finsetSum_apply,Finsupp.single_apply,Fintype.card_subtype,
    Finset.card_filter,eq_comm]





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {K : Type*} [DecidableEq K] {r : ℕ}
    (w v : Fin r → K) :
    HKOT23.BHH.wordMultiplicity w=HKOT23.BHH.wordMultiplicity v ↔
      ∃ π : Equiv.Perm (Fin r),v ∘ π=w := by
  classical
  constructor
  · intro h
    have hc (k : K) : Fintype.card {i : Fin r // w i=k}=Fintype.card {i : Fin r // v i=k} := by
      simpa only [HKOT23.BHH.wordMultiplicity_fiber_card] using congrArg (fun a : K →₀ ℕ => a k) h
    let e := fun k : K => Fintype.equivOfCardEq (hc k)
    let π : Equiv.Perm (Fin r) := (Equiv.sigmaFiberEquiv w).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv v))
    refine ⟨π,?_⟩
    funext i
    change v (e (w i) ⟨i,rfl⟩).val=w i
    exact (e (w i) ⟨i,rfl⟩).property
  · rintro ⟨π,hπ⟩
    rw [← hπ]
    unfold HKOT23.BHH.wordMultiplicity
    simpa only [Function.comp_apply] using
      (Equiv.sum_comp π (fun i : Fin r => Finsupp.single (v i) 1))
