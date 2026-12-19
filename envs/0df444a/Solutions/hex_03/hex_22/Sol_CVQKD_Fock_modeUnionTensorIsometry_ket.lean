-- Prove2me | solution 1 for CVQKD.Fock.modeUnionTensorIsometry_ket
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:27.247003+00:00
-- url     : https://prove2.me/submissions/1a577dbd-0133-44d2-a9a0-e136ef780764

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor

noncomputable section

/-! Concrete product-coordinate embedding of the algebraic Hilbert tensor product.
No completeness or surjectivity of the algebraic tensor product is asserted. -/
open scoped TensorProduct
open CVQKD
open CVQKD.Fock
variable {ι κ : Type*}
variable {M N : Type*}
variable [DecidableEq M] [DecidableEq N]

theorem solution (d : Occupation M) (e : Occupation N) :
    modeUnionTensorIsometry (occupationKet d ⊗ₜ[ℂ] occupationKet e) =
      occupationKet (d.sumElim e) := by
  apply lp.ext
  funext a
  rw [modeUnionTensorIsometry_tmul_apply]
  simp only [occupationKet_apply]
  have ha : a = d.sumElim e ↔ (Finsupp.sumFinsuppEquivProdFinsupp a).1 = d ∧
      (Finsupp.sumFinsuppEquivProdFinsupp a).2 = e := by
    change a = Finsupp.sumFinsuppEquivProdFinsupp.symm (d, e) ↔ _
    rw [Equiv.eq_symm_apply]
    exact Prod.ext_iff
  simp only [ha]
  split_ifs <;> simp_all
