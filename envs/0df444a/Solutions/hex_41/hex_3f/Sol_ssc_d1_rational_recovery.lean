-- Prove2me | solution 1 for ssc_d1_rational_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:49.434696+00:00
-- url     : https://prove2.me/submissions/0b5f2630-260a-4a4b-92c4-79fa564026a2

import Theorems.hex_a4.hex_2f.Thm_ssc_d1_rational_weight
import Theorems.hex_05.hex_68.Thm_ssc_d1_rational_arithmetic
namespace RationalRecoveryProof
open Ssc.D1

private theorem input {p : ℕ} (order : ℕ) (data : ℕ → ZMod (2^p)) :
    RingCode.readPolynomial id (RationalJet.inputJet order data)=jetFromResidues order data := by
  ext j
  rw [ssc_d1_rational_arithmetic.2.2.2,jetFromResidues,Polynomial.finsetSum_coeff]
  by_cases hj : j<order
  · simp [RationalJet.inputJet,Polynomial.coeff_monomial,Finset.sum_ite_eq',hj]
  · simp [RationalJet.inputJet,Polynomial.coeff_monomial,Finset.sum_ite_eq',hj]

private theorem quotient {a p : ℕ} (rep : Grid a → ℤ) (u h : ℕ) (t : Grid a) (data : ℕ → ZMod (2^p)) :
    RingCode.readPolynomial id (RationalJet.quotientJet rep u h t data)=
      jetFromResidues (h*(u-gridLevel t)) data*inverseJet (h*(u-gridLevel t)) (localGridWeight rep u h t) := by
  unfold RationalJet.quotientJet
  change RingCode.readPolynomial id (RationalJet.ops.mul _ _)=_
  rw [ssc_d1_rational_arithmetic.1.2.2.2,input,ssc_d1_rational_arithmetic.2.2.1,ssc_d1_rational_weight]

end RationalRecoveryProof

theorem solution {a : ℕ} (u M p : ℕ) (rep : Ssc.D1.Grid a → ℤ)
    (data : ∀ t : Ssc.D1.Grid a, ℕ → ZMod (2^Ssc.D1.nodePrecision u M p t)) :
    Ssc.D1.RationalJet.recover u M p rep data=Ssc.D1.recoverResidues u M p rep data := by
  unfold Ssc.D1.RationalJet.recover Ssc.D1.recoverResidues Ssc.D1.recoverLocalJets Ssc.D1.combineJets
  apply congrArg (Ssc.D1.rationalResidue p)
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [←RationalRecoveryProof.quotient,ssc_d1_rational_arithmetic.2.2.2]
