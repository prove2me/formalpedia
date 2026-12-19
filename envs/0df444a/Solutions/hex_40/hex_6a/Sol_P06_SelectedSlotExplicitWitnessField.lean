-- Prove2me | solution 1 for P06_SelectedSlotExplicitWitnessField
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T17:26:20.825272+00:00
-- url     : https://prove2.me/submissions/b0fa41d5-3fcb-4f1c-800f-ec384ceeee68

import Definitions.hex_4c.hex_54.Def_P06_ExplicitWitnessFieldModel
import Theorems.hex_a2.hex_60.Thm_P06_SelectedSlotF2BaseChangeCounterwitness
import Mathlib.Algebra.MvPolynomial.Eval
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
noncomputable section
open P06ExplicitWitnessField

private theorem extension_size_upper (D : Nat) :
    2 ^ extensionDegree D ≤ 4 * (D + 1) := by
  cases D with
  | zero => simp [extensionDegree]
  | succ d =>
      have hx : 1 < (d + 1) + 1 := by omega
      have hc : 0 < Nat.clog 2 ((d + 1) + 1) := by
        apply (Nat.lt_clog_iff_pow_lt (by decide)).mpr
        simpa using hx
      have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hx
      have he : 2 ^ Nat.clog 2 ((d + 1) + 1) =
          2 ^ ((Nat.clog 2 ((d + 1) + 1)).pred) * 2 := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos hc]
        rw [pow_succ]
      unfold extensionDegree
      rw [pow_succ, he]
      omega

theorem solution {k m : Nat}
    (p : MvPolynomial (Fin k) (MvPolynomial (Fin m) (ZMod 2)))
    (a : Fin k → Bool) (hres : evalBooleanProof a p ≠ 0) :
    let D := (evalBooleanProof a p).totalDegree
    let K := WitnessField D
    let f := algebraMap (ZMod 2) K
    Nat.card K = 2 ^ extensionDegree D ∧ D < Nat.card K ∧
    Nat.card K ≤ 4 * (D + 1) ∧
    ∃ u : Fin m → K,
      MvPolynomial.eval u
        (evalBooleanProof a (MvPolynomial.map (MvPolynomial.map f) p)) ≠ 0 ∧
      ¬ ∃ repair : MvPolynomial (Fin k)
          (MvPolynomial (Fin k) (MvPolynomial (Fin m) K)),
          MvPolynomial.eval (fun _ => (0 :
            MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair = 0 ∧
          MvPolynomial.eval (fun i =>
            (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
              MvPolynomial (Fin k) (MvPolynomial (Fin m) K))) repair =
                MvPolynomial.map (MvPolynomial.map f) p := by
  let D := (evalBooleanProof a p).totalDegree
  let K := WitnessField D
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Nat.card K = 2 ^ extensionDegree D := by
    exact GaloisField.card 2 (extensionDegree D) (by simp [extensionDegree])
  have hsize : D < Nat.card K := by
    rw [hcard]
    have hbase : D + 1 ≤ 2 ^ Nat.clog 2 (D + 1) :=
      (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
    unfold extensionDegree
    rw [pow_succ]
    omega
  have hdeg : ∀ j : Fin m, (evalBooleanProof a p).degreeOf j < Fintype.card K := by
    intro j
    rw [← Nat.card_eq_fintype_card]
    exact (MvPolynomial.degreeOf_le_totalDegree _ j).trans_lt hsize
  have hcounter := P06_SelectedSlotF2BaseChangeCounterwitness
    (algebraMap (ZMod 2) K) (RingHom.injective _) p a hres hdeg
  exact ⟨hcard, hsize, hcard ▸ extension_size_upper D, hcounter⟩

#print axioms solution
