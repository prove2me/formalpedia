-- Prove2me | solution 1 for CoupledLayerCodes.eq_B1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:36:13.854349+00:00
-- url     : https://prove2.me/submissions/ad82d496-110e-4b68-9b4a-d514201caae9

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

open CoupledLayerCodes

namespace P2M_33300c6f

lemma zmod2_cases (k : ZMod 2) : k = 0 ∨ k = 1 := by
  revert k; decide

lemma gpar_mul {G : Type*} [Group G] (γ : G →* Multiplicative (ZMod 2)) (g h : G) :
    gpar γ (g * h) = gpar γ g + gpar γ h := by
  simp [gpar]

lemma free_right_cancel {G X : Type*} [Group G] (act : X → G → X) (hact : IsRightAction act)
    (hfree : IsFreeRight act) (x : X) (g h : G) (e : act x g = act x h) : g = h := by
  have h1 : act (act x g) h⁻¹ = act (act x h) h⁻¹ := by rw [e]
  rw [hact.2, hact.2, mul_inv_cancel, hact.1] at h1
  have := hfree x _ h1
  exact mul_inv_eq_one.mp this

lemma quotOp_eq_sum {G Q : Type*} [Group G] (c : G → Cliff1) (rep : Q → Q) (elt : Q → G)
    (P : Pauli Q) :
    quotOp c rep elt P = P.sum (fun q a => Finsupp.single (rep q) ((c (elt q)).symm a)) := rfl

lemma quotOp_zero {G Q : Type*} [Group G] (c : G → Cliff1) (rep : Q → Q) (elt : Q → G) :
    quotOp c rep elt 0 = 0 := by
  simp [quotOp]

lemma quotOp_add {G Q : Type*} [Group G] (c : G → Cliff1) (rep : Q → Q) (elt : Q → G)
    (P P' : Pauli Q) :
    quotOp c rep elt (P + P') = quotOp c rep elt P + quotOp c rep elt P' := by
  rw [quotOp_eq_sum, quotOp_eq_sum, quotOp_eq_sum, Finsupp.sum_add_index']
  · intro q; simp
  · intro q a b; rw [map_add, Finsupp.single_add]

lemma quotOp_single {G Q : Type*} [Group G] (c : G → Cliff1) (rep : Q → Q) (elt : Q → G)
    (q : Q) (a : Pauli1) :
    quotOp c rep elt (Finsupp.single q a) = Finsupp.single (rep q) ((c (elt q)).symm a) := by
  rw [quotOp_eq_sum, Finsupp.sum_single_index]
  simp

lemma omegaX_eq_sum {Q : Type*} (P : Pauli Q) :
    omegaX P = P.sum (fun q a => a.1 • pauliAt PauliType.X (q, (0 : ZMod 2)) +
      a.2 • pauliAt PauliType.X (q, (1 : ZMod 2))) := rfl

lemma omegaZ_eq_sum {Q : Type*} (P : Pauli Q) :
    omegaZ P = P.sum (fun q a => a.1 • pauliAt PauliType.Z (q, (1 : ZMod 2)) +
      a.2 • pauliAt PauliType.Z (q, (0 : ZMod 2))) := rfl

lemma omegaX_zero {Q : Type*} : omegaX (0 : Pauli Q) = 0 := by
  simp [omegaX]

lemma omegaZ_zero {Q : Type*} : omegaZ (0 : Pauli Q) = 0 := by
  simp [omegaZ]

lemma omegaX_add {Q : Type*} (P P' : Pauli Q) : omegaX (P + P') = omegaX P + omegaX P' := by
  rw [omegaX_eq_sum, omegaX_eq_sum, omegaX_eq_sum, Finsupp.sum_add_index']
  · intro q; simp
  · intro q a b
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel

lemma omegaZ_add {Q : Type*} (P P' : Pauli Q) : omegaZ (P + P') = omegaZ P + omegaZ P' := by
  rw [omegaZ_eq_sum, omegaZ_eq_sum, omegaZ_eq_sum, Finsupp.sum_add_index']
  · intro q; simp
  · intro q a b
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel

lemma omegaX_single {Q : Type*} (q : Q) (a : Pauli1) :
    omegaX (Finsupp.single q a) = a.1 • pauliAt PauliType.X (q, (0 : ZMod 2)) +
      a.2 • pauliAt PauliType.X (q, (1 : ZMod 2)) := by
  rw [omegaX_eq_sum, Finsupp.sum_single_index]
  simp

lemma omegaZ_single {Q : Type*} (q : Q) (a : Pauli1) :
    omegaZ (Finsupp.single q a) = a.1 • pauliAt PauliType.Z (q, (1 : ZMod 2)) +
      a.2 • pauliAt PauliType.Z (q, (0 : ZMod 2)) := by
  rw [omegaZ_eq_sum, Finsupp.sum_single_index]
  simp

lemma quotOp_smul_pauliAt {G Q : Type*} [Group G] (c : G → Cliff1) (rep : Q → Q) (elt : Q → G)
    (k : ZMod 2) (τ : PauliType) (q : Q) :
    quotOp c rep elt (k • pauliAt τ q) = Finsupp.single (rep q) ((c (elt q)).symm (k • τ.vec)) := by
  unfold pauliAt single
  rw [Finsupp.smul_single, quotOp_single]

end P2M_33300c6f

open P2M_33300c6f

theorem solution {G Q : Type*} [Group G] (act : Q → G → Q) (γ : G →* Multiplicative (ZMod 2))
    (rep : Q → Q) (elt : Q → G) (hact : IsRightAction act) (hfree : IsFreeRight act)
    (hsec : IsRightSection act rep elt) :
    IsRightSection (dblAct act γ) (dblRep rep elt γ) (fun p => elt p.1) ∧
    ∀ P : Pauli Q,
      omegaX (quotOp (emCliff γ) rep elt P) =
        quotOp (idCliff (G := G)) (dblRep rep elt γ) (fun p => elt p.1) (omegaX P) ∧
      omegaZ (quotOp (emCliff γ) rep elt P) =
        quotOp (idCliff (G := G)) (dblRep rep elt γ) (fun p => elt p.1) (omegaZ P) := by
  constructor
  · constructor
    · intro x
      have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
      simp only [dblAct, dblRep, hsec.1 x.1, h2]
    · intro x g
      have helt : elt (act x.1 g) = elt x.1 * g := by
        apply free_right_cancel act hact hfree (rep x.1)
        have h1 := hsec.1 (act x.1 g)
        rw [hsec.2 x.1 g] at h1
        rw [h1, ← hact.2, hsec.1 x.1]
      have h3 : ∀ a b c : ZMod 2, a + b + (c + b) = a + c := by decide
      simp only [dblAct, dblRep, hsec.2 x.1 g, helt, gpar_mul, h3]
  · intro P
    induction P using Finsupp.induction_linear with
    | zero =>
      simp only [quotOp_zero, omegaX_zero, omegaZ_zero, and_self]
    | add f g hf hg =>
      rw [quotOp_add, omegaX_add, omegaX_add, quotOp_add, hf.1, hg.1, omegaZ_add, omegaZ_add,
        quotOp_add, hf.2, hg.2]
      exact ⟨rfl, rfl⟩
    | single q a =>
      rw [quotOp_single, omegaX_single, omegaZ_single, omegaX_single, omegaZ_single,
        quotOp_add, quotOp_add, quotOp_smul_pauliAt, quotOp_smul_pauliAt, quotOp_smul_pauliAt,
        quotOp_smul_pauliAt]
      have hk : emCliff γ (elt q) = hadPow (gpar γ (elt q)) := rfl
      rw [hk]
      simp only [dblRep, idCliff, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
      unfold pauliAt single
      rw [Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single]
      rcases zmod2_cases (gpar γ (elt q)) with h0 | h1
      · rw [h0]
        simp [hadPow]
      · rw [h1]
        have hh : hadPow 1 = hadamard := by simp [hadPow]
        rw [hh]
        have e1 : (0 : ZMod 2) + 1 = 1 := by decide
        have e2 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [e1, e2]
        constructor
        · simp [hadamard]
          rw [add_comm]
        · simp [hadamard]
          rw [add_comm]
