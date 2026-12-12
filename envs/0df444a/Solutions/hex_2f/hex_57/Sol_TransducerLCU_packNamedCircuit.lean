-- Prove2me | solution 1 for TransducerLCU.packNamedCircuit
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T19:03:01.727375+00:00
-- url     : https://prove2.me/submissions/f8134029-225b-40f4-929a-58721ad567f7

import Mathlib
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit

open Matrix TransducerLCU

open Matrix TransducerLCU

private theorem unitary_submatrix_iff
    {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (e : S ≃ R) (U : Matrix R R ℂ) :
    U.submatrix e e ∈ Matrix.unitaryGroup S ℂ ↔ U ∈ Matrix.unitaryGroup R ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  change U.submatrix e e * (U.submatrix e e)ᴴ = 1 ↔ U * Uᴴ = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.submatrix_one_equiv e]
  constructor
  · intro h
    have hh := congrArg (fun A : Matrix S S ℂ => A.submatrix e.symm e.symm) h
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using hh
  · exact fun h => congrArg (fun M : Matrix R R ℂ => M.submatrix e e) h

private def placeStep
    {ι R S : Type} {X : ι → Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (e : S ≃ R) : Step ι X R → Step ι X S
  | .gate U hU => .gate (U.submatrix e e) ((unitary_submatrix_iff e U).mpr hU)
  | .call i adj n loc ctrl => .call i adj n (e.trans loc) ctrl

private theorem placeStep_isCall
    {ι R S : Type} {X : ι → Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (e : S ≃ R) (s : Step ι X R) :
    OracleCircuit.Step.isCall (placeStep e s) = OracleCircuit.Step.isCall s := by
  cases s <;> rfl

private theorem placeStep_matrix
    {ι R S : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (e : S ≃ R) (O : ∀ i, Matrix (X i) (X i) ℂ) (s : Step ι X R) :
    OracleCircuit.stepMatrix O (placeStep e s) = (OracleCircuit.stepMatrix O s).submatrix e e := by
  cases s <;> rfl

private theorem eval_placedSteps
    {ι R S : Type} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (e : S ≃ R) (O : ∀ i, Matrix (X i) (X i) ℂ) (steps : List (Step ι X R))
    (start : Matrix R R ℂ) :
    (steps.map (placeStep e)).foldl (fun acc s => OracleCircuit.stepMatrix O s * acc)
        (start.submatrix e e) =
      (steps.foldl (fun acc s => OracleCircuit.stepMatrix O s * acc) start).submatrix e e := by
  induction steps generalizing start with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.foldl_cons, placeStep_matrix, Matrix.submatrix_mul_equiv, ih]

theorem solution
    (ι A Sys R : Type) (X : ι → Type)
    [Fintype A] [DecidableEq A] [Fintype Sys] [DecidableEq Sys] [Fintype R] [DecidableEq R]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (a0 : A) (layout : A × Sys ≃ R) (steps : List (Step ι X R)) :
    ∃ C : OracleCircuit ι X Sys,
      C.queryCount = steps.countP OracleCircuit.Step.isCall ∧
      ∀ O : ∀ i, Matrix (X i) (X i) ℂ,
        let U := steps.foldl (fun acc step => OracleCircuit.stepMatrix O step * acc) 1
        (C.eval O ∈ Matrix.unitaryGroup _ ℂ ↔ U ∈ Matrix.unitaryGroup _ ℂ) ∧
        blockOf (C.eval O) 0 = U.submatrix (fun i => layout (a0, i))
          (fun i => layout (a0, i)) := by
  classical
  let n := Fintype.card A - 1
  have : Nonempty A := ⟨a0⟩
  have hn : n + 1 = Fintype.card A := Nat.sub_add_cancel Fintype.card_pos
  let canon : Fin (n + 1) ≃ A := (Equiv.cast (congrArg Fin hn)).trans (Fintype.equivFin A).symm
  let anc : Fin (n + 1) ≃ A := (Equiv.swap 0 (canon.symm a0)).trans canon
  have ha0 : anc 0 = a0 := by
    change canon (Equiv.swap 0 (canon.symm a0) 0) = a0
    rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  let e : (Fin (n + 1) × Sys) ≃ R := (Equiv.prodCongr anc (Equiv.refl Sys)).trans layout
  let C : OracleCircuit ι X Sys := ⟨n, steps.map (placeStep e)⟩
  refine ⟨C, ?_, ?_⟩
  · change (steps.map (placeStep e)).countP OracleCircuit.Step.isCall = _
    rw [List.countP_map]
    congr 1
    funext s
    exact placeStep_isCall e s
  · intro O
    dsimp only
    have hev : C.eval O =
        (steps.foldl (fun acc step => OracleCircuit.stepMatrix O step * acc) 1).submatrix e e := by
      change (steps.map (placeStep e)).foldl
        (fun acc s => OracleCircuit.stepMatrix O s * acc) 1 = _
      rw [← Matrix.submatrix_one_equiv e]
      exact eval_placedSteps e O steps 1
    rw [hev]
    refine ⟨unitary_submatrix_iff _ _, ?_⟩
    ext i j
    simp [blockOf, Matrix.submatrix_apply, e, ha0]
