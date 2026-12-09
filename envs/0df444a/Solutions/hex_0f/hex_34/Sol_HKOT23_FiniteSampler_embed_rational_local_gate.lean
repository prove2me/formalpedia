-- Prove2me | solution 1 for HKOT23.FiniteSampler.embed_rational_local_gate
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:56:47.852569+00:00
-- url     : https://prove2.me/submissions/ac82b590-cc55-4972-a64a-879812e0ad31

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge

set_option autoImplicit false
set_option linter.all false

open QAlgorithms Matrix

theorem solution {q b : ℕ} (e : Fin q ↪ Fin b)
    (U : Matrix (Qubits q) (Qubits q) ℂ)
    (A : Section5IntegerMatrix (2^q)) (hA : A.Bounded 5)
    (hU : Matrix.reindex (bitsEquivFin q) (bitsEquivFin q) U =
      (5:ℂ)⁻¹ • A.toRational.toComplex) :
    ∃ B : Section5IntegerMatrix (2^b), B.Bounded 5 ∧
      Matrix.reindex (bitsEquivFin b) (bitsEquivFin b) (embedOp U e) =
        (5:ℂ)⁻¹ • B.toRational.toComplex := by
  classical
  let f := (bitsEquivFin b).symm
  let g (i : Fin (2^b)) := bitsEquivFin q (f i ∘ e)
  let c (i j : Fin (2^b)) : Prop := ∀ w : Fin b, w ∉ Set.range e → f i w=f j w
  let B : Section5IntegerMatrix (2^b) :=
    ⟨Matrix.of (fun i j => if c i j then A.re (g i) (g j) else 0),
      Matrix.of (fun i j => if c i j then A.im (g i) (g j) else 0)⟩
  refine ⟨B,⟨?_,?_⟩,?_⟩
  · intro i j
    by_cases h : c i j
    · simpa only [B,Matrix.of_apply,if_pos h] using hA.1 (g i) (g j)
    · simp [B,h]
  · intro i j
    by_cases h : c i j
    · simpa only [B,Matrix.of_apply,if_pos h] using hA.2 (g i) (g j)
    · simp [B,h]
  · ext i j
    have H := congrArg (fun M => M (g i) (g j)) hU
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,g,Equiv.symm_apply_apply] at H
    change (if c i j then U (f i ∘ e) (f j ∘ e) else 0) = _
    by_cases h : c i j
    · rw [if_pos h,H]
      simp only [B,h,Matrix.smul_apply,Section5IntegerMatrix.toRational,
        Section5RationalMatrix.toComplex,Matrix.of_apply,if_pos,g]
    · simp [h,B,Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex]
