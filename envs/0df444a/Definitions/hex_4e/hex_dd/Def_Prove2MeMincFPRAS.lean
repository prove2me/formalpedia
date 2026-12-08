-- Prove2me | Definitions.hex_4e.hex_dd.Def_Prove2MeMincFPRAS
-- name    : Prove2MeMincFPRAS
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:08.566101+00:00
-- url     : https://prove2.me/theorems/4eddd6d7-aec0-500c-8145-822362b4e523
-- title:
--   A full-domain FPRAS for the Perron root of permanental compounds — definitions
-- statement:
--   Compound rows and columns are k-element subsets. An entry is the permanent of the corresponding submatrix, and the radius is the largest modulus in the spectrum after complexification. Inputs are self-delimiting binary encodings of the dimensions, rational matrix entries, and rational accuracy and failure parameters. The tolerance contributes padding linear in its reciprocal. The seed consists of polynomially many fair bits, and accuracy is counted over all seeds.
-- source:
--   Henryk Minc, Permanental compounds and permanents of (0,1)-circulants (1987), Problem 18; Solved Conjectures approximation theorem, https://yair-lavi.com/mincs-list/problem-18/index.html

import Mathlib

namespace Prove2MeMincFPRAS

structure CompoundInput where
  order : ℕ
  degree : Fin (order + 1)
  matrix : Matrix (Fin order) (Fin order) ℚ

structure SamplingInput where
  compound : CompoundInput
  tolerance : { q : ℚ // 0 < q ∧ q < 1 }
  failure : { q : ℚ // 0 < q ∧ q < 1 }

/-- A self-delimiting encoding of a bit field. -/
def frame (bits : List Bool) : List Bool :=
  List.replicate bits.length true ++ [false] ++ bits

def encodeNat (n : ℕ) : List Bool :=
  frame n.bits

def encodeRat (q : ℚ) : List Bool :=
  (decide (q.num < 0)) :: (encodeNat q.num.natAbs ++ encodeNat q.den)

def encodeCompound (input : CompoundInput) : List Bool :=
  encodeNat input.order ++ encodeNat input.degree.val ++
    (List.finRange input.order).flatMap fun i =>
      (List.finRange input.order).flatMap fun j => encodeRat (input.matrix i j)

def encodeSampling (input : SamplingInput) : List Bool :=
  encodeCompound input.compound ++ encodeRat input.tolerance.val ++ encodeRat input.failure.val ++
    frame (List.replicate ⌈input.tolerance.val⁻¹⌉₊ true)

def encodeSeeded (seeded : SamplingInput × List Bool) : List Bool :=
  encodeSampling seeded.1 ++ seeded.2

def Nonnegative (input : CompoundInput) : Prop :=
  ∀ i j, 0 ≤ input.matrix i j

abbrev CompoundIndex (input : CompoundInput) :=
  { s : Finset (Fin input.order) // s.card = input.degree.val }

noncomputable def compoundMatrix (input : CompoundInput) :
    Matrix (CompoundIndex input) (CompoundIndex input) ℝ :=
  fun s t => Matrix.permanent fun (i j : Fin input.degree.val) =>
    (input.matrix (s.val.orderIsoOfFin s.property i) (t.val.orderIsoOfFin t.property j) : ℝ)

noncomputable def radius (input : CompoundInput) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖) '' spectrum ℂ ((compoundMatrix input).map (algebraMap ℝ ℂ)))

def seedSize (budget : Polynomial ℕ) (input : SamplingInput) : ℕ :=
  budget.eval (encodeSampling input).length

def estimate (algorithm : (SamplingInput × List Bool) → ℚ) (budget : Polynomial ℕ)
    (input : SamplingInput) (seed : Fin (seedSize budget input) → Bool) : ℚ :=
  algorithm (input, List.ofFn seed)

noncomputable def goodSeeds (algorithm : (SamplingInput × List Bool) → ℚ)
    (budget : Polynomial ℕ) (input : SamplingInput) : ℕ := by
  classical
  let r := radius input.compound
  let ε : ℝ := input.tolerance.val
  exact (Finset.univ.filter fun seed =>
    (1 - ε) * r ≤ (estimate algorithm budget input seed : ℝ) ∧
      (estimate algorithm budget input seed : ℝ) ≤ (1 + ε) * r).card

end Prove2MeMincFPRAS


