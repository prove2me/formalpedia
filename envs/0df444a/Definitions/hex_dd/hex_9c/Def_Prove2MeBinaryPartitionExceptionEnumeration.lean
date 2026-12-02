-- Prove2me | Definitions.hex_dd.hex_9c.Def_Prove2MeBinaryPartitionExceptionEnumeration
-- name    : Prove2MeBinaryPartitionExceptionEnumeration
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-02T05:06:58.798832+00:00
-- url     : https://prove2.me/theorems/dd9cb03a-9088-53fd-a4ed-f6ec2b99e28a
-- title:
--   Sobolewski–Ulas binary-partition exception enumeration is nonregular in every base — definitions
-- statement:
--   Each partition is determined by its multiplicities of powers of two. Integer squares can be represented by nonnegative roots. The base-m kernel consists of all m-power subsequences at every residue, and regularity means its integer span is finitely generated.
-- source:
--   Sobolewski and Ulas, Conjecture 7.1 on regularity of the three-square exception sequence, https://doi.org/10.1007/s00025-023-01966-8

import Mathlib

namespace Prove2MeBinaryPartitionExceptionEnumeration

noncomputable def binaryPartitions (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun counts : Fin (n+1) → Fin (n+1) =>
    (∑ i : Fin (n+1), (counts i).val*2^i.val)=n)).card

def exceptionIndices : Set ℕ :=
  {n | ¬ ∃ x y z : ℕ, binaryPartitions (2*n)=x^2+y^2+z^2}

def subsequences (m : ℕ) (f : ℕ → ℤ) : Set (ℕ → ℤ) :=
  {g | ∃ e r : ℕ, r < m ^ e ∧ g = (fun n => f (m ^ e * n + r))}

def Regular (m : ℕ) (f : ℕ → ℤ) : Prop :=
  (Submodule.span ℤ (subsequences m f)).FG

end Prove2MeBinaryPartitionExceptionEnumeration


