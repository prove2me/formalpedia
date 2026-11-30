-- Prove2me | Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:48:04.017256+00:00
-- url     : https://prove2.me/theorems/968e260c-2567-5aed-844f-3eb1ee4d6707
-- title:
--   Place Perm Operator Commutant Span
-- statement:
--   Definitions and structural lemmas for Place Perm Operator Commutant Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PositivityTheory.KB.BlockInvariants
namespace WeightTwoPolynomials
section Poly
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}
def mt (x : Fin q → Matrix ι ι ℂ) : Matrix (Fin q → ι) (Fin q → ι) ℂ :=
  Matrix.of fun I J => ∏ i, x i (I i) (J i)
open MvPolynomial in

def polyOf {K : Type} [Fintype K] (φ : Matrix (Fin q → ι) (Fin q → ι) ℂ →ₗ[ℂ] ℂ)
    (M : K → Matrix ι ι ℂ) : MvPolynomial K ℂ :=
  ∑ f : Fin q → K, C (φ (mt fun j => M (f j))) * ∏ j, X (f j)
end Poly
section GlobalTheory
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
end GlobalTheory
section Comm
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
end Comm
section Sym
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}
def symU (I J : Fin q → ι) : Matrix (Fin q → ι) (Fin q → ι) ℂ :=
  ∑ σ : Equiv.Perm (Fin q), Matrix.single (I ∘ σ) (J ∘ σ) 1
end Sym
end WeightTwoPolynomials
end PositivityTheory.KB.BlockInvariants
end


