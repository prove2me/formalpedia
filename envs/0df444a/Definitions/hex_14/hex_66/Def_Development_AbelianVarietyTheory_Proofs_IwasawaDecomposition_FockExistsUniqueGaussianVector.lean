-- Prove2me | Definitions.hex_14.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVector
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockExistsUniqueGaussianVector
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:31:33.284657+00:00
-- url     : https://prove2.me/theorems/14663461-bce7-5c89-be7e-4b8bdfd9a10f
-- title:
--   Fock Exists Unique Gaussian Vector
-- statement:
--   Definitions and structural lemmas for Fock Exists Unique Gaussian Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockExistsUniqueGaussianVector.lean

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc Matrix MvPolynomial Filter Topology
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.FockGauss
section Mat
end Mat
section General
variable {σ : Type} [DecidableEq σ] (F : Fock σ)
def DegLt (k : ℕ) (f : MvPolynomial σ ℂ) : Prop := ∀ α : σ →₀ ℕ, k ≤ α.degree → coeff α f = 0
omit [DecidableEq σ] in
theorem DegLt.pderiv {k : ℕ} {f : MvPolynomial σ ℂ} (h : DegLt (k + 1) f) (l : σ) : DegLt k (pderiv l f) :=
  fun α hα => by rw [coeff_pderiv, h _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]
end General
section Quad
variable {P Q : ℕ} (F : Fock (Ix P Q)) (A : Matrix (Fin P) (Fin Q) ℂ)
def quadMul (f : MvPolynomial (Ix P Q) ℂ) : MvPolynomial (Ix P Q) ℂ :=
  ∑ i, ∑ j, A i j • (X (Sum.inl i) * (X (Sum.inr j) * f))
def quadDer (f : MvPolynomial (Ix P Q) ℂ) : MvPolynomial (Ix P Q) ℂ :=
  ∑ i, ∑ j, (starRingEnd ℂ) (A i j) • pderiv (Sum.inr j) (pderiv (Sum.inl i) f)
variable (x : Ix P Q → ℂ)
end Quad
end GlobalTheory.FockGauss
end


