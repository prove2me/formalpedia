-- Prove2me | Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZariskiDenseRationalPointsDefiniteUnitaryCharZer
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ZariskiDenseRationalPointsDefiniteUnitaryCharZer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:18.265741+00:00
-- url     : https://prove2.me/theorems/f50505b2-94ce-5375-883a-5c050679df8f
-- title:
--   Zariski Dense Rational Points Definite Unitary Char Zer
-- statement:
--   Definitions and structural lemmas for Zariski Dense Rational Points Definite Unitary Char Zer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ZariskiDenseRationalPointsDefiniteUnitaryCharZer.lean

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CayleyTransformMemRationalUnitaryGroup
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinBasisCoeffsEmbeddingsEvalStatement
import Definitions.hex_aa.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormOneCmFieldDetOneAddNeZeroCharZeroStatement
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
namespace GlobalTheory.UnitaryDense
open Matrix
noncomputable def cayMat {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  (1 - M) * (1 + M)⁻¹
section
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (K : Type) [Field K] [CharZero K] (n : ℕ)
noncomputable def linPoly (σ : L →+* K) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (Module.finrank ℚ L) × Fin n × Fin n) K) :=
  Matrix.of fun a b => ∑ i, MvPolynomial.C (σ (Module.finBasis ℚ L i)) * MvPolynomial.X (i, a, b)
noncomputable def skewPoly (σ : L →+* K) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (Module.finrank ℚ L) × Fin n × Fin n) K) :=
  linPoly L K n σ - (linPoly L K n (σ.comp (IsCMField.complexConj L : L →+* L)))ᵀ
noncomputable def skewRat (x : Fin (Module.finrank ℚ L) × Fin n × Fin n → ℚ) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun a b => (∑ i, (x (i, a, b) : L) * Module.finBasis ℚ L i) -
    (IsCMField.complexConj L : L →+* L) (∑ i, (x (i, b, a) : L) * Module.finBasis ℚ L i)
end
end GlobalTheory.UnitaryDense
namespace GlobalTheory.UnitaryDense
end GlobalTheory.UnitaryDense
namespace GlobalTheory.UnitaryDense
open Matrix
section
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (K : Type) [Field K] [CharZero K] (n : ℕ)
end
end GlobalTheory.UnitaryDense


