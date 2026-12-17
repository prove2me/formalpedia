-- Prove2me | Definitions.hex_be.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeLatticeSymplecticBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:34:23.936074+00:00
-- url     : https://prove2.me/theorems/be251d39-728e-5c84-b01d-f246131fd646
-- title:
--   Cm Type Lattice Symplectic Basis
-- statement:
--   Definitions and structural lemmas for Cm Type Lattice Symplectic Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeLatticeSymplecticBasis.lean

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTraceSeparatingElement
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalizationAwayFromPrimeStatement
import Definitions.hex_d1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecompositionStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorIntegralCompletionStatement
import Definitions.hex_0e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentValuationBoundStatement
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EigArith
open Matrix
section Proj
variable {E : Type} [Field E] [NumberField E] {F : Type} [Field F] [CharZero F] {N : ℕ}
  (A : 𝓞 E →+* Matrix (Fin N) (Fin N) F)
def prj (τ : E →+* F) : Matrix (Fin N) (Fin N) F :=
  ∑ k, τ ((integralBasis E).traceDual k) • A (RingOfIntegers.basis E k)
variable [IsGalois ℚ E]
end Proj
section Den
variable {F : Type} [Field F]
end Den
section Pair
variable {F : Type} [Field F] (R : Subring F) {N : ℕ}
end Pair
section Norm
variable {K : Type} [Field K] {w : AbsoluteValue K ℝ}
end Norm
section Place
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (e : Ext v)
end Place
section Main
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {F : Type} [Field F] [CharZero F] {N : ℕ}
end Main
end GlobalTheory.EigArith


