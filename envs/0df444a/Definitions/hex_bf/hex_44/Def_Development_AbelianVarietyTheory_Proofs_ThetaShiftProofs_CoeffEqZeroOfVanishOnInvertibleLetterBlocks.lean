-- Prove2me | Definitions.hex_bf.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoeffEqZeroOfVanishOnInvertibleLetterBlocks
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoeffEqZeroOfVanishOnInvertibleLetterBlocks
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:54:32.614656+00:00
-- url     : https://prove2.me/theorems/bf447df9-7052-55e2-9b7e-0f63b99b9b6a
-- title:
--   Coeff Eq Zero Of Vanish On Invertible Letter Blocks
-- statement:
--   Definitions and structural lemmas for Coeff Eq Zero Of Vanish On Invertible Letter Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CoeffEqZeroOfVanishOnInvertibleLetterBlocks.lean

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.ArcCM
namespace GlobalTheory.ArcDense
noncomputable def coefPoly {σ K : Type} [Field K] (ι : K →+* ℂ) (j : ℤ) (Q : MvPolynomial σ (LaurentSeries K)) :
    MvPolynomial σ ℂ :=
  ∑ μ ∈ Q.support, MvPolynomial.monomial μ (ι ((Q.coeff μ).coeff j))
end GlobalTheory.ArcDense


