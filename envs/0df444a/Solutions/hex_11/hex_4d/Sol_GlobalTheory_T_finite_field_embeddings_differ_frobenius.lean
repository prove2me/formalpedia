-- Prove2me | solution 1 for GlobalTheory.T.finite_field_embeddings_differ_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:33:26.107212+00:00
-- url     : https://prove2.me/submissions/d4d8688a-99d3-4ee8-90b2-5f5ae2b5ef15

import Mathlib
import Definitions.hex_31.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFieldEmbeddingsDifferFrobenius
import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
import Definitions.hex_46.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEmbeddingRangeEqField
import Definitions.hex_c8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformizerGaloisAction
import Definitions.hex_92.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSubLeOfNear
import Definitions.hex_3e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFieldEmbeddingsDifferFrobeniusStatement
import Theorems.hex_ed.hex_ca.Thm_GlobalTheory_CompanionTheory_LTPer_Tilt_exists_frobenius_pow_of_ringHoms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory.CompanionTheory.LTPer.Tilt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {k D : Type} [Field k] [Finite k] [CommRing D] [IsDomain D] [CharP D l]
    (α β : k →+* D), ∃ i : ℕ, ∀ x, β x = α x ^ l ^ i := by
  first | exact @GlobalTheory.CompanionTheory.LTPer.Tilt.exists_frobenius_pow_of_ringHoms | exact GlobalTheory.CompanionTheory.LTPer.Tilt.exists_frobenius_pow_of_ringHoms | (intros; apply GlobalTheory.CompanionTheory.LTPer.Tilt.exists_frobenius_pow_of_ringHoms <;> assumption)
end _root_.GlobalTheory.T
