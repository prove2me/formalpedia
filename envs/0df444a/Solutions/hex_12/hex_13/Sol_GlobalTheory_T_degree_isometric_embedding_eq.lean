-- Prove2me | solution 1 for GlobalTheory.T.degree_isometric_embedding_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:08:47.96483+00:00
-- url     : https://prove2.me/submissions/f0c83c4a-8e41-426f-ada7-774d72533288

import Mathlib
import Definitions.hex_06.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeIsometricEmbeddingEq
import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_d0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeIsometricEmbeddingEqStatement
import Theorems.hex_b3.hex_52.Thm_GlobalTheory_deg_map_of_isometry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
set_option maxHeartbeats 1000000
theorem solution : ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (hW : HermFam K (Fin n → K)) (h : HermFam K (Fin m → K)) (α : (Fin n → K) →ₗ[K] (Fin m → K)), Function.Injective α → (∀ σ y z, hW.form σ y z = h.form σ (α y) (α z)) → ∀ E : Submodule (𝓞 K) (Fin n → K), E.FG → deg hW E = deg h (E.map (α.restrictScalars (𝓞 K))) := by
  first | exact @GlobalTheory.deg_map_of_isometry | exact GlobalTheory.deg_map_of_isometry | (intros; apply GlobalTheory.deg_map_of_isometry <;> assumption)
