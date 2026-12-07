-- Prove2me | solution 2 for GlobalTheory.T.degree_isometric_embedding_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:43:18.964097+00:00
-- url     : https://prove2.me/submissions/27d8167b-962a-4337-a998-f009043b27ab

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
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (hW : HermFam K (Fin n → K)) (h : HermFam K (Fin m → K)) (α : (Fin n → K) →ₗ[K] (Fin m → K)), Function.Injective α → (∀ σ y z, hW.form σ y z = h.form σ (α y) (α z)) → ∀ E : Submodule (𝓞 K) (Fin n → K), E.FG → deg hW E = deg h (E.map (α.restrictScalars (𝓞 K))) := by
  first | exact @GlobalTheory.deg_map_of_isometry | exact GlobalTheory.deg_map_of_isometry | (intros; apply GlobalTheory.deg_map_of_isometry <;> assumption)
end _root_.GlobalTheory.T
