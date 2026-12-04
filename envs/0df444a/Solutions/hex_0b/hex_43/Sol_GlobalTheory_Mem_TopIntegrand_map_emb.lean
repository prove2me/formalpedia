-- Prove2me | solution 1 for GlobalTheory.Mem.TopIntegrand.map_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:45:08.241361+00:00
-- url     : https://prove2.me/submissions/a0306d8a-c4c3-4fb2-8c78-27b0fe8c10c3

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_e7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumNormEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TopIntegrand
namespace GlobalTheory.Mem.TopIntegrand
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m n : ℕ} (M : Matrix (Fin m) (Fin n) R)
    (P : Matrix (Fin n) (Fin m) R) (x : Matrix (Fin n) (Fin n) R) :
    (extId M P x).map f = extId (M.map f) (P.map f) (x.map f) := by
  rw [extId, extId, Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul, Matrix.map_sub _ (map_sub f),
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_one _ (map_zero f) (map_one f)]
end GlobalTheory.Mem.TopIntegrand
