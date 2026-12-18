-- Prove2me | solution 1 for GlobalTheory.MixWSiegel.haar_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T22:34:49.773882+00:00
-- url     : https://prove2.me/submissions/51c15993-2b38-49d1-aeb0-f1ab5f675343

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantFormStatement
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsAdaptedPlaneStatement
import Definitions.hex_a6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneInductionStatement
import Definitions.hex_cb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedRestrictionCompatStatement
import Definitions.hex_48.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedRestrictionCompatAltBis
import Definitions.hex_9a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompGlInvHaarStatement
import Definitions.hex_6f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionArchimedean
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_7c.hex_39.Thm_GlobalTheory_AdelicUnitaryTop_nonempty_homeomorph
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixWSiegel
namespace GlobalTheory.MixWSiegel
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) :
    ∃ μ : @Measure (Fin n → AE F E) (borel _), GlobalTheory.SiegelAvg.IsHaarB μ := by
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsModuleTopology (AF F) (AE F E) := ⟨rfl⟩
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  haveI := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele F
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  obtain ⟨e⟩ := GlobalTheory.AdelicUnitaryTop.nonempty_homeomorph (F := F) (E := E) (AF F)
  haveI : LocallyCompactSpace (AE F E) := e.isClosedEmbedding.locallyCompactSpace
  letI : MeasurableSpace (Fin n → AE F E) := borel _
  haveI : BorelSpace (Fin n → AE F E) := ⟨rfl⟩
  exact ⟨Measure.addHaar, by unfold GlobalTheory.SiegelAvg.IsHaarB; infer_instance⟩
end GlobalTheory.MixWSiegel
