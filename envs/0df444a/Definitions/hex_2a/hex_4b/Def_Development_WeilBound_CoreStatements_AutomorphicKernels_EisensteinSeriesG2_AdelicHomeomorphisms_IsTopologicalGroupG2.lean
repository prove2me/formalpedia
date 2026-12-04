-- Prove2me | Definitions.hex_2a.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_AdelicHomeomorphisms_IsTopologicalGroupG2
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_AdelicHomeomorphisms_IsTopologicalGroupG2
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:16:01.021548+00:00
-- url     : https://prove2.me/theorems/2a4b50b9-7c6c-5aa8-bcd2-06979dee8b86
-- title:
--   Is Topological Group G2
-- statement:
--   Definitions and structural lemmas for Is Topological Group G2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/EisensteinSeriesG2/AdelicHomeomorphisms/IsTopologicalGroupG2.lean

import Definitions.hex_01.hex_4d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_EisensteinGrowthForms_GrowForms
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_7c.hex_39.Thm_GlobalTheory_AdelicUnitaryTop_nonempty_homeomorph
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EisBL.AETop
open NumberField IsDedekindDomain Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
instance fdAE : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
instance modTopAE : IsModuleTopology (AF F) (AE F E) := ⟨rfl⟩
instance ringAE : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
theorem nonempty_homeomorphAE : Nonempty (AE F E ≃ₜ (Fin (Module.finrank F E) → AF F)) :=
  GlobalTheory.AdelicUnitaryTop.nonempty_homeomorph (F := F) (E := E) (AF F)
instance t2AE : T2Space (AE F E) := by
  have := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField F
  obtain ⟨e⟩ := nonempty_homeomorphAE (F := F) (E := E)
  exact e.isEmbedding.t2Space
instance locCompactAE : LocallyCompactSpace (AE F E) := by
  have := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele F
  obtain ⟨e⟩ := nonempty_homeomorphAE (F := F) (E := E)
  exact e.isClosedEmbedding.locallyCompactSpace
instance secondCountableAE : SecondCountableTopology (AE F E) := by
  have := GlobalTheory.AdelicUnitaryTop.secondCountable_adele F
  obtain ⟨e⟩ := nonempty_homeomorphAE (F := F) (E := E)
  exact e.secondCountableTopology
instance topGrpGL {ι : Type} [Fintype ι] [DecidableEq ι] : IsTopologicalGroup (GL ι (AE F E)) := inferInstance
instance isTopologicalGroup_G2 {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n} : IsTopologicalGroup (G2 σ Y) := inferInstance
end GlobalTheory.EisBL.AETop


