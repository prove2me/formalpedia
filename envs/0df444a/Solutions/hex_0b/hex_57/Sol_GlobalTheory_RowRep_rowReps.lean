-- Prove2me | solution 1 for GlobalTheory.RowRep.rowReps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:58.035645+00:00
-- url     : https://prove2.me/submissions/1e9c10cc-84a4-4349-a5bf-8b9606b6c196

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowRepresentativesUpToFrameAdaptedIsometry
import Theorems.hex_c0.hex_77.Thm_GlobalTheory_RowRep_exists_adapt
import Theorems.hex_e5.hex_99.Thm_GlobalTheory_RowRep_eq_of_adapt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act Formalism.L2.SG.Saturated
open GlobalTheory GlobalTheory.RowRep
open Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
  Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowRep
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    (∀ Λ, IsRowLat D (X.Fu u) Λ → ∃ Λ' ∈ Y.what₂ u, ∃ σ, Adapt σ (lf D (X.Fu u)) (lf D (X.Fu u)) ∧
      Formalism.HermitianLatticesTheory.gmap σ Λ' = Λ) ∧
    ∀ Λ ∈ Y.what₂ u, ∀ Λ' ∈ Y.what₂ u, ∀ σ, Adapt σ (lf D (X.Fu u)) (lf D (X.Fu u)) →
      Formalism.HermitianLatticesTheory.gmap σ Λ' = Λ → Λ' = Λ :=
  fun _ _ Y u _ => ⟨fun Λ hΛ => exists_adapt Y u Λ hΛ,
    fun Λ hΛ Λ' hΛ' σ hσ hσΛ => eq_of_adapt Y u Λ hΛ Λ' hΛ' σ hσ hσΛ⟩
end GlobalTheory.RowRep
