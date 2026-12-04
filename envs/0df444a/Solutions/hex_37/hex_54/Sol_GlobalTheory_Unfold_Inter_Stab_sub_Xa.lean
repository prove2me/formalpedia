-- Prove2me | solution 1 for GlobalTheory.Unfold.Inter.Stab.sub_Xa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:07:05.72047+00:00
-- url     : https://prove2.me/submissions/4026e400-cfad-4ffb-b13d-2f0dca73a952

import Mathlib
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_38.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
import Theorems.hex_6f.hex_73.Thm_GlobalTheory_Unfold_Inter_fvec_cast
import Theorems.hex_7c.hex_28.Thm_GlobalTheory_Unfold_Inter_Xa_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Inter
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace GlobalTheory.Unfold.Inter
namespace Stab
theorem _root_.solution {s : S.V ≃ₗ[E] S.V} {F : FlagG S r T} (hs : Stab s F) (j : ℕ) (x : S.V)
    (hx : x ∈ F.Xa (j + 1)) : s x - x ∈ F.Xa j := by
  have : F.Xa (j + 1) ≤ (F.Xa j).comap ((s : S.V →ₗ[E] S.V) - LinearMap.id) := by
    rw [FlagG.Xa, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have h1 := hs a.castSucc
    rw [fvec_cast] at h1
    exact Xa_mono F (Nat.lt_succ_iff.mp ha) h1
  exact this hx
end Stab
end GlobalTheory.Unfold.Inter
