-- Prove2me | solution 1 for GlobalTheory.DegMove.mv_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:36.406611+00:00
-- url     : https://prove2.me/submissions/dd908813-ad39-4b4d-b173-b85c62854123

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_a4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermFramePairNormalFormMovedByIsometry
import Theorems.hex_a2.hex_be.Thm_GlobalTheory_DegMove_smul_sup
import Theorems.hex_fd.hex_62.Thm_GlobalTheory_DegMove_memR
import Theorems.hex_57.hex_67.Thm_GlobalTheory_DegMove_rs_smul
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegMove
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V] {H : HermSpace K V} {r : ℕ} {s : V ≃ₗ[K] V}
variable (hs : s ∈ isomGrp H) (F F' : FlagD H r)
namespace GlobalTheory.DegMove
theorem _root_.solution (Λ : Submodule R V) (a : Fin (r + 1)) : lead (mv hs F) (s • Λ) a = lead F Λ a := by
  unfold lead
  rw [mv_Xa, rs_smul, smul_sup]
  ext t
  simp only [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, mv_e,
    ← map_smul, memR]
end GlobalTheory.DegMove
