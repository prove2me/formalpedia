-- Prove2me | solution 1 for GlobalTheory.DegMove.flagPairDefinitePartLattice_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:41:21.843884+00:00
-- url     : https://prove2.me/submissions/cbb7f9f0-d20b-471a-9ce5-9116955f189c

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_a4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermFramePairNormalFormMovedByIsometry
import Theorems.hex_67.hex_a5.Thm_GlobalTheory_DegMove_smul_inf
import Theorems.hex_57.hex_67.Thm_GlobalTheory_DegMove_rs_smul
import Theorems.hex_88.hex_68.Thm_GlobalTheory_DegMove_perp_smul
import Theorems.hex_65.hex_50.Thm_GlobalTheory_DegMove_isotropicFrameMapIsometry_pairComplement
import Theorems.hex_2b.hex_6a.Thm_GlobalTheory_DegMove_mv_latL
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
theorem _root_.solution (Λ : Submodule R V) : flagPairDefinitePartLattice (mv hs F) (mv hs F') (s • Λ) = s • flagPairDefinitePartLattice F F' Λ := by
  simp only [flagPairDefinitePartLattice, wSp, mv_latL, isotropicFrameMapIsometry_pairComplement, perp_smul hs, rs_smul, smul_inf]
end GlobalTheory.DegMove
