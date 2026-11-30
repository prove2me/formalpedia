-- Prove2me | solution 1 for GlobalTheory.DegMove.mvN_Ref
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:24.122766+00:00
-- url     : https://prove2.me/submissions/2bf752e1-09b9-4820-bb8d-574742c1eacc

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_a4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermFramePairNormalFormMovedByIsometry
import Theorems.hex_67.hex_a5.Thm_GlobalTheory_DegMove_smul_inf
import Theorems.hex_a2.hex_be.Thm_GlobalTheory_DegMove_smul_sup
import Theorems.hex_57.hex_67.Thm_GlobalTheory_DegMove_rs_smul
import Theorems.hex_1c.hex_34.Thm_GlobalTheory_DegMove_mvN_Wn
import Theorems.hex_d3.hex_06.Thm_GlobalTheory_DegMove_isotropicNormalFormMapIsometry_baseLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegMove
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} {s : V ≃ₗ[K] V}
variable (hs : s ∈ isomGrp H) (N : NF H r)
namespace GlobalTheory.DegMove
theorem _root_.solution (L : Submodule (𝓞 K) V) : (mvN hs N).Ref (s • L) = s • N.Ref L := by
  unfold NF.Ref
  rw [isotropicNormalFormMapIsometry_baseLattice, mvN_Wn, rs_smul, smul_inf, smul_sup]
end GlobalTheory.DegMove
