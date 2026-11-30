-- Prove2me | solution 1 for GlobalTheory.DegCnt.StabInv.bOne_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T08:03:18.024205+00:00
-- url     : https://prove2.me/submissions/f406bd9a-3c1c-43b1-8648-aaf151aefdc8

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_c7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonUnipotentStabiliserPreservesTermsAndDatum
import Theorems.hex_c3.hex_f3.Thm_GlobalTheory_DegCnt_StabInv_Keeps_flagX
import Theorems.hex_2b.hex_f8.Thm_GlobalTheory_DegCnt_StabInv_apply_mem_II
import Theorems.hex_71.hex_13.Thm_GlobalTheory_DegCnt_StabInv_smul_inf_rs
import Theorems.hex_7b.hex_ea.Thm_GlobalTheory_DegCnt_StabInv_idx_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.StabInv
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.DegCnt.StabInv
theorem _root_.solution {F F' : FlagD H r} {s : V ≃ₗ[K] V} (h : Keeps F s) (h' : Keeps F' s)
    (Λ : Submodule (𝓞 K) V) (j : ℕ) : bOne F F' (s • Λ) j = bOne F F' Λ j := by
  unfold bOne latF
  rw [smul_inf_rs s Λ h.flagX, smul_inf_rs s Λ (h.flag j), smul_inf_rs s Λ (apply_mem_II h h'),
    ← Submodule.smul_sup', idx_smul]
end GlobalTheory.DegCnt.StabInv
