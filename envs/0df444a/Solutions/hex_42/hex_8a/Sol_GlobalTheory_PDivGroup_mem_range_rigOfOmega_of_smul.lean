-- Prove2me | solution 1 for GlobalTheory.PDivGroup.mem_range_rigOfOmega_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T21:02:17.342588+00:00
-- url     : https://prove2.me/submissions/42dcabd2-376a-41cc-a587-9e908d27a98e

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_3f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparisonStatement
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasisStatement
import Definitions.hex_8f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRangeStatement
import Definitions.hex_61.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaInjectiveSaturation
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_b2.hex_38.Thm_GlobalTheory_PDivGroup_exact_rigOfOmega_rigToExt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.PDivGroup
namespace GlobalTheory.PDivGroup
theorem _root_.solution {p : ℕ} {R : Type} [CommRing R] [IsDomain R]
    (G : PDivGroup p R) [Module.Free R G.VecExt] (r : R) (x : G.RigExt) (hr : r ≠ 0)
    (hx : r • x ∈ LinearMap.range G.rigOfOmega) : x ∈ LinearMap.range G.rigOfOmega := by
  have h1 : G.rigToExt (r • x) = 0 := (G.exact_rigOfOmega_rigToExt _).2 hx
  rw [map_smul] at h1
  exact (G.exact_rigOfOmega_rigToExt x).1 ((smul_eq_zero.1 h1).resolve_left hr)
end GlobalTheory.PDivGroup
