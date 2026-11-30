-- Prove2me | solution 1 for GlobalTheory.CongruenceSubgroupIndex.isOpen_congruence_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:49:32.295996+00:00
-- url     : https://prove2.me/submissions/831ed7b0-5980-4ffc-83df-9c929904844e

import Mathlib
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexZpowersSupCongruence
import Theorems.hex_1a.hex_50.Thm_GlobalTheory_CongruenceSubgroupIndex_isOpen_ball

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.CongruenceSubgroupIndex
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GlobalTheory.CongruenceSubgroupIndex
theorem _root_.solution (γ : ValueGroupWithZero K) (hγ : γ ≤ 1) (h0 : γ ≠ 0) :
    IsOpen (f0 γ hγ h0 : Set Kˣ) :=
  (isOpen_ball h0).preimage (f := fun x : Kˣ => (x : K) - 1)
    (Units.continuous_val.sub continuous_const)
end GlobalTheory.CongruenceSubgroupIndex
