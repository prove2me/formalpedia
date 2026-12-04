-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb.span_partLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:47:18.583881+00:00
-- url     : https://prove2.me/submissions/e1ba4df6-d7d7-4fbe-aefd-a00373eca84b

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Theorems.hex_a0.hex_0f.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_ok_smul_eq
import Theorems.hex_25.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_exists_smul_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K]
open Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
variable [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
theorem _root_.solution (hL : A.LatG) (e : Matrix (Fin A.Dg) (Fin A.Dg) K) :
    Submodule.span K (A.partLat e : Set (Fin A.Dg → K)) = LinearMap.range e.mulVecLin := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    exact hy.2
  · intro w hw
    have hw' : w ∈ Submodule.span K (A.Rg : Set (Fin A.Dg → K)) := by
      rw [hL.span_eq_top]; exact Submodule.mem_top
    obtain ⟨d, hd, hm⟩ := exists_smul_mem A.Rg w hw'
    have hdK : algebraMap (𝓞 K) K d ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)]; exact hd
    have hmem : d • w ∈ A.partLat e := by
      refine ⟨hm, ?_⟩
      show d • w ∈ LinearMap.range e.mulVecLin
      rw [ok_smul_eq]
      exact Submodule.smul_mem _ _ hw
    have : w = (algebraMap (𝓞 K) K d)⁻¹ • (d • w) := by
      rw [ok_smul_eq, smul_smul, inv_mul_cancel₀ hdK, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
end Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
