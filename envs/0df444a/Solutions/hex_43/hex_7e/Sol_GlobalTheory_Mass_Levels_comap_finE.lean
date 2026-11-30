-- Prove2me | solution 1 for GlobalTheory.Mass.Levels.comap_finE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:12:27.000897+00:00
-- url     : https://prove2.me/submissions/3354aea4-fcdc-4c45-8644-13cf8985b415

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_65.hex_90.Thm_GlobalTheory_Mass_parts_spec
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Lev MeasureTheory NumberField Matrix
open Formalism.UG (bc inclE stabAt IsTotDef Jpq)
open Formalism.L2.DIV (UA UQ UR Cl Gam)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Levels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D)))
namespace GlobalTheory.Mass.Levels
theorem _root_.solution : K.comap (finE V) = levA V K ⊔ GinfC V := by
  refine le_antisymm (fun g hg => ?_) (sup_le inf_le_right fun g hg => ?_)
  · obtain ⟨h1, h2⟩ := parts_spec D.sp.cm.sig V.gram
    obtain ⟨k, k1, k2⟩ := h2 1 (finHom V g)
    have hk : k ∈ HR (AF D.host.F) D.sp.cm.sig V.gram :=
      (h1 k).2 ⟨k1 ▸ one_mem _, k2 ▸ ((h1 _).1 g.2).2⟩
    let k' : GA D V := ⟨k, hk⟩
    have e : finHom V k' = finHom V g := k2
    rw [← mul_inv_cancel_left k' g]
    refine mul_mem (Subgroup.mem_sup_left ⟨k1, ?_⟩) (Subgroup.mem_sup_right ?_)
    · change bc (swapAE D) (finHom V k') ∈ K
      rw [e]
      exact hg
    · change finHom V (k'⁻¹ * g) = 1
      rw [map_mul, map_inv, e, inv_mul_cancel]
  · change bc (swapAE D) (finHom V g) ∈ K
    rw [show finHom V g = 1 from hg, map_one]
    exact one_mem _
end GlobalTheory.Mass.Levels
