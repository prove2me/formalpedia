-- Prove2me | solution 1 for GlobalTheory.Mass.Levels.eq_latStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:37:41.519365+00:00
-- url     : https://prove2.me/submissions/02a4e049-4dd4-437f-b8e3-9542c2c9c083

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Theorems.hex_27.hex_c0.Thm_GlobalTheory_Mass_Levels_inf_comap_latStab
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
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
variable {V K}
variable (V)
namespace GlobalTheory.Mass.Levels
theorem _root_.solution {π : GA D V →* HA (Af D.host.F) D.sp.cm.sig V.gram} (hπ : IsFinProj D.sp.cm.sig V.gram π)
    {S : Subgroup (HA (Af D.host.F) D.sp.cm.sig V.gram)}
    (hS : (GfC V ⊓ S.comap π : Subgroup (GA D V)) = KsphC V ∅) : S = latStab V := by
  rw [← inf_comap_latStab V hπ, SetLike.coe_set_eq] at hS
  ext b
  obtain ⟨h1, h2⟩ := parts_spec D.sp.cm.sig V.gram
  obtain ⟨k, k1, k2⟩ := h2 1 (HA.mat (Af D.host.F) D.sp.cm.sig V.gram b)
  let k' : GA D V := ⟨k, (h1 k).2 ⟨k1 ▸ one_mem _, k2 ▸ b.2⟩⟩
  have hk : k' ∈ GfC V := k1
  have e : π k' = b := Subtype.ext ((hπ _).trans k2)
  have := SetLike.ext_iff.1 hS k'
  rw [← e]
  exact ⟨fun h => (this.1 ⟨hk, h⟩).2, fun h => (this.2 ⟨hk, h⟩).2⟩
end GlobalTheory.Mass.Levels
