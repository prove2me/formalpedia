-- Prove2me | solution 1 for GlobalTheory.Mass.Levels.inf_comap_latStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:03:36.220119+00:00
-- url     : https://prove2.me/submissions/1809187e-8d0e-495b-9f59-cfba24f18b4f

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Theorems.hex_b1.hex_d3.Thm_GlobalTheory_Mass_Levels_mem_latStab
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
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
theorem _root_.solution {π : GA D V →* HA (Af D.host.F) D.sp.cm.sig V.gram}
    (hπ : IsFinProj D.sp.cm.sig V.gram π) : (GfC V ⊓ (latStab V).comap π : Subgroup (GA D V)) = KsphC V ∅ := by
  ext g
  have e : (HA.mat (Af D.host.F) D.sp.cm.sig V.gram (π g)).1 = finMat D.sp.cm.sig V.gram g :=
    congrArg Units.val (hπ g)
  have e' : g ∈ (latStab V).comap π ↔ _ := mem_latStab V (π g)
  rw [e] at e'
  exact ⟨fun h => ⟨h.1, e'.1 h.2, fun v hv => absurd hv (Finset.notMem_empty v)⟩, fun h => ⟨h.1, e'.2 h.2.1⟩⟩
end GlobalTheory.Mass.Levels
