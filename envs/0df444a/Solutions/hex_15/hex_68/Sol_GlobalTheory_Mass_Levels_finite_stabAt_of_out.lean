-- Prove2me | solution 1 for GlobalTheory.Mass.Levels.finite_stabAt_of_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:37:15.214851+00:00
-- url     : https://prove2.me/submissions/9cff61a4-4473-4dfa-b421-d1d2023a6c52

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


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
namespace GlobalTheory.Mass.Levels
theorem _root_.solution {G : Type} [Group G] {Γ L : Subgroup G}
    (h : ∀ c : Formalism.UG.ClassSet Γ L, Finite (stabAt Γ L c.out)) (g : G) : Finite (stabAt Γ L g) := by
  haveI := h (DoubleCoset.mk Γ L g)
  haveI : Nonempty (stabAt Γ L (DoubleCoset.mk Γ L g).out) := ⟨⟨1, one_mem_stabAt _ _ _⟩⟩
  refine Nat.finite_of_card_ne_zero ?_
  rw [← stabOrder_mk, ← DoubleCoset.out_eq' _ _ (DoubleCoset.mk _ _ g), stabOrder_mk]
  exact Nat.card_pos.ne'
end GlobalTheory.Mass.Levels
