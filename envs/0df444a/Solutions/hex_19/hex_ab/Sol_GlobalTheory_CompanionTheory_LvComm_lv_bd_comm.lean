-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LvComm.lv_bd_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:45:06.311153+00:00
-- url     : https://prove2.me/submissions/67215dc8-6c73-4f90-95bd-f6b2cc6c09dd

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
import Definitions.hex_30.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviCommuteUnipotentBoundary
import Theorems.hex_66.hex_db.Thm_GlobalTheory_CompanionTheory_LvComm_comm_same
import Theorems.hex_8f.hex_bd.Thm_GlobalTheory_CompanionTheory_LvComm_comm_cross
import Theorems.hex_9c.hex_28.Thm_GlobalTheory_CompanionTheory_LvComm_bdL_eq
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_LvComm_Lv_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
open Formalism.REAL (GlRel)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LvComm
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ}
namespace GlobalTheory.CompanionTheory.LvComm
theorem _root_.solution : ∀ (n : ℕ) (lev : Fin n → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V),
    Monotone lev → IsPairA E1 E2 → ∀ p q : Fin n, lev p = lev q →
      (Lv lev E1 E2 p q * bdL (inUU lev) E1 E2 : Module.End ℂ (Cq n V)) = bdL (inUU lev) E1 E2 * Lv lev E1 E2 p q := by
  intro n lev V _ _ E1 E2 hm hE p q hpq
  obtain ⟨h1, h2, h12⟩ := hE
  have hs : ((1 : ℂ) * 1 = 1) ∧ ((-1 : ℂ) * -1 = 1) ∧ ((1 : ℂ) * -1 = -1) ∧ ((-1 : ℂ) * 1 = -1) := by
    norm_num
  rw [Lv_eq hm E1 E2 hpq, bdL_eq]
  exact (Commute.add_left
    (Commute.add_right (comm_same hm hs.1 h1 hpq) (comm_cross hs.2.2.1 h12 p q))
    (Commute.add_right (comm_cross hs.2.2.2 (fun a b c d => (h12 c d a b).symm) p q)
      (comm_same hm hs.2.1 h2 hpq))).eq
end GlobalTheory.CompanionTheory.LvComm
