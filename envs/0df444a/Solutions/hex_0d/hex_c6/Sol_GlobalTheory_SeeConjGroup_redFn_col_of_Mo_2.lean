-- Prove2me | solution 2 for GlobalTheory.SeeConjGroup.redFn_col_of_Mo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:58:52.537282+00:00
-- url     : https://prove2.me/submissions/03039a33-2ae3-413c-94e7-d9af8be0ee39

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BSlotD
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueCoordinatesInFrameLinearStabiliserStatement
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_7b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionMemUnipSymOfFlagCongruences
import Theorems.hex_b3.hex_f7.Thm_GlobalTheory_SeeConjGroup_redFn_col
import Theorems.hex_09.hex_5b.Thm_GlobalTheory_SeeConjGroup_single_mem_pi_bot
import Theorems.hex_48.hex_a5.Thm_GlobalTheory_SeeConjGroup_redV_Mo
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
open GlobalTheory.SeeConjGroup Formalism.L2.SG.HidaSetting
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeeConjGroup
open Classical
set_option maxHeartbeats 1000000
namespace GlobalTheory.SeeConjGroup
theorem _root_.solution (D : D7) (g : ℕ) (β : GL (Fin (Yc D 0).rank) (EAf D)) (PP : Pl D.host.E) (hβ : IsFrame β (II D).L)
    (hg : ((g : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) (w : Fin (Yc D 0).rank → VA (II D))
    (hw : ∀ j, w j ∈ Formalism.L2.Herm.hatL (F := D.host.F) (E := D.host.E) (n := (Yc D 0).rank) (II D).L ∧
      redV β PP (w j) = Pi.single j 1)
    (M : GL (Fin (Yc D 0).rank) (EAf D)) (hM : M ∈ St β) (j : Fin (Yc D 0).rank) (v : VA (II D)) (hv : w j = v)
    (S : Set (VA (II D))) (A : Set (Fin (Yc D 0).rank))
    (hmo : (M.val - 1) *ᵥ v ∈ Formalism.L2.SG.Pf.unitaryCongruence.Mo (II D) g S)
    (hS : ∀ s ∈ S, (∃ p ∈ A, s = w p) ∨
      (s ∈ Formalism.L2.Herm.hatL (F := D.host.F) (E := D.host.E) (n := (Yc D 0).rank) (II D).L ∧ redV β PP s = 0)) :
    ∀ q, q ∉ A → ((redFn β PP M : GL (Fin (Yc D 0).rank) (kP PP)) : Matrix (Fin (Yc D 0).rank) (Fin (Yc D 0).rank) (kP PP)) q j =
      if q = j then 1 else 0 := by
  subst hv
  refine redFn_col hβ PP M hM (w j) j (hw j).1 (hw j).2 A ?_
  refine redV_Mo D g β PP hβ hg _ S ?_ _ hmo
  intro s hs
  rcases hS s hs with ⟨p, hp, rfl⟩ | ⟨h1, h2⟩
  · refine ⟨(hw p).1, ?_⟩
    rw [(hw p).2]
    exact single_mem_pi_bot hp
  · refine ⟨h1, ?_⟩
    rw [h2]
    exact Submodule.zero_mem _
end GlobalTheory.SeeConjGroup
