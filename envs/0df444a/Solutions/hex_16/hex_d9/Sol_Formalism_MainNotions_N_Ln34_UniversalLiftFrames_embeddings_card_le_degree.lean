-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalLiftFrames.embeddings_card_le_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:36.068889+00:00
-- url     : https://prove2.me/submissions/53a16aa0-8417-4d9f-a570-f4dbb2fb2c27

import Definitions.hex_50.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_Imports
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
import Definitions.hex_4c.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfG
import Definitions.hex_a3.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3downPfFildRConst
import Definitions.hex_a9.hex_29.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_KapPiPf
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_47.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftRingMembership
import Theorems.hex_e4.hex_88.Thm_Formalism_MainNotions_N_Ln34_GenPf_natCard_emb
import Theorems.hex_56.hex_15.Thm_Formalism_MainNotions_N_Ln34_kapPiPf_card
import Theorems.hex_a9.hex_75.Thm_Formalism_MainNotions_N_Ln34_u3upPf_pt_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries
namespace Formalism.MainNotions.N.Ln34.UniversalLiftFrames
theorem _root_.solution (D : D7) (HW : HWOf D.loc) {l : ℕ} [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL)
    (c : ZMod (finrank ℚ_[l] ↥(K0 K))) :
    ∃ τs : Finset (↥K.1 →ₐ[ℚ_[l]] ↥LL.1), (∀ τ ζ, Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG c ζ τ → τ ∈ τs) ∧
      τs.card ≤ finrank ↥(K0 K) ↥K.1 := by
  classical
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  haveI : Finite (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) := by
    apply Nat.finite_of_card_ne_zero
    rw [GenPf.natCard_emb K LL hG]
    exact (Module.finrank_pos (R := ℚ_[l]) (M := ↥K.1)).ne'
  haveI := Fintype.ofFinite (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
  haveI : FiniteDimensional ↥(K0 K) ↥K.1 := Module.Finite.right ℚ_[l] ↥(K0 K) ↥K.1
  refine ⟨Finset.univ.filter (fun τ => Formalism.MainNotions.DeltaInvariantLattices.OverLetter ((HW l).W K 1 LL hG) τ c),
    fun τ ζ hpt => Finset.mem_filter.2 ⟨Finset.mem_univ _, u3upPf_pt_over D HW hG c ζ τ hpt⟩, ?_⟩
  have h := kapPiPf_card ((HW l).W K 1 LL hG) c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact h
end Formalism.MainNotions.N.Ln34.UniversalLiftFrames
