-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalLiftFrames.coords_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:05:27.839441+00:00
-- url     : https://prove2.me/submissions/40b22ff1-70d6-46ab-8ad4-1e5e18c8b1be

import Definitions.hex_12.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionHypothesis
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Definitions.hex_4c.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelFPfB
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti
import Definitions.hex_e1.hex_42.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SatDVR
import Definitions.hex_50.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_Imports
import Definitions.hex_f7.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_AevalMemOfStable
import Definitions.hex_43.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DecompCoord
import Definitions.hex_26.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_ce.Thm_Formalism_MainNotions_N_Ln34_MQ_coord_smulE
import Theorems.hex_8e.hex_47.Thm_Formalism_MainNotions_N_Ln34_MQ_range_iff
import Theorems.hex_7a.hex_94.Thm_Formalism_MainNotions_N_Ln34_MQ_smulLA_eq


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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W}
namespace Formalism.MainNotions.N.Ln34.UniversalLiftFrames
theorem _root_.solution {T : LocLat G Qp LL O} {π' Eπ : LetA O n} {h' : ℕ} {c : ZMod n} {r : ℕ}
    (bL : Basis (Fin r) O (LcQ W T π' c)) {z : LA W T π' c} (hz : z ∈ LamLA W T π' Eπ h' c ⊤) :
    ∃ g : Fin r → LetA O n, (∀ i, g i ∈ W.AΔ) ∧ ∀ i, algebraMap (LetA O n) W.EE (Eπ ^ h') *
      TensorProduct.equivFinsuppOfBasisRight bL z i = algebraMap (LetA O n) W.EE ((letE c : LetA O n) * g i) := by
  have h := (MQ.range_iff π' c bL _).1 hz
  choose g hg e using h
  refine ⟨g, hg, fun i => ?_⟩
  rw [← e i, MQ.smulLA_eq, MQ.coord_smulE]
end Formalism.MainNotions.N.Ln34.UniversalLiftFrames
