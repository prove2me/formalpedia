-- Prove2me | solution 1 for GlobalTheory.TopFlip.MeasLevel.not_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T17:08:39.191304+00:00
-- url     : https://prove2.me/submissions/69a2fcf5-6ba0-4a06-8dbb-6f643c554881

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_df.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealQuotientVolumeGrowthOfScalarHypotheses
import Definitions.hex_33.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardResidueFieldOfRingEquivAdicCompletion
import Definitions.hex_dd.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricDoubleIntegralsPositionOneEqCellSum
import Definitions.hex_28.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridVertexMeasureEqOfSameNormalisation
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainCompositeLiftIntertwinesFiniteGroupActions
import Definitions.hex_f5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGridBlockCongruenceOffTypePrimeDescription
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Definitions.hex_58.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlResidueSurjective
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f3.hex_58.Thm_Formalism_HC_D7_exists_prime_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e2.hex_d3.Thm_GlobalTheory_BadShare_not_two_primes
import Theorems.hex_c8.hex_d5.Thm_GlobalTheory_ChainTw_RModel_not_two_primes
import Theorems.hex_cb.hex_1b.Thm_GlobalTheory_GridPlaces_exists_prime_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_11.hex_a7.Thm_GlobalTheory_InertParity_FiniteOrder_exists_prime_mem
import Theorems.hex_db.hex_2c.Thm_GlobalTheory_InertTrivial_exists_prime_mem
import Theorems.hex_d2.hex_6c.Thm_GlobalTheory_LevelAction_not_isConjPl
import Theorems.hex_2a.hex_9f.Thm_GlobalTheory_LevelRamif_exists_prime_mem
import Theorems.hex_4d.hex_8e.Thm_GlobalTheory_LevelRamif_natCast_mem_conj
import Theorems.hex_e8.hex_d0.Thm_GlobalTheory_LevelRamif_not_two_primes
import Theorems.hex_b1.hex_7d.Thm_GlobalTheory_LevelRamif_typePrime_mem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_a9.hex_71.Thm_GlobalTheory_NearerNeighbour_exists_prime_mem
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_ProjectedLift_not_isConjPl
import Theorems.hex_e1.hex_46.Thm_GlobalTheory_TypePlaces_not_isConjPl
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
open ValuativeRel
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TopFlip GlobalTheory.TopFlip.MeasLevel
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc} {μ₀ : T}
open Classical
namespace GlobalTheory.TopFlip.MeasLevel
theorem _root_.solution (h : L.Is μ₀) (t : T) : ∀ P ∈ L.Pg ∪ L.Q t, ∀ P' ∈ L.Pg ∪ L.Q t, ¬ Lev.IsConjPl P P' := by
  intro P hP P' hP' hc
  rcases Finset.mem_union.1 hP with hP | hP <;> rcases Finset.mem_union.1 hP' with hP' | hP'
  · obtain ⟨k, hk⟩ := (h.Pg P).1 hP
    obtain ⟨k', hk'⟩ := (h.Pg P').1 hP'
    exact GlobalTheory.ProjectedLift.not_isConjPl L.C.P hk hk' hc
  · obtain ⟨k, hk⟩ := (h.Pg P).1 hP
    obtain ⟨q, hq, hm, hne⟩ := GlobalTheory.LevelRamif.exists_prime_mem (h.Q_pl t) hP'
    exact GlobalTheory.LevelRamif.not_two_primes P' hq (D.host.g_prime k) (hne k) hm
      (GlobalTheory.LevelRamif.natCast_mem_conj hc (GlobalTheory.LevelRamif.typePrime_mem hk))
  · obtain ⟨k, hk⟩ := (h.Pg P').1 hP'
    obtain ⟨q, hq, hm, hne⟩ := GlobalTheory.LevelRamif.exists_prime_mem (h.Q_pl t) hP
    exact GlobalTheory.LevelRamif.not_two_primes P' hq (D.host.g_prime k) (hne k) (GlobalTheory.LevelRamif.natCast_mem_conj hc hm)
      (GlobalTheory.LevelRamif.typePrime_mem hk)
  · exact (h.Q_pl t P hP).2 P' hP' hc
end GlobalTheory.TopFlip.MeasLevel
