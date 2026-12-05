-- Prove2me | solution 1 for GlobalTheory.SeeConjGroup.Bwd.entry_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:15:08.870208+00:00
-- url     : https://prove2.me/submissions/521094a1-2522-433e-a7ca-10ecb7dd976c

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
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
import Definitions.hex_f1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianFormDualFlagEqReducedFrameCoordinatesStatement
import Definitions.hex_58.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSpanAddSmulLatticeOfFrameCoeffsZmodStatement
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueCoordinatesInFrameLinearStabiliserStatement
import Definitions.hex_bf.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFrameHermitianIdeal
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix
import Theorems.hex_7d.hex_4b.Thm_GlobalTheory_SeeConjGroup_Bwd_all_tri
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
noncomputable section
open GlobalTheory GlobalTheory.SeeConjGroup GlobalTheory.SeeConjGroup.Bwd
open Formalism.L2.SG.Pf.BunEx.Unip Formalism.L2.SG.Pf.unitaryCongruence
theorem solution {κ : Type} [CommRing κ] {n r ρ k : ℕ} (h : n = r) (hr : r ≤ n) (N : GL (Fin n) κ)
    (hN : upperLeftBlock hr N ∈ unipSym κ r ρ k) (p q : Fin n) (hpq : q.1 ≤ p.1 ∨ (ρ ≤ p.1 ∧ p.1 < ρ + k ∧ q.1 = ρ + k)) :
    (N : Matrix (Fin n) (Fin n) κ) p q = if p = q then 1 else 0 := by
  subst h
  have e : ∀ i j, ((upperLeftBlock hr N : GL (Fin n) κ) : Matrix (Fin n) (Fin n) κ) i j = (N : Matrix (Fin n) (Fin n) κ) i j := by
    intro i j
    rw [upper_block_val_submatrix hr (all_tri rfl N)]
    rfl
  obtain ⟨⟨h1, h2⟩, h3⟩ := hN
  rw [← e]
  by_cases hp : p = q
  · rw [if_pos hp, hp]; exact h2 q
  · rw [if_neg hp]
    rcases hpq with hpq | ⟨a, b, c⟩
    · exact h1 (show q.1 < p.1 from lt_of_le_of_ne hpq (fun h => hp (Fin.ext h.symm)))
    · exact h3 p q a b c
