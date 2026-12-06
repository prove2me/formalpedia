-- Prove2me | solution 2 for GlobalTheory.SeeConjGroup.Bwd.tab_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:13.735168+00:00
-- url     : https://prove2.me/submissions/6708d62f-61bd-4ed9-b460-a3c054ab54ca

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
import Theorems.hex_70.hex_dd.Thm_GlobalTheory_SeeConjGroup_Bwd_flag_e
import Theorems.hex_1a.hex_bc.Thm_GlobalTheory_SeeConjGroup_Bwd_flag_b
import Theorems.hex_60.hex_19.Thm_GlobalTheory_SeeConjGroup_Bwd_symmetricFlagBasisVectors_eq_centre
import Theorems.hex_7d.hex_86.Thm_GlobalTheory_SeeConjGroup_Bwd_flag_f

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
variable {M : Type} [Zero M] [Neg M] {ρ k : ℕ}
namespace GlobalTheory.SeeConjGroup.Bwd
theorem _root_.solution (P : M → M → Prop) (e f : Fin ρ → M) (b bD : Fin k → M) (z : M) {n : ℕ}
    (hn : n = 2 * ρ + k + 1)
    (hc : ∀ p q : Fin n, (q.1 ≤ p.1 ∨ (ρ ≤ p.1 ∧ p.1 < ρ + k ∧ q.1 = ρ + k)) →
      P (flagV ρ k n f e bD (-z) p) (flagV ρ k n e f b z q))
    (hz : ∀ s, P (-z) s → P z s) :
    (∀ a c, a.1 ≤ c.1 → P (f c) (e a) ∧ P (e a) (f c)) ∧ (∀ a c, P (e a) (e c)) ∧ (∀ a, P z (e a) ∧ P (e a) z) ∧
      (∀ a i, P (bD i) (e a) ∧ P (e a) (b i)) ∧ P z z ∧ (∀ i, P (bD i) z ∧ P z (b i)) ∧
      (∀ i j, i.1 ≤ j.1 → P (bD j) (b i)) := by
  let pe : Fin ρ → Fin n := fun a => ⟨a.1, by have := a.2; omega⟩
  let pb : Fin k → Fin n := fun i => ⟨ρ + i.1, by have := i.2; omega⟩
  let pz : Fin n := ⟨ρ + k, by omega⟩
  let pf : Fin ρ → Fin n := fun a => ⟨2 * ρ + k - a.1, by omega⟩
  have ve : ∀ a, flagV ρ k n e f b z (pe a) = e a := fun a => flag_e _ _ _ _ _ _ rfl
  have vb : ∀ i, flagV ρ k n e f b z (pb i) = b i := fun a => flag_b _ _ _ _ _ _ rfl
  have vz : flagV ρ k n e f b z pz = z := symmetricFlagBasisVectors_eq_centre _ _ _ _ _ rfl
  have vf : ∀ a, flagV ρ k n e f b z (pf a) = f a := fun a => flag_f _ _ _ _ _ _ rfl
  have de : ∀ a, flagV ρ k n f e bD (-z) (pe a) = f a := fun a => flag_e _ _ _ _ _ _ rfl
  have db : ∀ i, flagV ρ k n f e bD (-z) (pb i) = bD i := fun a => flag_b _ _ _ _ _ _ rfl
  have dz : flagV ρ k n f e bD (-z) pz = -z := symmetricFlagBasisVectors_eq_centre _ _ _ _ _ rfl
  have df : ∀ a, flagV ρ k n f e bD (-z) (pf a) = e a := fun a => flag_f _ _ _ _ _ _ rfl
  refine ⟨fun a c h => ⟨?_, ?_⟩, fun a c => ?_, fun a => ⟨hz _ ?_, ?_⟩, fun a i => ⟨?_, ?_⟩, hz _ ?_,
    fun i => ⟨?_, hz _ ?_⟩, fun i j h => ?_⟩
  · have := hc (pe c) (pe a) (Or.inl h)
    rwa [de, ve] at this
  · have := hc (pf a) (pf c) (Or.inl (by show 2 * ρ + k - c.1 ≤ 2 * ρ + k - a.1; omega))
    rwa [df, vf] at this
  · have := hc (pf a) (pe c) (Or.inl (by have := a.2; have := c.2; show c.1 ≤ 2 * ρ + k - a.1; omega))
    rwa [df, ve] at this
  · have := hc pz (pe a) (Or.inl (by have := a.2; show a.1 ≤ ρ + k; omega))
    rwa [dz, ve] at this
  · have := hc (pf a) pz (Or.inl (by have := a.2; show ρ + k ≤ 2 * ρ + k - a.1; omega))
    rwa [df, vz] at this
  · have := hc (pb i) (pe a) (Or.inl (by have := a.2; show a.1 ≤ ρ + i.1; omega))
    rwa [db, ve] at this
  · have := hc (pf a) (pb i) (Or.inl (by have := a.2; have := i.2; show ρ + i.1 ≤ 2 * ρ + k - a.1; omega))
    rwa [df, vb] at this
  · have := hc pz pz (Or.inl le_rfl)
    rwa [dz, vz] at this
  · have := hc (pb i) pz (Or.inr ⟨by show ρ ≤ ρ + i.1; omega, by have := i.2; show ρ + i.1 < ρ + k; omega, rfl⟩)
    rwa [db, vz] at this
  · have := hc pz (pb i) (Or.inl (by have := i.2; show ρ + i.1 ≤ ρ + k; omega))
    rwa [dz, vb] at this
  · have := hc (pb j) (pb i) (Or.inl (by show ρ + i.1 ≤ ρ + j.1; omega))
    rwa [db, vb] at this
end GlobalTheory.SeeConjGroup.Bwd
