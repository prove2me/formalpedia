-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.unitB_lie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:32:52.196107+00:00
-- url     : https://prove2.me/submissions/f82047ff-d0fd-461b-a395-fa9dd650fb9e

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_67.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulIntegralStatement
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_cb.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_mulVec
import Theorems.hex_b5.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_conj_bvec
import Theorems.hex_f3.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_bvec_left
import Theorems.hex_63.hex_32.Thm_Formalism_FourierDecayAlt_P_Qx8_dot_bvec
import Theorems.hex_e1.hex_6c.Thm_Formalism_FourierDecayAlt_P_B2x3_hpk_e
import Theorems.hex_45.hex_e5.Thm_Formalism_FourierDecayAlt_P_B2x3_hpk_es
import Theorems.hex_5f.hex_c2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_hpk_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution {m : ℕ} (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (hB : ∀ a, inWb k r (Bs a)) (i : Fin (r + 1))
    (a b : Fin m) :
    inLieLev k r i (hpart1 (Hpk k r) (unitB (Hpk k r) Bs a b)) ∧
      inLieLev k r i (hpart2 (Hpk k r) (unitB (Hpk k r) Bs a b)) := by
  have hs := hpart_skew (Hpk k r) (unitB (Hpk k r) Bs a b) WeylGroupFacts.hpk_sq hpk_herm
  have he : ∀ c : Fin r, ∀ a : Fin m, Bs a (eI k r c) = 0 := fun c a => hB a _ (Or.inl c.isLt)
  have hes : ∀ c : Fin r, ∀ a : Fin m, Bs a (esI k r c) = 0 := fun c a =>
    hB a _ (Or.inr (by have := c.isLt; simp only [esI]; omega))
  have z1 : ∀ c : Fin r, unitB (Hpk k r) Bs a b *ᵥ bvec (eI k r c) = 0 := by
    intro c
    rw [unitB_mulVec, herm_bvec_left, hpk_e, dot_bvec, Pi.star_apply, hes, star_zero, zero_smul]
  have z2 : ∀ c : Fin r, unitB (Hpk k r) Bs a b *ᵥ bvec (esI k r c) = 0 := by
    intro c
    rw [unitB_mulVec, herm_bvec_left, hpk_es, dot_bvec, Pi.star_apply, he, star_zero, zero_smul]
  have z3 : ∀ c : Fin r, ((Hpk k r)⁻¹ * (unitB (Hpk k r) Bs a b)ᴴ * Hpk k r) *ᵥ bvec (eI k r c) = 0 := by
    intro c
    rw [← Matrix.mulVec_mulVec, hpk_e, ← Matrix.mulVec_mulVec, unitB_conj_bvec _ _ _ _ _ (hes c a),
      Matrix.mulVec_zero]
  have z4 : ∀ c : Fin r, ((Hpk k r)⁻¹ * (unitB (Hpk k r) Bs a b)ᴴ * Hpk k r) *ᵥ bvec (esI k r c) = 0 := by
    intro c
    rw [← Matrix.mulVec_mulVec, hpk_es, ← Matrix.mulVec_mulVec, unitB_conj_bvec _ _ _ _ _ (he c a),
      Matrix.mulVec_zero]
  refine ⟨⟨hs.1, fun c _ => ⟨?_, ?_⟩⟩, ⟨hs.2, fun c _ => ⟨?_, ?_⟩⟩⟩
  · unfold hpart1; rw [Matrix.smul_mulVec, Matrix.sub_mulVec, z1, z3]; simp
  · unfold hpart1; rw [Matrix.smul_mulVec, Matrix.sub_mulVec, z2, z4]; simp
  · unfold hpart2; rw [Matrix.smul_mulVec, Matrix.add_mulVec, z1, z3]; simp
  · unfold hpart2; rw [Matrix.smul_mulVec, Matrix.add_mulVec, z2, z4]; simp
end Formalism.FourierDecayAlt.P.Qx8
