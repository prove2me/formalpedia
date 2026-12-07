-- Prove2me | solution 2 for GlobalTheory.PartDims.part_conj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:57:53.279096+00:00
-- url     : https://prove2.me/submissions/93e89716-51fc-438e-ac01-377fd242361c

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitDetOfSplitDetermines
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameterStatement
import Definitions.hex_51.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquivStatement
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemOfCoeffRealStatement
import Definitions.hex_8b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPolynomialDegreeLeRankStatement
import Definitions.hex_0a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPolynomialCoefficientsEqStatement
import Definitions.hex_25.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormsEqKilledByGroupAlgebraStatement
import Definitions.hex_f5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelTypeHeckeKilledCorrespondMatchingIsoStatement
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevelsStatement
import Definitions.hex_2f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugateStatement
import Definitions.hex_67.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModelsMultiplicityEqualStatement
import Definitions.hex_9c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicitiesStatement
import Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEigenvalueAtBaseFrameStatement
import Definitions.hex_30.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometryStatement
import Definitions.hex_0c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicIsometryMatchingFramesStatement
import Definitions.hex_5d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMulRight
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignAtBasePlaceEqEmbedding
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_PartDims_mem_hPart
import Theorems.hex_db.hex_d7.Thm_GlobalTheory_PartDims_rank_weight_component_eq
import Theorems.hex_cc.hex_c5.Thm_GlobalTheory_PartDims_unitary_rel
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_cd.hex_57.Thm_Formalism_L2_Col_SplitOff_q_ne_zero
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_fe.hex_34.Thm_GlobalTheory_CuspMult_EqCut_mem_hPart
import Theorems.hex_50.hex_3f.Thm_GlobalTheory_PartsCompare_polE_coeff_zero
import Theorems.hex_7e.hex_da.Thm_GlobalTheory_PartsCompare_polW_eq
import Theorems.hex_8a.hex_47.Thm_GlobalTheory_PartsCompare_q_ne_zero
import Theorems.hex_c9.hex_81.Thm_GlobalTheory_T_dual_polynomial_coefficients_eq
import Theorems.hex_7e.hex_06.Thm_GlobalTheory_T_family_polynomial_degree_le_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.PartDims
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.PartDims
theorem _root_.solution {s : ℕ} (hs : A.fam.Ok s) (h : R.Char F) (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (p : A.fam.base.Ix)
    {U : Submodule ℂ (MMap (R.MW i σ))} (hU : U ≤ R.Wall i σ) :
    U ⊓ hPart (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q
        (fun P => (RealDat.polE (A := A) p.1 P).map (starRingEnd ℂ)) =
      U ⊓ hPart (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polW (A := A) p.1) := by
  ext x
  refine and_congr_right fun hx => ?_
  by_cases h0 : x = 0
  · subst h0
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  have key : ∀ P ∈ A.ok A.μ0,
      (x ∈ hPart (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q
        (fun P => (RealDat.polE (A := A) p.1 P).map (starRingEnd ℂ)) ∨
      x ∈ hPart (R.MW i σ) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok A.μ0) R.pl A.q (RealDat.polW (A := A) p.1)) →
      ∀ k ≤ (Wc D i).rank,
        ((RealDat.polE (A := A) p.1 P).map (starRingEnd ℂ)).coeff k / ((-1) ^ k * (A.q P : ℂ) ^ (k * (k - 1) / 2)) =
        (RealDat.polW (A := A) p.1 P).coeff k / ((-1) ^ k * (A.q P : ℂ) ^ (k * (k - 1) / 2)) := by
    intro P hP hor k hk
    have hq := GlobalTheory.PartsCompare.q_ne_zero hs hP
    rw [rank_weight_component_eq] at hk
    refine GlobalTheory.T.dual_polynomial_coefficients_eq (A.q P) D.R.r (RealDat.polE (A := A) p.1 P) _ _ hq (GlobalTheory.PartsCompare.polE_coeff_zero h p P)
      (GlobalTheory.T.family_polynomial_degree_le_rank R F hs h p P hP) (fun _ => rfl) (fun _ => by rw [← GlobalTheory.PartsCompare.polW_eq _ hq]) ?_ k hk
    exact hor.imp (fun e => unitary_rel h i σ (hU hx) h0 e hP _ fun _ => rfl)
      (fun e => unitary_rel h i σ (hU hx) h0 e hP _ fun _ => rfl)
  constructor
  · intro e
    refine mem_hPart.2 fun P hP k hk α Rs h1 h2 => ?_
    rw [← key P hP (Or.inl e) k hk]
    exact mem_hPart.1 e P hP k hk α Rs h1 h2
  · intro e
    refine mem_hPart.2 fun P hP k hk α Rs h1 h2 => ?_
    rw [key P hP (Or.inr e) k hk]
    exact mem_hPart.1 e P hP k hk α Rs h1 h2
end GlobalTheory.PartDims
