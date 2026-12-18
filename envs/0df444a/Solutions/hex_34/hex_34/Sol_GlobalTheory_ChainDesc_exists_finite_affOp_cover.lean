-- Prove2me | solution 1 for GlobalTheory.ChainDesc.exists_finite_affOp_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T02:14:07.512484+00:00
-- url     : https://prove2.me/submissions/e2ddd929-6bfa-465f-8fc3-0f7203bfb30a

import Mathlib
import Definitions.hex_75.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdInjective
import Definitions.hex_d6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFamilyFiniteLocallyFreeStatement
import Definitions.hex_e2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeNonzeroInFunctionField
import Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueRootOfPStatement
import Definitions.hex_17.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuasicoherentStatement
import Definitions.hex_a8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueLieDifferentialsStatement
import Definitions.hex_33.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverAdditiveStatement
import Definitions.hex_a1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverFreeModuleStatement
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverExactStatement
import Definitions.hex_e0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverQuotientStatement
import Definitions.hex_0e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueQuotientModuleStatement
import Definitions.hex_83.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPUniqueStatement
import Definitions.hex_77.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueBelowLengthStatement
import Definitions.hex_be.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalChainsGlueCharPFibreStatement
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointFactorsAffineCoverStatement
import Definitions.hex_6b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverUniqueStatement
import Definitions.hex_bd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChainCoverCompatStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleSectionsFiniteProjectiveStatement
import Definitions.hex_80.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainFiniteRelationsAffineOpenStatement
import Definitions.hex_72.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanBoundedDenominatorsStatement
import Definitions.hex_55.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverCompatStatement
import Definitions.hex_45.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActionGeneratedAdditiveStatement
import Definitions.hex_6b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainQuasicoherentCoverUniqueStatement
import Definitions.hex_25.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsNormalModelVectorBundle
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_63.hex_f9.Thm_GlobalTheory_IsAffineQuotient_isProper
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_d6.hex_fc.Thm_GlobalTheory_Retract_isProper
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain mv baseOf Qt IsFrobLin)
open GlobalTheory.ChainPts.PullHT (pullA)
open GlobalTheory.PerfdLat (piMap)
open scoped TensorProduct Pointwise
open GlobalTheory.ChainPts
open GlobalTheory.ChainDesc
open GlobalTheory GlobalTheory.ChainDesc
namespace GlobalTheory.ChainDesc
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (B : Vert.Model O) :
    (∃ (I : Type) (_ : Finite I) (U : I → AffOp B.X), ∀ z : B.X, ∃ i, z ∈ (U i).1) ∧
      ∀ U U' : AffOp B.X, IsAffineOpen (U.1 ⊓ U'.1) ∧ Nonempty ↥(U.1 ⊓ U'.1) := by
  haveI := B.isProper
  haveI : CompactSpace B.X := QuasiCompact.compactSpace_of_compactSpace B.str
  haveI : B.X.IsSeparated := ⟨by rw [← terminal.comp_from B.str]; infer_instance⟩
  refine ⟨?_, fun U U' => ⟨U.2.1.inf U'.2.1, ?_⟩⟩
  · obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : AffOp B.X => (U.1 : Set B.X)) (fun U => U.1.isOpen)
      fun z _ => by
        obtain ⟨U, hU, hy, -⟩ := QCoh.exists_affine_mem_le (U := ⊤) z trivial
        exact Set.mem_iUnion.2 ⟨⟨U, hU, ⟨⟨_, hy⟩⟩⟩, hy⟩
    refine ⟨t, inferInstance, fun i => i.1, fun z => ?_⟩
    obtain ⟨U, hU, hz⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ z))
    exact ⟨⟨U, hU⟩, hz⟩
  · obtain ⟨x⟩ := U.2.2
    obtain ⟨y⟩ := U'.2.2
    obtain ⟨z, hz⟩ := nonempty_preirreducible_inter U.1.isOpen U'.1.isOpen ⟨_, x.2⟩ ⟨_, y.2⟩
    exact ⟨⟨z, hz⟩⟩
end GlobalTheory.ChainDesc
