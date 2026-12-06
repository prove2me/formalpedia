-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SaGen.compact_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:03:49.079919+00:00
-- url     : https://prove2.me/submissions/ffdef4e9-9d6c-4159-8dd9-86614d58d813

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a1.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlacesIdempotentMulAbsorbStatement
import Definitions.hex_e9.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialUnitarySupportProductStatement
import Definitions.hex_f7.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSpecialUnitarySupportStatement
import Definitions.hex_a4.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDiagonalTwoPlacesStatement
import Definitions.hex_12.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseVectorPairTwoPlacesStatement
import Definitions.hex_cd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflectionsStatement
import Definitions.hex_36.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionsGenerateSubgroupStatement
import Definitions.hex_f2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalBasisBaseChangeStatement
import Definitions.hex_5c.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousLocalLiftStatement
import Definitions.hex_8e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLiftSpecialSupportStatement
import Definitions.hex_5b.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialSupportOfLocalLiftStatement
import Definitions.hex_7b.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNearStatement
import Definitions.hex_e1.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneAdelicApproxStatement
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearbyStatement
import Definitions.hex_2c.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneApproxPairStatement
import Definitions.hex_1e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorInvolutionInvolutiveStatement
import Definitions.hex_69.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotentStatement
import Definitions.hex_cf.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfFieldStatement
import Definitions.hex_a0.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormOneGeneratedOfSplitIdempotentStatement
import Definitions.hex_54.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicOfSplitIdempotentStatement
import Definitions.hex_9c.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicUnitaryGroupCompactStatement
import Definitions.hex_ba.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneUnitaryClosedStatement
import Definitions.hex_47.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxGenerator
import Theorems.hex_74.hex_45.Thm_GlobalTheory_CompanionTheory_SaGen_lift_mem_supp
import Theorems.hex_d9.hex_11.Thm_GlobalTheory_CompanionTheory_SaGen_exists_of_mem_supp
import Theorems.hex_0c.hex_df.Thm_GlobalTheory_CompanionTheory_SaGen_det_closed
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen
namespace GlobalTheory.CompanionTheory.SaGen
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    {K : Type} [NontriviallyNormedField K] [Algebra F K] (P : PlaceMap F K) (L : HA K σ J →* HA (AF F) σ J)
    (hLc : Continuous L) (hL : IsLift P σ J L) (hc : IsCompact (Set.univ : Set (HA K σ J))) :
    IsCompact (SUSupp σ J (P.inj 1)) := by
  have e : SUSupp σ J (P.inj 1) =
      L '' {x : HA K σ J | ((HA.mat K σ J x).1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)).det = 1} := by
    ext g
    constructor
    · intro hg
      obtain ⟨x, hx, rfl⟩ := exists_of_mem_supp σ hCM J P L hL g hg
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact lift_mem_supp σ hCM J P L hL x hx
  rw [e]
  exact (hc.of_isClosed_subset (det_closed σ hCM J) (Set.subset_univ _)).image hLc
end GlobalTheory.CompanionTheory.SaGen
