-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinDisc.Orth.mem_l2_of_discrete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:54:36.530648+00:00
-- url     : https://prove2.me/submissions/ea32c8c9-75d4-468e-8666-54ec866c051f

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_b0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrableSmoothSubmoduleGL
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_db.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRightInvariantStatement
import Definitions.hex_3a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralEqL2InnerStatement
import Definitions.hex_0f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslateIsometryStatement
import Definitions.hex_46.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieSkewAdjointBisStatement
import Definitions.hex_b7.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepresentationUnitaryAverageStatement
import Definitions.hex_d9.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantProjectionStatement
import Definitions.hex_d7.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteDimCompactStableStatement
import Definitions.hex_78.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenCompactSubgroupLeStatement
import Definitions.hex_e3.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalOfNonIsomorphic
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_96.hex_c0.Thm_GlobalTheory_SqIntGL_mem_l2Sub_of_isAutForm
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical InnerProductSpace ComplexConjugate
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.AutomorphicL2Unitary GlobalTheory.SqIntGL
open scoped GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDisc GlobalTheory.CompanionTheory.FinDisc.Orth
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GlobalTheory.CompanionTheory.FinDisc.Orth
theorem _root_.solution (μ : Measure (GA E N)) [μ.IsHaarMeasure] {V : Submodule ℂ (Sm E N)} (hV : IsDiscrete V) {x : Sm E N}
    (hx : x ∈ V) : x ∈ squareIntegrableSmoothSubmoduleGL μ := mem_l2Sub_of_isAutForm μ (hV.aut x hx) (hV.sqInt x hx)
end GlobalTheory.CompanionTheory.FinDisc.Orth
