-- Prove2me | Definitions.hex_29.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_LiftAut
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_LiftAut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:13.868032+00:00
-- url     : https://prove2.me/theorems/29af0bf5-9b26-5a12-b0bf-6525a2e38b66
-- title:
--   Lift Aut
-- statement:
--   Definitions and structural lemmas for Lift Aut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/LiftAut.lean

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_67.hex_f1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapid
import Definitions.hex_68.hex_80.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_TendstoIndMul
import Definitions.hex_63.hex_76.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PolFin
import Definitions.hex_7d.hex_e9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanEvaluationVector
import Definitions.hex_d7.hex_2d.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsL
import Definitions.hex_da.hex_41.Def_Development_AutomorphicArithmetic_AdelicQuotients_WeilRepresentationSmoothVectors
import Definitions.hex_c1.hex_c5.Def_Development_AutomorphicArithmetic_AdelicQuotients_PolynomialDataStableFinitePlace
import Definitions.hex_0f.hex_66.Def_Development_AutomorphicArithmetic_AdelicQuotients_PolynomialDataStableInfinitePlace
import Definitions.hex_74.hex_59.Def_Development_AutomorphicArithmetic_AdelicQuotients_ThetaLiftContinuous
import Definitions.hex_b3.hex_43.Def_Development_AutomorphicArithmetic_AdelicQuotients_ThetaLiftLinear
import Definitions.hex_7d.hex_8e.Def_Development_AutomorphicArithmetic_AdelicQuotients_ThetaLiftEquivariant
import Definitions.hex_14.hex_6d.Def_Development_AutomorphicArithmetic_AdelicQuotients_PolynomialDataFiniteKType
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.PRep Formalism.BasicNotions
namespace UpperTheory.TP
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {X : Spc F E n} {W : Spc F E d}
variable {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
end Gen
section CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n d : ℕ} {X : Spc (maximalRealSubfield E) E n}
  {W : Spc (maximalRealSubfield E) E d} {B : Base (maximalRealSubfield E) E} {M : Model (cj E) X W}
  {χX χW : Chr (maximalRealSubfield E) E} {om : Rep (cj E) X W}
end CM
end UpperTheory.TP
end


