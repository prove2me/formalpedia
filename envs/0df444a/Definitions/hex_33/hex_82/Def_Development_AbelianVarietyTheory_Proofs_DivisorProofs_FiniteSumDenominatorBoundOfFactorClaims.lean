-- Prove2me | Definitions.hex_33.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSumDenominatorBoundOfFactorClaims
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSumDenominatorBoundOfFactorClaims
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:24:54.847785+00:00
-- url     : https://prove2.me/theorems/33827f23-1085-51fe-9978-5f3b378c8695
-- title:
--   Finite Sum Denominator Bound Of Factor Claims
-- statement:
--   Definitions and structural lemmas for Finite Sum Denominator Bound Of Factor Claims, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSumDenominatorBoundOfFactorClaims.lean

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_66.hex_6a.Def_Formalism_PairingDivisors_PairingDivisorProofs_ValAdd
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_c6.hex_fe.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormEqOneOfNotMem
import Definitions.hex_10.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TwistedLatticeNaturality
import Definitions.hex_cc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthogonalSumCoefficientLatticeIsLatticeAndDual
import Definitions.hex_92.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinClAndGamOrd
import Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryConjSplitSupportedFiniteAdelicPoi
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace DenominatorLossAdditivity
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
namespace GlobalTheory.CompanionTheory.FinDen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Val
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Val
section Loss
variable {D : D7} {w : PlL D}
end Loss
section Delta
variable {Γ A K M : Type} [Group Γ] [Group A] [Field K] [AddCommGroup M] [Module K M]
  (ι : Γ →* A) (U : Subgroup A) (ρ : Γ →* Module.End K M)
end Delta
section DeltaG
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
end DeltaG
section Chain
end Chain
section Core
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
end Core
section Sum
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
end Sum
end GlobalTheory.CompanionTheory.FinDen
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
namespace GlobalTheory.CompanionTheory.FinDen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Test
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
end Test
section Comb
variable {D : D7}
end Comb
section Main
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
end Main
end GlobalTheory.CompanionTheory.FinDen
end
end
end DenominatorLossAdditivity
section
open GlobalTheory.SumSize GlobalTheory.RowClaim
end


