-- Prove2me | Definitions.hex_6f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConclOfDownIntertwines
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConclOfDownIntertwines
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:14:37.220896+00:00
-- url     : https://prove2.me/theorems/6fb34adb-6b56-546a-b9eb-a53d95f781db
-- title:
--   Concl Of Down Intertwines
-- statement:
--   Definitions and structural lemmas for Concl Of Down Intertwines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConclOfDownIntertwines.lean

import Mathlib
import Definitions.hex_b8.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KappaLambdaEmbedding
import Definitions.hex_9f.hex_94.Def_Formalism_ThetaLiftIndependence_FinalThetaLiftAMFKIndep
import Definitions.hex_18.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_RowsOfLevel
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_24.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormGoodRowsFiniteGroupActionStatement
import Definitions.hex_28.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftTwistsByLevelCharacter
import Definitions.hex_0d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainCompositeLiftIntertwinesFiniteGroupActionsStatement
import Definitions.hex_de.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonAdjointHeckeOperatorEqDualLabel
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOnMemGoodPart
import Definitions.hex_83.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceOffLevelSetProperties
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.KappaLambdaEmbedding
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.KappaLevels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Abstract
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
end Abstract
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
def DownIntertwines (t : T) : Prop :=
  ∀ g κ, IsLevelLift D.sp.X' R.βX (R.datXt t) (R.eG g) κ → ∀ y y' : (R.HX t).H,
    (∀ h, (R.HX t).e y' h = (levChi _ R.βX (flagL (R.datXt t)) κ)⁻¹ • (R.HX t).e y (h * (finHom _).rangeRestrict κ)) →
      R.Th t y' = R.gE g (R.Th t y)
def UpKeepsLevel (t : T) : Prop :=
  ∀ P, ∀ x ∈ rowsAt R P, LinearMap.adjoint (R.Th t) x ∈ goodAt R t P
variable {R F}
def SchurOnChain : Prop :=
  ∀ (D : D7) (θ : Datum.InfFam D) (j : ℕ), j < D.R.m → ∀ (M : DSModel (Yc D j) (parB (Ptw D) (min j D.R.m)))
    (β : GL (Fin (Yc D j).rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ (Yc D j).rank) (μ : Measure (GA D (Yc D j))) (𝓕 : Set (GA D (Yc D j))),
    SchurMult θ M (levS _ β L) (levChi _ β L) μ 𝓕
end GlobalTheory.KappaLevels
end


