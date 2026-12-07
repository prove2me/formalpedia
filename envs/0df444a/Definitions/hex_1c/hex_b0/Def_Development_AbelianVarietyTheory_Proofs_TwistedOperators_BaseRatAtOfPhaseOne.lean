-- Prove2me | Definitions.hex_1c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseRatAtOfPhaseOne
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseRatAtOfPhaseOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:49:47.702397+00:00
-- url     : https://prove2.me/theorems/1cb08826-d3a7-5200-9b21-50156ecb065d
-- title:
--   Base Rat At Of Phase One
-- statement:
--   Definitions and structural lemmas for Base Rat At Of Phase One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BaseRatAtOfPhaseOne.lean

import Mathlib
import Definitions.hex_e4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicFormsBasisInjective
import Definitions.hex_1e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftsRationalOfRatAt
import Definitions.hex_c6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvaluatesOfUnif
import Definitions.hex_9e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaProjectionIntertwinesLevelLifts
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLevelActionEqInvSmulTranslate
import Definitions.hex_88.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumKeepingLattice
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.IndefR.Arith Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LiftRatObj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
section General
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (ph : Fin D.R.m → ℂ)
end General
section Obj
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
  (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)) (ph : Fin D.R.m → ℂ)
end Obj
end GlobalTheory.LiftRatObj
end


