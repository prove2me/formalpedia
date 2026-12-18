-- Prove2me | Definitions.hex_2f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TauEmbNeConjEmb
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TauEmbNeConjEmb
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T06:24:17.809953+00:00
-- url     : https://prove2.me/theorems/2f2cf1c3-8785-577b-a6ff-4baa207a971b
-- title:
--   Tau Emb Ne Conj Emb
-- statement:
--   Definitions and structural lemmas for Tau Emb Ne Conj Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TauEmbNeConjEmb.lean

import Mathlib
import Definitions.hex_49.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EvlTrueIncTInjective
import Definitions.hex_c4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroup
import Definitions.hex_52.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_FormalGroupLaws
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomAppHomOfRestrictImage
import Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRayQuotient
import Definitions.hex_c7.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompMapNsmul
import Definitions.hex_9e.hex_0d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PartialDerivativeExponent
import Definitions.hex_a2.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_KillAdd
import Definitions.hex_77.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoxSumSections
import Definitions.hex_ec.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ChartSer
import Definitions.hex_98.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EqZeroOrSingleOfDegreeLeOne
import Definitions.hex_0f.hex_72.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpOfPf
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_f6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FaceDerivSymmetricCocycle
import Definitions.hex_82.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RigidFrameSymmetricRatioSeries
import Definitions.hex_a0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaScaledThreeValue
import Definitions.hex_31.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RigidFrameExponentialFourth
import Definitions.hex_23.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionPullbackThetaValue
import Definitions.hex_ef.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProperAfterLocalizationStatement
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValidGaugeImpliesValid
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
namespace GlobalTheory.LocM.EvTrue
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.RayEv
open Formalism.MainNotions.DIV.Cons (SCF intO)
section General
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {p : ℕ} {C : SCF p}
  {P : PointsOfFlagModel.PtC Y C} {A : DatAt Y P} {T : Type} [Fintype T] [DecidableEq T] {emb : T × Bool → E →+* ℂ}
end General
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
end GlobalTheory.LocM.EvTrue


