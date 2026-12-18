-- Prove2me | Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeReadBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeReadBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T06:36:55.684481+00:00
-- url     : https://prove2.me/theorems/33fa55f2-a6c9-5a32-ab3c-c20129cefe7a
-- title:
--   Lie Lattice Read Bound
-- statement:
--   Definitions and structural lemmas for Lie Lattice Read Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeReadBound.lean

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_6a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCoordLat
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegers
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierLogHeightFormula
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisIntegralChangeStatement
import Definitions.hex_d9.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegEqSumLineHeightsStatement
import Definitions.hex_83.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFlagRankSaturatedStatement
import Definitions.hex_ad.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealFgNeBotStatement
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointTangentBaseChangeStatement
import Definitions.hex_70.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeFlagPointLiftStatement
import Definitions.hex_7f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationEigenframePointStatement
import Definitions.hex_9f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCompactificationBaseChangeStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointLocalHeightPrime
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaExtensionEmbeddingsStatement
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSupNormLocalRescaleStatement
import Definitions.hex_dd.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBelowPointDecompositionStatement
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramGradedSquareOrthogonalStatement
import Definitions.hex_db.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedIdealNormSuccessiveMinimumStatement
import Definitions.hex_4f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaFractionalIdealStatement
import Definitions.hex_49.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisUltrametricNormStatement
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
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.LieMet
namespace GlobalTheory.LieSmooth
section Glue
open MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
end Glue
section Core
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
end Core
section Main
open MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  (K : Type) [Field K] [NumberField K] {n : ℕ} (e : Fin n ≃ Letter Dw)
variable {D : D7} (O : Setup D)
end Main
section Final
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
end Final
end GlobalTheory.LieSmooth
end


