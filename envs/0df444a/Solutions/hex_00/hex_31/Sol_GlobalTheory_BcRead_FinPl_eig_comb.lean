-- Prove2me | solution 1 for GlobalTheory.BcRead.FinPl.eig_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:40:25.246726+00:00
-- url     : https://prove2.me/submissions/cb721c89-318b-42a3-8d08-83776b0c01d0

import Mathlib
import Definitions.hex_d2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseIff
import Definitions.hex_c5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseAt
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_64.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameComposeRingHomBaseChange
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagLocallyAdaptedAffineFrame
import Definitions.hex_53.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagModelCarriesSameFlagsSpecialiseValuationRing
import Definitions.hex_c5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrNormOfTri
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_b7.hex_20.Thm_GlobalTheory_FlagEmb_comb_tan
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_4e.hex_9c.Thm_GlobalTheory_FrameTangent_isCombAtG_iff
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_b1.hex_99.Thm_GlobalTheory_HTMap_comb_tan
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_0c.hex_27.Thm_GlobalTheory_LineNorm_Chart_comb_tan
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BcRead GlobalTheory.BcRead.FinPl
open GlobalTheory.ShFam.Pad.Guard
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.BcRead.FinPl
theorem _root_.solution {K : Type} [CommRing K] {φ : c.F →+* K} {x : Sp K ⟶ Z.X} {τ : E →+* ℂ} {m : ℕ}
    {u : Fin m → (Sp (DualNumber K) ⟶ Z.t.G.left)} (hu : ∀ k, IsEigTan Z φ x τ (u k)) {cf : Fin m → K}
    {w : Sp (DualNumber K) ⟶ Z.t.G.left} (h : IsCombAtG Z.t x u cf w) : IsEigTan Z φ x τ w := by
  refine ⟨comb_tan (fun k => (hu k).1) h, fun a => ?_⟩
  have := Z.t.act.hom a
  rw [← (isCombAtG_iff Z.t _ (fun j => ovT (hu j).1) cf w).1 h]
  exact congrArg (fun q => q.left) (combT_eig _ (fun j => ovT (hu j).1) (Z.t.act.act a) _
    (fun j => Over.OverMorphism.ext ((hu j).2 a)) cf)
end GlobalTheory.BcRead.FinPl
