-- Prove2me | solution 1 for GlobalTheory.T.exists_reduction_polarization_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:17:44.709487+00:00
-- url     : https://prove2.me/submissions/079b2401-138e-4286-97c9-d143ccd31d0e

import Mathlib
import Definitions.hex_d2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReductionPolarizationPart
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiabelianExtensionDvr
import Definitions.hex_b2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReductionPolarizationPartStatement
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_a8.hex_76.Thm_GlobalTheory_CurveRootGeometry_polPart_closedFibre
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (W : Formalism.L2.Pj.CDVR) (t : SAB H (Sp W.V)) (P : PELUnif (IsLocalRing.maximalIdeal W.V) t), ∃ (G₀ : Over (Sp (IsLocalRing.ResidueField W.V))) (_ : GrpObj G₀) (i₀ : OAct (𝓞 E) G₀) (φ₀ : G₀.left ⟶ t.G.left), IsActPull i₀ t.act (spMap (IsLocalRing.residue W.V)) φ₀ ∧ PolPart (H.bar : 𝓞 E →+* 𝓞 E) i₀ := by
  first | exact @GlobalTheory.CurveRootGeometry.polPart_closedFibre | exact GlobalTheory.CurveRootGeometry.polPart_closedFibre | (intros; apply GlobalTheory.CurveRootGeometry.polPart_closedFibre <;> assumption)
end _root_.GlobalTheory.T
