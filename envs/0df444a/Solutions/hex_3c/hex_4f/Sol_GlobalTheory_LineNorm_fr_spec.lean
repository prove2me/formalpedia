-- Prove2me | solution 1 for GlobalTheory.LineNorm.fr_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:03:04.875018+00:00
-- url     : https://prove2.me/submissions/ec1831f0-11f2-4cd2-91cb-4d5e5589d55e

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_b9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelAddStatement
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNegStatement
import Definitions.hex_4f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelZeroLogConstantStatement
import Definitions.hex_e9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMaxStatement
import Definitions.hex_b4.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjectiveStatement
import Definitions.hex_ba.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentSectionsOnNormalModelStatement
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_f6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameComposeRingHomBaseChangeStatement
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk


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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.LineNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (C : FlagCpt Z e)
omit [NumberField F]
namespace GlobalTheory.LineNorm
theorem _root_.solution (y : C.Y.X) : (fr C y).Tri (algebraMap (C.Y.X.presheaf.stalk y) C.Y.X.functionField) C.f0 (dg C y) ∧
    ∀ τ i, (C.gr τ i).IsEqn y (dg C y τ i) := (C.gr_spec y).choose_spec.choose_spec.choose_spec
end GlobalTheory.LineNorm
