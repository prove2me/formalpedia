-- Prove2me | Definitions.hex_cc.hex_15.Def_Development_AutomorphicArithmetic_DivisorFrames_TorsionLabelsOnSeparatedModel
-- name    : Development_AutomorphicArithmetic_DivisorFrames_TorsionLabelsOnSeparatedModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:38.042728+00:00
-- url     : https://prove2.me/theorems/cc15564c-d6f6-5556-a577-8e73489eb7d5
-- title:
--   Torsion Labels On Separated Model
-- statement:
--   Definitions and structural lemmas for Torsion Labels On Separated Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/TorsionLabelsOnSeparatedModel.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_eb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointExtensionSplit
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocallyOfFiniteTypeKer
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPoint
import Definitions.hex_ec.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionSectionPullbackStatement
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
namespace UpperTheory.SpecLab
open GlobalTheory.HTMap GlobalTheory.HtChar GlobalTheory.HtGen CategoryTheory.Limits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
section Lab
variable {O : Type} [CommRing O] {β : O →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {K : Type} [Field K]
  {y : Sp K ⟶ Xo.XF c} {q : ℕ} {lb : Dw.La → (Over.mk y ⟶ Z.oF.t.G)} {ζ : Kˣ}
noncomputable def labHom (h : IsLabel Z y q lb ζ) : Multiplicative Dw.La →* (Over.mk y ⟶ Z.oF.t.G) :=
  MonoidHom.mk' (fun a => lb a.toAdd) fun a b => h.2.1 _ _
end Lab
section Ext
variable {O : Type} [CommRing O] {β : O →+* c.F} (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β)
end Ext
end UpperTheory.SpecLab


