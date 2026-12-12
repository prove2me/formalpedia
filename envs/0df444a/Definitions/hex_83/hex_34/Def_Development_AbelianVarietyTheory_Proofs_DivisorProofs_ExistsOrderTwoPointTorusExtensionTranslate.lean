-- Prove2me | Definitions.hex_83.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoPointTorusExtensionTranslate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoPointTorusExtensionTranslate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:11:45.827571+00:00
-- url     : https://prove2.me/theorems/833442c9-b74c-50f6-ba16-ab5433c5b985
-- title:
--   Exists Order Two Point Torus Extension Translate
-- statement:
--   Definitions and structural lemmas for Exists Order Two Point Torus Extension Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderTwoPointTorusExtensionTranslate.lean

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoNormalisedRespectsLaws
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_ec.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpOfVal
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_b7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdTw
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.MumCmp.Point
open GlobalTheory.LamBiext GlobalTheory.LamRigid GlobalTheory.PolDeg
variable {R : Type} [CommRing R] [IsDomain R]
variable {D₀ D : DegPre R} {β : D₀.P.A ⟶ D.P.A} {b : 𝟙_ (Over (Sp R)) ⟶ D.P.A} [IsMonHom β]
def sv (xe : D₀.X ≃+ D.X) (w : LB.Iso D₀.P.L (LB.LinComb D.P.L (twφ D₀ D β b) twε)) (χ : D₀.X) (z : (TK R).left)
    (J : ((TK R).left ⟶ D.P.A.left) → D.P.L.ι) (J' : ((TK R).left ⟶ D₀.P.A.left) → D₀.P.L.ι) :
    ((TK R).left.presheaf.stalk z)ˣ :=
  (wv w (toUnit (TK R) ≫ D₀.c χ).left z J J')⁻¹ * val (D₀.psi χ) (𝟙 _) z J' * (val (D.psi (xe χ)) (𝟙 _) z J)⁻¹
section Laws
variable {xe : D₀.X ≃+ D.X} {w : LB.Iso D₀.P.L (LB.LinComb D.P.L (twφ D₀ D β b) twε)}
  {z : (TK R).left} {J : ((TK R).left ⟶ D.P.A.left) → D.P.L.ι} {J' : ((TK R).left ⟶ D₀.P.A.left) → D₀.P.L.ι}
end Laws
end GlobalTheory.MumCmp.Point


