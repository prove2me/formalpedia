-- Prove2me | Definitions.hex_ff.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateTangentCombinationEqProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateTangentCombinationEqProd
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T14:27:26.548863+00:00
-- url     : https://prove2.me/theorems/ff631df6-a28c-54e1-bac3-745f53c51f02
-- title:
--   Translate Tangent Combination Eq Prod
-- statement:
--   Definitions and structural lemmas for Translate Tangent Combination Eq Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateTangentCombinationEqProd.lean

import Definitions.hex_b5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFrameApply
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
attribute [local instance] Over.cartesianMonoidalCategory
open MonoidalCategory CartesianMonoidalCategory MonObj
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LogKSDiv
def precompHom {C : Type*} [Category C] [CartesianMonoidalCategory C] {M P Q : C} [MonObj M] (f : P ⟶ Q) :
    (Q ⟶ M) →* (P ⟶ M) where
  toFun := fun g => f ≫ g
  map_one' := MonObj.comp_one f
  map_mul' := fun g₁ g₂ => MonObj.comp_mul f g₁ g₂
end GlobalTheory.LogKSDiv


