-- Prove2me | Definitions.hex_6d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardTwistHomDualIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardTwistHomDualIso
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T18:50:00.153818+00:00
-- url     : https://prove2.me/theorems/6de92230-9029-5d5a-8b4e-966c5af3b454
-- title:
--   Pushforward Twist Hom Dual Iso
-- statement:
--   Definitions and structural lemmas for Pushforward Twist Hom Dual Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PushforwardTwistHomDualIso.lean

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistHomModuleIsoStatement
import Definitions.hex_5b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardHomAdjunctionIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ProjFml
def homIsoLeft {X : Scheme.{0}} {F F' : X.Modules} (e : F ≅ F') (G : X.Modules) :
    homMod F G ≅ homMod F' G where
  hom := homMap e.inv (𝟙 G)
  inv := homMap e.hom (𝟙 G)
  hom_inv_id := by
    ext V φ : 3
    refine hom_ext fun W h s => ?_
    change homApp φ h ((e.hom ≫ e.inv).app W s) = _
    rw [e.hom_inv_id]; rfl
  inv_hom_id := by
    ext V φ : 3
    refine hom_ext fun W h s => ?_
    change homApp φ h ((e.inv ≫ e.hom).app W s) = _
    rw [e.inv_hom_id]; rfl
end GlobalTheory.ProjFml


