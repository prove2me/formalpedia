-- Prove2me | Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
-- name    : Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T13:02:08.524935+00:00
-- url     : https://prove2.me/theorems/eaa4868e-a1ae-55a3-83d5-f01e64ef9fb2
-- title:
--   Not Exists Of Subsingleton
-- statement:
--   Definitions and structural lemmas for Not Exists Of Subsingleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
namespace GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
def noChart (X : Scheme.{0}) : LB X := ⟨PEmpty, fun i => i.elim, fun i => i.elim⟩
section Line
open Geo.Tor
variable (R : Type) [CommRing R] [IsDomain R]
end Line
def unitGen (u : Γ(X, ⊤)ˣ) : LB.Gen (LB.div (Inh.trivLB X) (Inh.trivLB X)) :=
  ⟨fun _ => res le_top u⟩
theorem unitGen_isGen (u : Γ(X, ⊤)ˣ) : (unitGen u).IsGen := by
  intro i j
  change res _ (res _ u) = res _ 1 * (res _ 1)⁻¹ * res _ (res _ u)
  rw [map_one, map_one, inv_one]
  exact (LB.res_res _ _ _).trans ((LB.res_res _ _ _).symm.trans ((_root_.one_mul _).symm.trans
    (congrArg (· * _) (_root_.one_mul 1).symm)))
end GlobalTheory.AbLaw.LbSheafModel


