-- Prove2me | solution 1 for P2M_GlobalTheory_Mean4O_Cover_regAt___c99f364cd59c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:04:16.175209+00:00
-- url     : https://prove2.me/submissions/a16c5de0-08e5-4b75-9b79-ef95cee39b44

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomShInvOfGIso
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEqStatement
import Definitions.hex_a0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNegStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_74.hex_40.Thm_GlobalTheory_T_cover_function_field_map_eq
import Theorems.hex_78.hex_6c.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_fnOf
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.Cover
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)
namespace GlobalTheory.Mean4O.Cover
theorem _root_.solution {x : V.G} {f : Y.Fn} (h : RegAt (V.π x) f) : RegAt x (V.φ f) := by
  obtain ⟨hη, e⟩ := GlobalTheory.T.cover_function_field_map_eq V
  rw [e]
  obtain ⟨U, hx, s, rfl⟩ := h.exists_fnOf
  have hy : x ∈ V.π ⁻¹ᵁ U := hx
  rw [SmallSec.fnMap_fnOf V.π hη _ (gen_mem hy)]
  exact regAt_fnOf hy _ _
end GlobalTheory.Mean4O.Cover
