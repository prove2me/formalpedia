-- Prove2me | Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateSimilitudeHeckeTranslateGeometric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateSimilitudeHeckeTranslateGeometric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:55:01.141141+00:00
-- url     : https://prove2.me/theorems/31fe992a-ba73-5a8f-9104-1028e985396e
-- title:
--   Exists Tate Similitude Hecke Translate Geometric
-- statement:
--   Definitions and structural lemmas for Exists Tate Similitude Hecke Translate Geometric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTateSimilitudeHeckeTranslateGeometric.lean

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_03.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilCommutatorPairingTorsionGeometricPointStatement
import Definitions.hex_16.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingHeckeTranslateEqZetaStatement
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT.Hecke.TateTransl
section Ev
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {κ : Type} [Field κ] {Q : Type} [Group Q] {act : D.O → Q → Q}
  {e : ℕ → Q → Q → κˣ → Prop} (I : TateIsoO D κ Q act e)
end Ev
end GlobalTheory.UPel.HT.Hecke.TateTransl


