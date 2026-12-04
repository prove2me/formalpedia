-- Prove2me | Definitions.hex_90.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankAbPartTorusPos
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FinrankAbPartTorusPos
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:45:27.793908+00:00
-- url     : https://prove2.me/theorems/90310624-0542-5e03-9282-0d42a423ee4f
-- title:
--   Finrank Ab Part Torus Pos
-- statement:
--   Definitions and structural lemmas for Finrank Ab Part Torus Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FinrankAbPartTorusPos.lean

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Theorems.hex_8e.hex_54.Thm_GlobalTheory_ObjMaps_exists_sab_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.AbPartTorus
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
abbrev torTriple (H : Host E) (K : Type) [Field K] : SAB H (Sp K) :=
  GlobalTheory.Models.Inhab.trivTriple H (splitTorus (Sp K) (𝓞 E)) (GlobalTheory.Diag.isSemiAbelian _ _) (GlobalTheory.Diag.diagAct _ _ _)
def torExt (E : Type) [Field E] [NumberField E] (K : Type) [Field K] : TorusExtension (splitTorus (Sp K) (𝓞 E)) :=
  torusExtOfIso (GlobalTheory.Diag.baseChangeIso (𝟙 (Sp K)) (𝓞 E)) (GlobalTheory.Diag.torusExtension (Sp K) (𝓞 E) (𝟙 (Sp K)))
def abPartTorus (H : Host E) (K : Type) [Field K] : GlobalTheory.CompanionTheory.Ar.AbPart (torTriple H K) (𝟙 (Sp K)) where
  tK := torTriple H K
  m := (GlobalTheory.ObjMaps.exists_sab_id (torTriple H K)).choose
  τ := torExt E K
  tB := GlobalTheory.Models.Inhab.zeroTriple H (Sp K)
  e := Iso.refl _
  e_hom := by
    let := (torExt E K).grpB
    exact ⟨toUnit_unique _ _, toUnit_unique _ _⟩
  act a := toUnit_unique _ _
  pp := ⟨⟨fun _ => 1⟩, ZJ.isGen_one_of_g_eq_one _ (ZJ.div_g_eq_one _ _ (Out.Inh.linComb_triv_g _ _) (fun _ _ => rfl))⟩
attribute [local instance] TorusExtension.addCommGroup
end GlobalTheory.CompanionTheory.Ar.AbPartTorus


