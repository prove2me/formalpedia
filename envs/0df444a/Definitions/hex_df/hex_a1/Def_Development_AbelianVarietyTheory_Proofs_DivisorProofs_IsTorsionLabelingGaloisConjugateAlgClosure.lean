-- Prove2me | Definitions.hex_df.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionLabelingGaloisConjugateAlgClosure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionLabelingGaloisConjugateAlgClosure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:01:57.462849+00:00
-- url     : https://prove2.me/theorems/dfa13655-9d85-516b-bbcc-8b32d6b58b3d
-- title:
--   Is Torsion Labeling Galois Conjugate Alg Closure
-- statement:
--   Definitions and structural lemmas for Is Torsion Labeling Galois Conjugate Alg Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorsionLabelingGaloisConjugateAlgClosure.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
import Definitions.hex_a7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabTors
import Definitions.hex_34.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointsAlgClosureFractionRingBijective
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInTraceArc
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_24.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LevelConditionOfOneAlgClosedField
import Definitions.hex_7f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsFinExt
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_59.hex_0a.Thm_GlobalTheory_DiscEval_IsDiscPoint_comp_algebraMap
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0e.hex_25.Thm_GlobalTheory_ZH_LabelKernel_spMap_jFK
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp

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
namespace GlobalTheory.Mum.GalConjLabels
variable {R : Type} [CommRing R] [IsDomain R]
theorem spMap_jFK (f : Kb R →ₐ[FractionRing R] Kb R) :
    spMap f.toRingHom ≫ jFK (R := R) (Kb R) = jFK (R := R) (Kb R) := by
  rw [spMap, jFK, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun g => Spec.map (CommRingCat.ofHom g)) f.comp_algebraMap
def tauHom (f : Kb R →ₐ[FractionRing R] Kb R) : TFK (R := R) (Kb R) ⟶ TFK (R := R) (Kb R) :=
  Over.homMk (spMap f.toRingHom) (spMap_jFK f)
end GlobalTheory.Mum.GalConjLabels
namespace GlobalTheory.Mum
end GlobalTheory.Mum


