-- Prove2me | Definitions.hex_18.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelAfterFiniteExtensionBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLevelAfterFiniteExtensionBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:35:54.829242+00:00
-- url     : https://prove2.me/theorems/18ffbd60-db8a-53e7-a87f-d6ed014c5eba
-- title:
--   Exists Symplectic Level After Finite Extension Base
-- statement:
--   Definitions and structural lemmas for Exists Symplectic Level After Finite Extension Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLevelAfterFiniteExtensionBase.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelAfterExt
import Definitions.hex_2d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinExtIntegralClosure
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_bc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemGenusOne
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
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
namespace GlobalTheory.MumLevel
end GlobalTheory.MumLevel
namespace GlobalTheory.MumLevel
def half (g : ℕ) (i : Fin (2 * g)) : Fin g ⊕ Fin g :=
  if h : (i : ℕ) < g then .inl ⟨i, h⟩ else .inr ⟨(i : ℕ) - g, by omega⟩
end GlobalTheory.MumLevel
namespace GlobalTheory.MumLevel
end GlobalTheory.MumLevel
namespace GlobalTheory.MumLevel
end GlobalTheory.MumLevel


