-- Prove2me | Definitions.hex_e3.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoAbelianSchemeDVROfGenericIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoAbelianSchemeDVROfGenericIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:15:00.888595+00:00
-- url     : https://prove2.me/theorems/e3f9bbd6-fddd-58ca-9d15-6c77658d6f7c
-- title:
--   Line Bundle Iso Abelian Scheme DVROf Generic Iso Statement
-- statement:
--   Definitions and structural lemmas for Line Bundle Iso Abelian Scheme DVROf Generic Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoAbelianSchemeDVROfGenericIsoStatement.lean

import Mathlib
import Definitions.hex_48.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoAbelianSchemeDVROfGenericIso
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj


