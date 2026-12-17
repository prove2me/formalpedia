-- Prove2me | Definitions.hex_60.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateSimilitudeGeometricPointsOfGenericDvr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateSimilitudeGeometricPointsOfGenericDvr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:02:52.277466+00:00
-- url     : https://prove2.me/theorems/60679188-062d-58ad-80a3-ca86972615bb
-- title:
--   Tate Similitude Geometric Points Of Generic Dvr
-- statement:
--   Definitions and structural lemmas for Tate Similitude Geometric Points Of Generic Dvr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateSimilitudeGeometricPointsOfGenericDvr.lean

import Mathlib
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_df.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricPointDvrFactorsValuationSubringClosureStatement
import Definitions.hex_f4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReductionPointsAbelianSchemeValuationRingStatement
import Definitions.hex_66.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingRootOfUnityLiftReduce
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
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
open GlobalTheory.UPel.HT
namespace GlobalTheory.HTGeomExt
variable {p : ℕ} [Fact p.Prime] {D : Datum p}
end GlobalTheory.HTGeomExt
namespace GlobalTheory.HTGeomExt
end GlobalTheory.HTGeomExt


