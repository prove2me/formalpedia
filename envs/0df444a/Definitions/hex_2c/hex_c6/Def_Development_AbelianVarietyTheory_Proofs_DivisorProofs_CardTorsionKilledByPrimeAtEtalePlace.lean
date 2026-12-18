-- Prove2me | Definitions.hex_2c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionKilledByPrimeAtEtalePlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionKilledByPrimeAtEtalePlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T04:22:16.911173+00:00
-- url     : https://prove2.me/theorems/2cc6c802-fd35-530f-815b-f6064f55f834
-- title:
--   Card Torsion Killed By Prime At Etale Place
-- statement:
--   Definitions and structural lemmas for Card Torsion Killed By Prime At Etale Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardTorsionKilledByPrimeAtEtalePlace.lean

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosedStatement
import Definitions.hex_73.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureOnTorsion
import Definitions.hex_5f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTangentInjectiveAwayFromEtalePlaceStatement
import Definitions.hex_33.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeCardKernelEqNormPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
noncomputable section
namespace GlobalTheory.UPel.HT.EtLev.GeoCard
end GlobalTheory.UPel.HT.EtLev.GeoCard


