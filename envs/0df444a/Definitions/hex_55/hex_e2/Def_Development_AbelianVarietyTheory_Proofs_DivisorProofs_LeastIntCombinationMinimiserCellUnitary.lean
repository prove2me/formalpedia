-- Prove2me | Definitions.hex_55.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeastIntCombinationMinimiserCellUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeastIntCombinationMinimiserCellUnitary
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T22:56:15.789535+00:00
-- url     : https://prove2.me/theorems/55e298da-c484-55b3-ae0e-c4b8c94101e6
-- title:
--   Least Int Combination Minimiser Cell Unitary
-- statement:
--   Definitions and structural lemmas for Least Int Combination Minimiser Cell Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeastIntCombinationMinimiserCellUnitary.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_43.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinitelyManyIsoClassesProjectiveNumberField
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingOfIntegersProjectiveModuleIntFinrank
import Definitions.hex_d4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormSymmBilinEqSumLiftsOddStatement
import Definitions.hex_03.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteConesPolarizedFanLevelStructureStatement
import Definitions.hex_f6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvFunEqMinIntLinearFormsOnConesStatement
import Definitions.hex_38.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsBalancedFormsUptoAutStatement
import Definitions.hex_e2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportClassMinimisersAlongLinearEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
namespace GlobalTheory.UPoinc.FinTypes
end GlobalTheory.UPoinc.FinTypes


