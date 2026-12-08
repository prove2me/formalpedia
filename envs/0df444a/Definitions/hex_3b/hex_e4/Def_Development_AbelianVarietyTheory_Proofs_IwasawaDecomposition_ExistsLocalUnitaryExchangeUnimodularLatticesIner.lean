-- Prove2me | Definitions.hex_3b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalUnitaryExchangeUnimodularLatticesIner
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalUnitaryExchangeUnimodularLatticesIner
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T06:54:35.819198+00:00
-- url     : https://prove2.me/theorems/3be44ea7-1087-5fdc-b0e4-9f8f0185c231
-- title:
--   Exists Local Unitary Exchange Unimodular Lattices Iner
-- statement:
--   Definitions and structural lemmas for Exists Local Unitary Exchange Unimodular Lattices Iner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalUnitaryExchangeUnimodularLatticesIner.lean

import Mathlib
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_85.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PatchAtSelf
import Definitions.hex_f0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartanExchangeUnimodularInertPrimeStatement
import Definitions.hex_d5.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmodulePatchAtPrimeIsLatticeLocPStatement
import Definitions.hex_5b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SameAtOfLocalizationEqStatement
import Definitions.hex_1b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationHermitianDualEqStatement
import Definitions.hex_0b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimePowSmulLeOfLocalizationsEqAwayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Formalism.L2.Col GlobalTheory.InertExchange
open Classical
namespace GlobalTheory.InertExchange
end GlobalTheory.InertExchange


