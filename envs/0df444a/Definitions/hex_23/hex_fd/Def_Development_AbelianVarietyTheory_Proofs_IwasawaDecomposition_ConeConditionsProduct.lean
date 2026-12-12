-- Prove2me | Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsProduct
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeConditionsProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:27:56.753019+00:00
-- url     : https://prove2.me/theorems/23fdefcc-c0e9-55d5-a6e1-3a2e8ea86ff3
-- title:
--   Cone Conditions Product
-- statement:
--   Definitions and structural lemmas for Cone Conditions Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeConditionsProduct.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_5a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedCompatibleMapStatement
import Definitions.hex_4b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SabMapExtendsDenseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


