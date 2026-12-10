-- Prove2me | Definitions.hex_db.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylInvariantPairing
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylInvariantPairing
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T09:54:05.123433+00:00
-- url     : https://prove2.me/theorems/dbc29370-177a-5ec9-a1e6-ffed21af0eaf
-- title:
--   Dual Weyl Invariant Pairing
-- statement:
--   Definitions and structural lemmas for Dual Weyl Invariant Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DualWeylInvariantPairing.lean

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_60.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomia
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
noncomputable section
namespace GlobalTheory.FischerInvariance
open MvPolynomial GlobalTheory.DefLift.BilFischer
end GlobalTheory.FischerInvariance
end


