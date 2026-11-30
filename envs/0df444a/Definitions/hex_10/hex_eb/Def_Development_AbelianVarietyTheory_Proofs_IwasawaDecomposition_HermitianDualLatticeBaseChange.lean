-- Prove2me | Definitions.hex_10.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianDualLatticeBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianDualLatticeBaseChange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:47:35.918873+00:00
-- url     : https://prove2.me/theorems/10eb6aad-059d-4deb-8d78-eb3f4c8ada0a
-- title:
--   Hermitian Dual Lattice Base Change
-- statement:
--   Definitions and structural lemmas for Hermitian Dual Lattice Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianDualLatticeBaseChange.lean

import Mathlib
import Definitions.hex_29.hex_47.Def_Formalism_QuotientMetricDivisors_Statement
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.Mem.DualBC
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end GlobalTheory.Mem.DualBC
end


