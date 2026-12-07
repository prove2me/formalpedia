-- Prove2me | Definitions.hex_d3.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalue
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantBlockEigenvalue
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:32.340488+00:00
-- url     : https://prove2.me/theorems/d3faca53-3647-5d7a-9e5b-d65f942bb248
-- title:
--   Quantum Determinant Block Eigenvalue
-- statement:
--   Definitions and structural lemmas for Quantum Determinant Block Eigenvalue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/QuantumDeterminantBlockEigenvalue.lean

import Mathlib
import Definitions.hex_61.hex_c2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HasCharSub
import Definitions.hex_f3.hex_5f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantAntiHomomorphismStatement
import Definitions.hex_1e.hex_d9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CommutingLocallyNilpotentCommonKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.RgTransport
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
end GlobalTheory.CompanionTheory.RgTransport


