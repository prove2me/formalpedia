-- Prove2me | Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
-- name    : CVQKD_Components_OneCopyConditionalSpectrum
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:42.674765+00:00
-- url     : https://prove2.me/theorems/1a30aa3a-5021-56aa-9d3f-05ea4457ab73
-- title:
--   CVQKD definitions for Components / OneCopyConditionalSpectrum
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OneCopyConditionalSpectrum` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The actual Bob-conditioned one-copy Eve spectrum, transferred through the countable columns of the actual normalized pure AE vector. Zero-weight columns are removed before normalization. No equality of full kernel multiplicities or unitary equivalence of the Alice and Eve spaces is asserted. Specifically, it provides `oneCopyEveColumn` (1 declaration in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OneCopyConditionalSpectrum` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyConditionalSpectrum.lean#L15-L17

import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The actual Bob-conditioned one-copy Eve spectrum, transferred through the
countable columns of the actual normalized pure AE vector. Zero-weight columns
are removed before normalization. No equality of full kernel multiplicities
or unitary equivalence of the Alice and Eve spaces is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

def oneCopyEveColumn (Λ : ParameterMatrix) (y : Outcome 1) (k : ℕ) : CanonicalCopy 1 :=
  eveBra (displacement (conditionalDisplacement Λ y) (oneModeBasis k))
    (normalizedOneCopyBobVector Λ y)

end CVQKD.Components


