-- Prove2me | Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
-- name    : CVQKD_Operator_SectorDefect
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:22.440737+00:00
-- url     : https://prove2.me/theorems/621a8a22-14e7-5588-af9c-9378edeef558
-- title:
--   CVQKD definitions for Operator / SectorDefect
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Operator.SectorDefect` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `continuous_sectorVector`, `omittedSectorOperator`, `sectorRankOne`, `sectorVector` (4 declarations in total).
--
--   Mathematically, these definitions belong to the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Operator.SectorDefect` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/SectorDefect.lean#L15-L27

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Data.Finsupp.Encodable

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ENNReal ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

namespace LocalInst_CVQKD_Operator_SectorDefect
scoped instance (n k : ℕ) : ContinuousENorm (pairSector n k →L[ℂ] pairSector n k) := by
  convert! (SeminormedAddGroup.toContinuousENorm (E := (pairSector n k →L[ℂ] pairSector n k))) using 1
end LocalInst_CVQKD_Operator_SectorDefect
open scoped LocalInst_CVQKD_Operator_SectorDefect

/-- The actual normalized projected vector, as an element of the actual finite pair span. -/
def sectorVector (n k : ℕ) (A : ParameterMatrix) : pairSector n k :=
  ⟨normalizedSector n k A, normalizedSector_mem_pairSector n k A⟩

def sectorRankOne (n k : ℕ) (A : ParameterMatrix) : pairSector n k →L[ℂ] pairSector n k :=
  InnerProductSpace.rankOne ℂ (sectorVector n k A) (sectorVector n k A)

/-- Only the finite projected vectors are integrated over the omitted infinite-measure branch. -/
def omittedSectorOperator (n k : ℕ) (η : ℝ) : pairSector n k →L[ℂ] pairSector n k :=
  ∫ A in (truncatedDomain η)ᶜ, sectorRankOne n k A ∂manuscriptMeasure n

theorem continuous_sectorVector (n k : ℕ) : Continuous (sectorVector n k) :=
  (continuous_normalizedSector n k).subtype_mk _

end CVQKD.Operator


