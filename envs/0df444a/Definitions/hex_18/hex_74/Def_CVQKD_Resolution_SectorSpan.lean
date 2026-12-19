-- Prove2me | Definitions.hex_18.hex_74.Def_CVQKD_Resolution_SectorSpan
-- name    : CVQKD_Resolution_SectorSpan
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:44.812066+00:00
-- url     : https://prove2.me/theorems/18745987-e9f5-575c-a43c-9faaf43d51d1
-- title:
--   CVQKD definitions for Resolution / SectorSpan
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.SectorSpan` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `sectorAmplitudePolynomial` (1 declaration in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.SectorSpan` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/SectorSpan.lean#L27-L32

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Algebra.MvPolynomial.Funext

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder CVQKD.Resolution
open MvPolynomial
namespace CVQKD.Resolution
open CVQKD.Fock

def sectorAmplitudePolynomial (n k : ℕ) (u : PhysicalSpace n) :
    MvPolynomial (Fin 2 × Fin 2) ℂ :=
  ∑ m ∈ Finset.piAntidiag Finset.univ k,
    monomial (Finsupp.equivFunOnFinite.symm m)
      ((k.factorial : ℂ)⁻¹ * (Nat.multinomial Finset.univ m : ℂ) *
        inner ℂ u (pairMonomial n m))

end CVQKD.Resolution


