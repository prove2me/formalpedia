-- Prove2me | Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
-- name    : CVQKD_Energy_Definitions
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:27:49.127986+00:00
-- url     : https://prove2.me/theorems/eacf87f1-8bc1-5e06-84df-7554c27e4120
-- title:
--   CVQKD definitions for Energy / Definitions
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Energy.Definitions` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Literal definitions for the whole-block energy milestone. These definitions assert no spectral identity or output approximation. The old optical vectors, physical photon projectors, accepted density and component data are unchanged. Specifically, it provides `photonTruncate` (1 declaration in total).
--
--   Mathematically, these definitions belong to the energy-test bounds and moment controls for continuous-variable optical signals layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Energy.Definitions` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Energy/Definitions.lean#L41-L47

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Mathlib.Probability.Distributions.Gamma

/-! Literal definitions for the whole-block energy milestone. These definitions
assert no spectral identity or output approximation. The old optical vectors,
physical photon projectors, accepted density and component data are unchanged. -/
noncomputable section
open scoped BigOperators ComplexOrder Classical CVQKD.Resolution
open MeasureTheory TopologicalSpace
namespace CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne CVQKD.Purification CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry

/-- A mathematical sandwich by the established photon cutoff tensored with
the identity on Eve; no extra physical measurement is introduced. -/
def photonTruncate {M : Type*} [Fintype M] [DecidableEq M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : ℕ) (ρ : HermitianTC (EveSpace (Occupation M) E)) :
    HermitianTC (EveSpace (Occupation M) E) :=
  sandwichMap (evePhotonCutoff K) ρ

end CVQKD.Energy


