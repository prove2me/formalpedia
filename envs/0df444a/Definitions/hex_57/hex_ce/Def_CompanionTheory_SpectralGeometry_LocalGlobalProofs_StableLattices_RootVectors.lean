-- Prove2me | Definitions.hex_57.hex_ce.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_RootVectors
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_RootVectors
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T06:16:35.164422+00:00
-- url     : https://prove2.me/theorems/57ce8c24-e744-5e90-a1b2-9ad32baa044f
-- title:
--   Root Vectors
-- statement:
--   Definitions and structural lemmas for Root Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/RootVectors.lean

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm CompanionTheory.Bmu
open scoped ComplexConjugate
noncomputable section
namespace GlobalTheory.CompanionTheory.BmuRootVec
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
def nxtS (k r : ℕ) (a : Fin r) : Fin (2 * r + k + 1) := ⟨2 * r + k - a.val - 1, by omega⟩
def rootE (k r : ℕ) (a : Fin r) (κ : ℂ) : Mat (2 * r + k + 1) :=
  single (eI k r a) (nxt k r a) κ - single (nxtS k r a) (esI k r a) (conj κ)
end GlobalTheory.CompanionTheory.BmuRootVec


