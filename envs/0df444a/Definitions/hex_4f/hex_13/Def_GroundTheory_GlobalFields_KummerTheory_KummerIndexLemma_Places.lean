-- Prove2me | Definitions.hex_4f.hex_13.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_Places
-- name    : GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_Places
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:03:59.972049+00:00
-- url     : https://prove2.me/theorems/4f13010a-c214-496b-961e-a39a204d4d62
-- title:
--   Places
-- statement:
--   Definitions and structural lemmas for Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/KummerTheory/KummerIndexLemma/Places.lean

import Mathlib
import Definitions.hex_79.hex_56.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh
namespace KummerIndex
variable {K : Type*} [Field K] [NumberField K]
def unitsPowAt (p : ℕ) (T : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup Kˣ :=
  ⨅ v ∈ T, unitsPowIn K p (v.adicCompletion K)
variable {p : ℕ} [Fact p.Prime] [HasEnoughRootsOfUnity K p]
universe u
variable {K : Type u} [Field K] [NumberField K] [HasEnoughRootsOfUnity K p]
end KummerIndex
end GroundTheory.Global


