-- Prove2me | Definitions.hex_c2.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeModPrime
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeModPrime
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:11:16.354132+00:00
-- url     : https://prove2.me/theorems/c23a4960-a069-5b8e-b73a-452e5e839097
-- title:
--   PDual Lattice Mod Prime
-- statement:
--   Definitions and structural lemmas for PDual Lattice Mod Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualLatticeModPrime.lean

import Mathlib
import Definitions.hex_d7.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open NumberField
open scoped nonZeroDivisors
noncomputable section
namespace DualLatticeModPrimeAlt
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
abbrev locAt (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] : Subalgebra (𝓞 K) K :=
  Localization.subalgebra.ofField K 𝔭.primeCompl 𝔭.primeCompl_le_nonZeroDivisors
end DualLatticeModPrimeAlt
end
end GroundTheory.Heights₂.Heights


