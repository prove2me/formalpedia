-- Prove2me | Definitions.hex_6b.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostSha
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostSha
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:55:08.340235+00:00
-- url     : https://prove2.me/theorems/6be0ac3d-2c82-5e39-b43c-be471f74bdf4
-- title:
--   Host Sha
-- statement:
--   Definitions and structural lemmas for Host Sha, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/HostSha.lean

import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_7f.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostOk
import Definitions.hex_59.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ShaAbsTop
import Definitions.hex_80.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_FactorGS
import Definitions.hex_69.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_QocEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
section
variable {O : Type} [CommRing O] [IsLocalRing O] {G Γ : Type} [Group G] [Group Γ] {ι : Type} (F : Frame O G Γ ι)
  [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Γ]
  {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul O M]
end


