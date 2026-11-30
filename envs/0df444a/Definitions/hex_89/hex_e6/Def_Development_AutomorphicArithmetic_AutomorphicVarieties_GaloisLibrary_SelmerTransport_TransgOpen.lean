-- Prove2me | Definitions.hex_89.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_TransgOpen
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_TransgOpen
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:37:37.790019+00:00
-- url     : https://prove2.me/theorems/89e6b418-35fd-48e3-b788-d97692c08a48
-- title:
--   Transg Open
-- statement:
--   Definitions and structural lemmas for Transg Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/TransgOpen.lean

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal
namespace UpperTheory.V.Base
variable {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] [DiscreteTopology M]
omit [IsTopologicalAddGroup M] [DiscreteTopology M] in

instance continuousConstSMul_sub (N : Submodule R M) : ContinuousConstSMul R N :=
  ⟨fun c => (continuous_subtype_val.const_smul c).subtype_mk _⟩
end UpperTheory.V.Base
end


