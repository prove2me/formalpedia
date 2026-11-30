-- Prove2me | Definitions.hex_81.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeStableTwistedPairing
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatticeStableTwistedPairing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:44:56.853046+00:00
-- url     : https://prove2.me/theorems/818b4207-9f63-456d-a8ee-4bb573d82376
-- title:
--   Dual Lattice Stable Twisted Pairing
-- statement:
--   Definitions and structural lemmas for Dual Lattice Stable Twisted Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DualLatticeStableTwistedPairing.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
namespace GlobalTheory.DualLat
variable {LL O V W : Type} [Field LL] [CommRing O] [IsDomain O] [Algebra O LL] [IsFractionRing O LL]
  [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] [FiniteDimensional LL V]
  [AddCommGroup W] [Module LL W] [Module O W] [IsScalarTower O LL W] [FiniteDimensional LL W]
end GlobalTheory.DualLat
namespace GlobalTheory.DualLat
end GlobalTheory.DualLat


