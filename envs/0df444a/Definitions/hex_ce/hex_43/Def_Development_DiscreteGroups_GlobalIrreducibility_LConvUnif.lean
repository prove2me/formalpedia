-- Prove2me | Definitions.hex_ce.hex_43.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnif
-- name    : Development_DiscreteGroups_GlobalIrreducibility_LConvUnif
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:28.127229+00:00
-- url     : https://prove2.me/theorems/ce436a7d-bdd8-5420-825a-cf32915a658d
-- title:
--   LConv Unif
-- statement:
--   Definitions and structural lemmas for LConv Unif, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnif.lean

import Mathlib
import Definitions.hex_38.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace DiscreteGroups.sglob.LConvU
open GroundTheory.Automorphic GroundTheory.Automorphic.Cartan GroundTheory.Automorphic.Parabolic Matrix
section Hop
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
  (hρ : GroundTheory.Automorphic.IsSmooth ρ) {r : ℕ}
  (hKc : IsCompact (GLnLocal.congruenceSubgroup F n r : Set (GL (Fin n) F)))
  (hKo : IsOpen (GLnLocal.congruenceSubgroup F n r : Set (GL (Fin n) F)))
include hρ hKc hKo
local notation "Kr" => GLnLocal.congruenceSubgroup F n r
local notation "K0" => GLnLocal.integralGL F n
local notation "W" => fixedVectors ρ (GLnLocal.congruenceSubgroup F n r)
local notation "T" => hop ρ hρ hKc hKo
end Hop
end DiscreteGroups.sglob.LConvU
namespace DiscreteGroups.sglob.LConv
open GroundTheory.Automorphic GroundTheory.Automorphic.Parabolic DiscreteGroups.sglob.LConvU
end DiscreteGroups.sglob.LConv


