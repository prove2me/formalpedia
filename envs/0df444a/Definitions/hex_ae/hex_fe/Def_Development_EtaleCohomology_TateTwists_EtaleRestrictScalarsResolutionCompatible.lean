-- Prove2me | Definitions.hex_ae.hex_fe.Def_Development_EtaleCohomology_TateTwists_EtaleRestrictScalarsResolutionCompatible
-- name    : Development_EtaleCohomology_TateTwists_EtaleRestrictScalarsResolutionCompatible
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:11:53.236205+00:00
-- url     : https://prove2.me/theorems/aefeaa2c-5734-526c-83ec-059e02d5c65e
-- title:
--   Etale Restrict Scalars Resolution Compatible
-- statement:
--   Definitions and structural lemmas for Etale Restrict Scalars Resolution Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleRestrictScalarsResolutionCompatible.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
def LateralTheory.EtaleFoundations.EtaleRestrictScalarsResolutionCompatible : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (F : Shv S) (U : Scheme.{0}) (a : Sec F U), (restrMap φ F).app U 0 (Sec.map (resι S F) a) = Sec.map (resι R ((restr φ).obj F)) (show Sec ((restr φ).obj F) U from a)


