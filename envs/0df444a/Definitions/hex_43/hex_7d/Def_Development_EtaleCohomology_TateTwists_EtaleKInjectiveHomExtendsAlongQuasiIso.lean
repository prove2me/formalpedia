-- Prove2me | Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveHomExtendsAlongQuasiIso
-- name    : Development_EtaleCohomology_TateTwists_EtaleKInjectiveHomExtendsAlongQuasiIso
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:11:59.733739+00:00
-- url     : https://prove2.me/theorems/437d6119-c22a-5f8f-9cbf-92081d359ad2
-- title:
--   Etale KInjective Hom Extends Along Quasi Iso
-- statement:
--   Definitions and structural lemmas for Etale KInjective Hom Extends Along Quasi Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKInjectiveHomExtendsAlongQuasiIso.lean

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
def LateralTheory.EtaleFoundations.EtaleKInjectiveHomExtendsAlongQuasiIso : Prop :=
  ∀ (R : Type) [CommRing R] (F : Shv R) (T I : Cx R) [I.IsKInjective] [I.IsStrictlyGE 0] (ε : sgl F ⟶ T) [QuasiIso ε], (∀ a : sgl F ⟶ I, ∃ m : T ⟶ I, ε ≫ m = a) ∧ ∀ m m' : T ⟶ I, ε ≫ m = ε ≫ m' → Nonempty (Homotopy m m')


