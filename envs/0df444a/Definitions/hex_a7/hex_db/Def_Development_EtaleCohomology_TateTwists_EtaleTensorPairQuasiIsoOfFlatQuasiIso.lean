-- Prove2me | Definitions.hex_a7.hex_db.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairQuasiIsoOfFlatQuasiIso
-- name    : Development_EtaleCohomology_TateTwists_EtaleTensorPairQuasiIsoOfFlatQuasiIso
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:12:40.711148+00:00
-- url     : https://prove2.me/theorems/a7db1736-dd1b-5859-960d-f6ce758c28d1
-- title:
--   Etale Tensor Pair Quasi Iso Of Flat Quasi Iso
-- statement:
--   Definitions and structural lemmas for Etale Tensor Pair Quasi Iso Of Flat Quasi Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorPairQuasiIsoOfFlatQuasiIso.lean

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
def LateralTheory.EtaleFoundations.EtaleTensorPairQuasiIsoOfFlatQuasiIso : Prop :=
  ∀ (R : Type) [CommRing R] {I I' J T T' : Cx R} [I.IsStrictlyGE 0] [I'.IsStrictlyGE 0] [J.IsStrictlyGE 0] (τ : Pair I J T) (τ' : Pair I' J T'), τ.IsTensor → τ'.IsTensor → (∀ t, FlatS (J.X t)) → ∀ (f : I ⟶ I') [QuasiIso f] (u : T ⟶ T'), τ.Compat τ' f (𝟙 J) u → QuasiIso u


