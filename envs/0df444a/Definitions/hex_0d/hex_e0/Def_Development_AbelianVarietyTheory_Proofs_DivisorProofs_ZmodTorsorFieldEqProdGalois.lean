-- Prove2me | Definitions.hex_0d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorFieldEqProdGalois
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorFieldEqProdGalois
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:45:06.016084+00:00
-- url     : https://prove2.me/theorems/0de08213-4e6f-5adb-91b1-6ab30e04107f
-- title:
--   Zmod Torsor Field Eq Prod Galois
-- statement:
--   Definitions and structural lemmas for Zmod Torsor Field Eq Prod Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodTorsorFieldEqProdGalois.lean

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_ba.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairSplitSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.KeyOriginCut.TorsorField
variable {K M : Type} [Field K] [CommRing M] [Algebra K M] {q : ℕ}
abbrev galMap (act : Multiplicative (ZMod q) →* (M ≃ₐ[K] M)) :
    M ⊗[K] M →ₐ[K] (Multiplicative (ZMod q) → M) :=
  Algebra.TensorProduct.productMap
    (Pi.algHom K (fun _ : Multiplicative (ZMod q) => M) (fun _ => AlgHom.id K M))
    (Pi.algHom K (fun _ : Multiplicative (ZMod q) => M) (fun g => (act g).toAlgHom))
end GlobalTheory.KeyOriginCut.TorsorField
namespace GlobalTheory.KeyOriginCut.TorsorField
variable {K M : Type} [Field K] [CommRing M] [Algebra K M] {q : ℕ}
end GlobalTheory.KeyOriginCut.TorsorField


