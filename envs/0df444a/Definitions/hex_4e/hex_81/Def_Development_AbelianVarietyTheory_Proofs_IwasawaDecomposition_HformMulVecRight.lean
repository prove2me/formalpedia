-- Prove2me | Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:12:09.514135+00:00
-- url     : https://prove2.me/theorems/4e81b168-6070-56eb-ae67-9fbecca1afc0
-- title:
--   Hform Mul Vec Right
-- statement:
--   Definitions and structural lemmas for Hform Mul Vec Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HformMulVecRight.lean

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
namespace GlobalTheory.GaugeEx.GramPair
section Ring
variable {A : Type} [CommRing A] (s : A →+* A) {M N : ℕ} (G : Matrix (Fin M) (Fin M) A)
end Ring
section Tens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (R : Type) [CommRing R] [Algebra F R]
end Tens
end GlobalTheory.GaugeEx.GramPair


