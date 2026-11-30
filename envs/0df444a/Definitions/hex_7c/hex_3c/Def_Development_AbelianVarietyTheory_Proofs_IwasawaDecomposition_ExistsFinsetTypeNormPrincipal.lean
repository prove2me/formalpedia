-- Prove2me | Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:00:48.414352+00:00
-- url     : https://prove2.me/theorems/7c3ceaaa-1212-4555-8002-13f2c4efb29c
-- title:
--   Exists Finset Type Norm Principal
-- statement:
--   Definitions and structural lemmas for Exists Finset Type Norm Principal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetTypeNormPrincipal.lean

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_64.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubmoduleEqSpanOfPowEqSpanPow
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdNormEmbeddingsEqAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped nonZeroDivisors
namespace GlobalTheory.Mem
noncomputable def extendIdealHom {E K : Type} [Field E] [Field K] [NumberField K]
    (f : E →+* K) : Ideal (𝓞 E) →* Submodule (𝓞 K) K where
  toFun 𝔞 := IsLocalization.coeSubmodule K (𝔞.map (RingOfIntegers.mapRingHom f))
  map_one' := by
    rw [Ideal.one_eq_top, Ideal.map_top, IsLocalization.coeSubmodule_top]
  map_mul' a b := by rw [Ideal.map_mul, IsLocalization.coeSubmodule_mul]
end GlobalTheory.Mem


