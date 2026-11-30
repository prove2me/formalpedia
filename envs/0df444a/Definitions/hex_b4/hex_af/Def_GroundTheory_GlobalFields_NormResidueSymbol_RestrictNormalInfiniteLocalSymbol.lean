-- Prove2me | Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
-- name    : GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:26.451908+00:00
-- url     : https://prove2.me/theorems/b4afd1e8-4d18-5124-9efd-78a0bf708652
-- title:
--   Restrict Normal Infinite Local Symbol
-- statement:
--   Definitions and structural lemmas for Restrict Normal Infinite Local Symbol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RestrictNormalInfiniteLocalSymbol.lean

import Mathlib
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
  SemiLocal AdeleBaseChange IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L M : Type*) [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
section Finite
variable (v : HeightOneSpectrum (𝓞 K))
omit [NumberField K] [NumberField L] [NumberField M] in

theorem liesOver_below_of_placesOver (u : PlacesOver M v) :
    (below L u.1).asIdeal.LiesOver v.asIdeal :=
  (below_eq_iff _ v).1 (by rw [below_below, (below_eq_iff u.1 v).2 inferInstance])
def belowPlace (u : PlacesOver M v) : PlacesOver L v :=
  ⟨below L u.1, liesOver_below_of_placesOver L M v u⟩
omit [NumberField K] [NumberField L] [NumberField M] in

instance liesOver_belowPlace (u : PlacesOver M v) :
    u.1.asIdeal.LiesOver (belowPlace L M v u).1.asIdeal :=
  liesOver_below (K := L) u.1
def completionAlgHom (u : PlacesOver M v) :
    (belowPlace L M v u).1.adicCompletion L →ₐ[v.adicCompletion K] u.1.adicCompletion M :=
  { completionMap (belowPlace L M v u).1 u.1 with
    commutes' := fun a ↦ completionMap_completionMap v (belowPlace L M v u).1 u.1 a }
variable [IsGalois K L] [IsGalois K M] [IsMulCommutative (L ≃ₐ[K] L)]
  [IsMulCommutative (M ≃ₐ[K] M)]
end Finite
section Infinite
variable [IsGalois K L] [IsGalois K M] [IsMulCommutative (L ≃ₐ[K] L)]
  [IsMulCommutative (M ≃ₐ[K] M)]
end Infinite
variable [IsGalois K L] [IsGalois K M] [IsMulCommutative (L ≃ₐ[K] L)]
  [IsMulCommutative (M ≃ₐ[K] M)]
end
end GroundTheory.Global


