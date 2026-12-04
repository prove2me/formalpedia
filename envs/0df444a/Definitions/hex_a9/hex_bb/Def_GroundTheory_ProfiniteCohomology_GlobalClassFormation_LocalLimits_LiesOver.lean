-- Prove2me | Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:31:46.523426+00:00
-- url     : https://prove2.me/theorems/a9bb76e7-567f-5e2d-a6e8-a30789d6f6e9
-- title:
--   Lies Over
-- statement:
--   Definitions and structural lemmas for Lies Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/LiesOver.lean

import Mathlib
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
  {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
instance isScalarTower_finiteSubfield_of_fact : IsScalarTower K.1 F.1 E.1 :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
variable (F E) in

def completionEmbeddingBelow (u : PlacesOver F.1 v)
    [(placeOfEmbedding ι E).1.asIdeal.LiesOver u.1.asIdeal] :
    u.1.adicCompletion F.1 →ₐ[v.adicCompletion K.1] AlgebraicClosure (v.adicCompletion K.1) :=
  { (completionEmbedding ι E).toRingHom.comp (completionMap u.1 (placeOfEmbedding ι E).1) with
    commutes' a := by
      change completionEmbedding ι E (completionMap u.1 (placeOfEmbedding ι E).1
        (completionMap v u.1 a)) = _
      rw [AdeleBaseChange.completionMap_completionMap v u.1 (placeOfEmbedding ι E).1 a]
      exact (completionEmbedding ι E).commutes a }
theorem completionEmbeddingBelow_apply (u : PlacesOver F.1 v)
    [(placeOfEmbedding ι E).1.asIdeal.LiesOver u.1.asIdeal] (a : u.1.adicCompletion F.1) :
    completionEmbeddingBelow ι F E u a =
      completionEmbedding ι E (completionMap u.1 (placeOfEmbedding ι E).1 a) :=
  rfl
theorem completionEmbeddingBelow_algebraMap (u : PlacesOver F.1 v)
    [(placeOfEmbedding ι E).1.asIdeal.LiesOver u.1.asIdeal] (x : F.1) :
    completionEmbeddingBelow ι F E u (algebraMap F.1 _ x) = ι x := by
  rw [completionEmbeddingBelow_apply, completionMap_algebraMap,
    IsScalarTower.algebraMap_apply F.1 E.1 ((placeOfEmbedding ι E).1.adicCompletion E.1),
    completionEmbedding_algebraMap]
  rfl
theorem below_placeOfEmbedding_liesOver :
    (AdeleBaseChange.below F.1 (placeOfEmbedding ι E).1).asIdeal.LiesOver v.asIdeal := by
  rw [← AdeleBaseChange.below_eq_iff, AdeleBaseChange.below_below,
    AdeleBaseChange.below_eq_iff]
  exact (placeOfEmbedding ι E).2
theorem below_placeOfEmbedding :
    (⟨AdeleBaseChange.below F.1 (placeOfEmbedding ι E).1, below_placeOfEmbedding_liesOver ι⟩ :
      PlacesOver F.1 v) = placeOfEmbedding ι F :=
  eq_placeOfEmbedding ι F (completionEmbeddingBelow ι F E _)
    (completionEmbeddingBelow_algebraMap ι _)
instance liesOver_placeOfEmbedding :
    (placeOfEmbedding ι E).1.asIdeal.LiesOver (placeOfEmbedding ι F).1.asIdeal := by
  rw [← below_placeOfEmbedding ι (F := F) (E := E)]
  exact AdeleBaseChange.liesOver_below _
end
end GroundTheory.ProfCoh


