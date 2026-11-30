-- Prove2me | Definitions.hex_64.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEtaleLiftOfSurjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:28:58.198128+00:00
-- url     : https://prove2.me/theorems/64195a1a-a159-4dd4-8e93-9925f6173789
-- title:
--   Exists Etale Lift Of Surjective
-- statement:
--   Definitions and structural lemmas for Exists Etale Lift Of Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEtaleLiftOfSurjective.lean

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.CompanionTheory.EtaleLift
open TensorProduct
noncomputable def tensorAwayEquiv {Q Qb M D : Type} [CommRing Q] [CommRing Qb] [CommRing M] [CommRing D]
    [Algebra Q Qb] [Algebra Q M] [Algebra Q D] [Algebra M D] [IsScalarTower Q M D]
    (J : M) [IsLocalization.Away J D] (h : IsUnit ((1 : Qb) ⊗ₜ[Q] J)) :
    Qb ⊗[Q] M ≃ₐ[Qb] Qb ⊗[Q] D :=
  let f : M →+* Qb ⊗[Q] M := (Algebra.TensorProduct.includeRight : M →ₐ[Q] Qb ⊗[Q] M).toRingHom
  let l : D →+* Qb ⊗[Q] M := IsLocalization.Away.lift J (g := f) h
  have hl : ∀ m, l (algebraMap M D m) = (1 : Qb) ⊗ₜ[Q] m := fun m =>
    IsLocalization.Away.lift_eq J h m
  let la : D →ₐ[Q] Qb ⊗[Q] M :=
    { l with
      commutes' := fun r => by
        change l (algebraMap Q D r) = _
        rw [IsScalarTower.algebraMap_apply Q M D, hl]
        exact Algebra.TensorProduct.includeRight.commutes r }
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.map (AlgHom.id Qb Qb) (IsScalarTower.toAlgHom Q M D))
    (Algebra.TensorProduct.lift (Algebra.ofId Qb _) la fun _ _ => Commute.all _ _)
    (by
      ext d
      have key : ((Algebra.TensorProduct.map (AlgHom.id Qb Qb) (IsScalarTower.toAlgHom Q M D)).toRingHom.comp
          l).comp (algebraMap M D) = (Algebra.TensorProduct.includeRight : D →ₐ[Q] Qb ⊗[Q] D).toRingHom.comp
          (algebraMap M D) := by
        ext m
        simp [hl]
      have := IsLocalization.ringHom_ext (Submonoid.powers J) key
      have h2 : Algebra.TensorProduct.map (AlgHom.id Qb Qb) (IsScalarTower.toAlgHom Q M D) (l d) =
          (1 : Qb) ⊗ₜ[Q] d := DFunLike.congr_fun this d
      simpa [la, ← Algebra.TensorProduct.one_def] using h2)
    (by
      ext m
      simp [hl, la])
end GlobalTheory.CompanionTheory.EtaleLift


