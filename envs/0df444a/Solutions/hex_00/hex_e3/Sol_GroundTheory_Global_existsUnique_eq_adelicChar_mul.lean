-- Prove2me | solution 1 for GroundTheory.Global.existsUnique_eq_adelicChar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:19:10.038925+00:00
-- url     : https://prove2.me/submissions/6f2dd53f-415c-4b4b-b744-f1ca76b5ad55

import Mathlib
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_6b.hex_41.Def_GroundTheory_GlobalFields_TateThesis_TracePairing
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_82.hex_b3.Def_GroundTheory_GlobalFields_Adele_IdeleBasis
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Theorems.hex_87.hex_16.Thm_GroundTheory_Global_exists_forall_finiteChar_mul_eq_one
import Theorems.hex_36.hex_dc.Thm_GroundTheory_Global_continuous_finiteAdeleInr
import Theorems.hex_9a.hex_76.Thm_GroundTheory_Global_algebraMap_mul_finiteAdeleInr
import Theorems.hex_3b.hex_13.Thm_GroundTheory_Global_eq_of_forall_adelicChar_mul_eq
import Theorems.hex_7b.hex_dd.Thm_GroundTheory_Global_exists_eq_adelicChar_mul_of_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum NumberField.mixedEmbedding Topology Filter WithZero
open scoped NumberField.AdeleRing _root_.RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (χ : AddChar 𝔸[K] Circle) (hχ : Continuous χ)
    (hK : ∀ k : K, χ (algebraMap K 𝔸[K] k) = 1) :
    ∃! ξ : K, ∀ x : 𝔸[K], χ x = adelicChar K (algebraMap K 𝔸[K] ξ * x) := by
  obtain ⟨d, hd0, hd⟩ := exists_forall_finiteChar_mul_eq_one (χ.compAddMonoidHom finiteAdeleInr)
    (hχ.comp continuous_finiteAdeleInr)
  set δ : K := algebraMap (𝓞 K) K d with hδdef
  have hδ : δ ≠ 0 := by
    rw [hδdef]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hd0
  let χ' : AddChar 𝔸[K] Circle :=
    χ.compAddMonoidHom (AddMonoidHom.mulLeft (algebraMap K 𝔸[K] δ))
  have hχ' : Continuous χ' := hχ.comp (continuous_const.mul continuous_id)
  have hK' : ∀ k : K, χ' (algebraMap K 𝔸[K] k) = 1 := fun k => by
    show χ (algebraMap K 𝔸[K] δ * algebraMap K 𝔸[K] k) = 1
    rw [← map_mul, hK]
  have hO' : ∀ y ∈ integralFiniteAdeles (𝓞 K) K, χ' (finiteAdeleInr y) = 1 := fun y hy => by
    show χ (algebraMap K 𝔸[K] δ * finiteAdeleInr y) = 1
    rw [algebraMap_mul_finiteAdeleInr]
    exact hd y hy
  obtain ⟨ξ', hξ'⟩ := exists_eq_adelicChar_mul_of_integral χ' hχ' hK' hO'
  have hex : ∀ x : 𝔸[K], χ x = adelicChar K (algebraMap K 𝔸[K] (ξ' / δ) * x) := by
    intro x
    have hx : x = algebraMap K 𝔸[K] δ * (algebraMap K 𝔸[K] δ⁻¹ * x) := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hδ, map_one, one_mul]
    have h := hξ' (algebraMap K 𝔸[K] δ⁻¹ * x)
    change χ (algebraMap K 𝔸[K] δ * (algebraMap K 𝔸[K] δ⁻¹ * x)) = _ at h
    rw [← hx] at h
    rw [h, ← mul_assoc, ← map_mul, div_eq_mul_inv]
  exact ⟨ξ' / δ, hex, fun η hη => eq_of_forall_adelicChar_mul_eq fun x =>
    (hη x).symm.trans (hex x)⟩
end GroundTheory.Global
