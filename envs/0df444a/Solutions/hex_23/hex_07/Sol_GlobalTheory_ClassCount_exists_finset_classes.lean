-- Prove2me | solution 1 for GlobalTheory.ClassCount.exists_finset_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:39:01.289228+00:00
-- url     : https://prove2.me/submissions/f43ba64f-7ecc-460a-9f74-2cc3aa0d5594

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_8f.hex_c1.Thm_GlobalTheory_ClassCount_range_le_pairings
import Theorems.hex_d5.hex_79.Thm_GlobalTheory_ClassCount_vecMul_mem_of_pairings_le
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_ClassCount_exists_finset_types
import Theorems.hex_f9.hex_bb.Thm_GlobalTheory_BoundedBasis_det_gramOf_ne_zero
import Theorems.hex_5b.hex_bb.Thm_GlobalTheory_BoundedBasis_exists_finset_representatives
import Theorems.hex_1f.hex_0c.Thm_GlobalTheory_BoundedBasis_exists_gl_mulVec
import Theorems.hex_c9.hex_b0.Thm_GlobalTheory_BoundedBasis_exists_vecMul_eq
import Theorems.hex_2c.hex_fb.Thm_GlobalTheory_BoundedBasis_herm_vecMul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}
open BoundedBasis
namespace GlobalTheory.ClassCount
theorem _root_.solution {G : Matrix (Fin r) (Fin r) K} (𝓛 : Set (Submodule (𝓞 K) (Fin r → K)))
    {B : ℝ} (hB : 0 ≤ B)
    (h𝓛 : ∀ L ∈ 𝓛, G.det ≠ 0 ∧ (∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ (herm G x y)) ∧
      ∃ v : Fin r → Fin r → K, (∀ i, v i ∈ L) ∧ LinearIndependent K v ∧
        ∀ (σ : K →+* ℂ) (i k : Fin r), ‖σ (herm G (v i) (v k))‖ ≤ B) :
    ∃ 𝒮 : Finset (Submodule (𝓞 K) (Fin r → K)), (∀ L ∈ 𝒮, L ∈ 𝓛) ∧
      (∀ L ∈ 𝓛, ∃ L₀ ∈ 𝒮, ∃ γ : GL (Fin r) K,
        (∀ x y, herm G ((γ : Matrix (Fin r) (Fin r) K) *ᵥ x)
          ((γ : Matrix (Fin r) (Fin r) K) *ᵥ y) = herm G x y) ∧
        ∀ x, x ∈ L₀ ↔ (γ : Matrix (Fin r) (Fin r) K) *ᵥ x ∈ L) ∧
      (𝒮.card : ℝ) ≤ (1 + 2 * B) ^ (2 * fdeg K * r ^ 2) * (r * B) ^ (2 * fdeg K * r ^ 2) := by
  classical
  obtain ⟨T, hT, hT'⟩ := exists_finset_types (K := K) (r := r) hB
  choose hG hint v hv hli hle using h𝓛
  let A : 𝓛 → Matrix (Fin r) (Fin r) (𝓞 K) := fun L =>
    Matrix.of fun i k => ⟨_, hint L.1 L.2 _ (hv L.1 L.2 i) _ (hv L.1 L.2 k)⟩
  have hA : ∀ L : 𝓛, gramOf G (v L.1 L.2) = (A L).map (algebraMap (𝓞 K) K) := fun _ => rfl
  have hmem : ∀ L : 𝓛, (A L, pairings G L.1 (v L.1 L.2)) ∈ T := fun L => by
    refine hT' _ _ (fun h0 => ?_) (hle L.1 L.2) (range_le_pairings (hv L.1 L.2) (hA L))
    apply det_gramOf_ne_zero (hG L.1 L.2) (hli L.1 L.2)
    rw [hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨V, hV, hV'⟩ := exists_finset_representatives (β := T) 𝓛 fun L => ⟨_, hmem L⟩
  refine ⟨V.image Subtype.val, fun L hL => ?_, fun L hL => ?_, le_trans ?_ hT⟩
  · obtain ⟨L', -, rfl⟩ := Finset.mem_image.1 hL
    exact L'.2
  · obtain ⟨L₀, hL₀, h⟩ := hV' ⟨L, hL⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    have hgram : gramOf G (v L₀.1 L₀.2) = gramOf G (v L hL) := by
      rw [hA L₀, hA ⟨L, hL⟩]
      exact congrArg (fun M => M.map (algebraMap (𝓞 K) K)) h1
    obtain ⟨γ, hγ⟩ := exists_gl_mulVec (hli L hL) (hli L₀.1 L₀.2)
    refine ⟨L₀.1, Finset.mem_image_of_mem _ hL₀, γ, fun x y => ?_, fun x => ?_⟩
    · obtain ⟨c, rfl⟩ := exists_vecMul_eq (hli L₀.1 L₀.2) x
      obtain ⟨d, rfl⟩ := exists_vecMul_eq (hli L₀.1 L₀.2) y
      rw [hγ, hγ, herm_vecMul, herm_vecMul, hgram]
    · obtain ⟨c, rfl⟩ := exists_vecMul_eq (hli L₀.1 L₀.2) x
      rw [hγ]
      exact ⟨vecMul_mem_of_pairings_le (hG L hL)
          (fun x hx k => hint _ L₀.2 x hx _ (hv _ L₀.2 k)) (hli L hL) hgram h2.le c,
        vecMul_mem_of_pairings_le (hG L hL)
          (fun x hx k => hint _ hL x hx _ (hv _ hL k)) (hli _ L₀.2) hgram.symm h2.ge c⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hV
    exact_mod_cast Finset.card_image_le.trans hV
end GlobalTheory.ClassCount
