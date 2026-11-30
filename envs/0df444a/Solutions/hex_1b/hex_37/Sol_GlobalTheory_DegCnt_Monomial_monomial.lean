-- Prove2me | solution 1 for GlobalTheory.DegCnt.Monomial.monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:55.077057+00:00
-- url     : https://prove2.me/submissions/bcbad609-e9ce-4cae-89ea-ea50b690c24e

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_61.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfForall
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFlagPairingCramerOfLeadingCoeffs
import Theorems.hex_da.hex_ce.Thm_GlobalTheory_DegCnt_Monomial_B_smul
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c1.hex_c6.Thm_GlobalTheory_DegCnt_IdealPow_mem_of_forall
import Theorems.hex_5d.hex_58.Thm_GlobalTheory_DegCnt_IdealPow_mul_mem
import Theorems.hex_1b.hex_07.Thm_GlobalTheory_DegCnt_IdealPow_star_mem
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open Formalism.MainNotions.S.Loc
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.Monomial
open GlobalTheory.DegCnt.IdealPow GlobalTheory.UnimodQuot
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V}
namespace GlobalTheory.DegCnt.Monomial
theorem _root_.solution {ι : Type} [Fintype ι] (v : ι → V) (n : ι → ℤ) {𝔡 𝔠 : Ideal (𝓞 K)} (h : 𝔡 ≠ ⊥)
    (hs : ∀ x ∈ 𝔡, ∃ y ∈ 𝔡, (y : K) = star (x : K))
    (h1 : ∀ i k, H.B (v i) (v k) ≠ 0 → ∀ γ ∈ 𝔠,
      (∀ u ∈ ipow 𝔡 (n i + n k), (γ : K) * u * H.B (v i) (v k) ∈ (1 : Submodule (𝓞 K) K)) ∧
      (∀ u ∈ ipow 𝔡 (-(n i + n k)), (γ : K) * u / H.B (v i) (v k) ∈ (1 : Submodule (𝓞 K) K)))
    (h2 : ∀ i, ∃ k, H.B (v i) (v k) ≠ 0 ∧ ∀ i', i' ≠ i → H.B (v i') (v k) = 0)
    (P : Submodule (𝓞 K) V) (hP : P = ⨆ i, line (ipow 𝔡 (n i)) (v i)) :
    𝔠 • dual H P ≤ P ∧ 𝔠 • P ≤ dual H P := by
  have hle : ∀ i, ∀ t ∈ ipow 𝔡 (n i), t • v i ∈ P := fun i t ht => by
    rw [hP]; exact Submodule.mem_iSup_of_mem i ⟨t, ht, rfl⟩
  have hind : ∀ {C : V → Prop}, C 0 → (∀ x y, C x → C y → C (x + y)) → (∀ i, ∀ t ∈ ipow 𝔡 (n i), C (t • v i)) →
      ∀ x ∈ P, C x := by
    intro C h0 ha hm x hx
    rw [hP] at hx
    refine Submodule.iSup_induction _ (motive := C) hx ?_ h0 ha
    rintro i _ ⟨t, ht, rfl⟩
    exact hm i t ht
  constructor
  · rw [Submodule.smul_le]
    intro γ hγ y hy
    rw [mem_dual_iff] at hy
    have hsp : Submodule.span K (P : Set V) ≤ Submodule.span K (Set.range v) := by
      rw [Submodule.span_le]
      intro x hx
      exact hind (C := fun x => x ∈ Submodule.span K (Set.range v)) (zero_mem _) (fun _ _ => add_mem)
        (fun i t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) x hx
    obtain ⟨ξ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hsp hy.1)
    rw [Finset.smul_sum]
    refine P.sum_mem fun i _ => ?_
    rw [← algebraMap_smul K γ, smul_smul]
    apply hle
    obtain ⟨k, hk, hk'⟩ := h2 i
    have h3 : ξ i * H.B (v i) (v k) ∈ ipow 𝔡 (-n k) := by
      refine mem_of_forall h (neg_add_cancel _) fun β hβ => ?_
      have := hy.2 _ (hle k _ (star_mem h hs hβ))
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single i (fun b _ hb => by simp [hk' b hb]) (by simp)] at this
      convert this using 1
      rw [B_smul, star_star]; ring
    refine mem_of_forall h (add_neg_cancel _) fun δ hδ => ?_
    have := (h1 i k hk γ hγ).2 _ (mul_mem h (by ring) h3 hδ)
    convert this using 1
    field_simp
  · rw [Submodule.smul_le]
    intro γ hγ y hy
    rw [mem_dual_iff]
    refine ⟨Submodule.subset_span (P.smul_mem γ hy), ?_⟩
    rw [← algebraMap_smul K γ]
    revert y
    refine hind (C := fun y => ∀ x ∈ P, H.B (algebraMap (𝓞 K) K γ • y) x ∈ (1 : Submodule (𝓞 K) K))
      (fun _ _ => by simp) (fun a b ha hb x hx => ?_) (fun i t ht => ?_)
    · rw [smul_add, map_add, LinearMap.add_apply]; exact add_mem (ha x hx) (hb x hx)
    refine hind (by simp) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb) (fun k β hβ => ?_)
    by_cases hk : H.B (v i) (v k) = 0
    · simp [LinearMap.map_smulₛₗ, hk]
    have := (h1 i k hk γ hγ).1 _ (mul_mem h rfl ht (star_mem h hs hβ))
    convert this using 1
    rw [smul_smul, B_smul]
    show (γ : K) * _ * _ * _ = _
    ring
end GlobalTheory.DegCnt.Monomial
