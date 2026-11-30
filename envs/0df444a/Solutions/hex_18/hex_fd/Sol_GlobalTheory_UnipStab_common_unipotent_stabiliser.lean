-- Prove2me | solution 1 for GlobalTheory.UnipStab.common_unipotent_stabiliser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:42:46.490265+00:00
-- url     : https://prove2.me/submissions/932010aa-30c9-465d-ac4b-dc9ec97a549a

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Theorems.hex_d7.hex_eb.Thm_GlobalTheory_UnipStab_map_Xa
import Theorems.hex_be.hex_c4.Thm_GlobalTheory_UnipStab_hermFlagUnipotent_anisotropic_vector_sub_mem
import Theorems.hex_c0.hex_04.Thm_GlobalTheory_UnipStab_pow_eq_zero
import Theorems.hex_4c.hex_94.Thm_GlobalTheory_UnipStab_mem_R
import Theorems.hex_d3.hex_9b.Thm_GlobalTheory_UnipStab_mem_fixing
import Theorems.hex_05.hex_bb.Thm_GlobalTheory_UnipStab_sub_mem_II
import Theorems.hex_4e.hex_c0.Thm_GlobalTheory_UnipStab_conj_ZI
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks


section
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.UnipStab
section One
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (F : FlagD H r)
variable {F}
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (F : _root_.Formalism.HermitianLatticeCounting.S6.FlagD H r) in
private theorem hermFlag_isotropic_eq_graded_lemma_4 : F.X = F.Xa r := rfl
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (F : _root_.Formalism.HermitianLatticeCounting.S6.FlagD H r) in
variable {F} in
private theorem hermFlagUnipotent_maps_isotropic_lemma_3 {g : V →ₗ[K] V} (hg : F.InN g) {x : V}
    (hx : x ∈ F.X) : g x ∈ F.X := by
  rw [hermFlag_isotropic_eq_graded_lemma_4 F] at hx ⊢
  exact _root_.GlobalTheory.UnipStab.map_Xa hg r hx
end One
section Two
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
omit [NumberField K] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private theorem hermFramePairCommonUnipotent_maps_span_lemma_9 {F F' : _root_.Formalism.HermitianLatticeCounting.S6.FlagD H r} {g : V →ₗ[K] V}
    (hg : F.InN g) (hg' : F'.InN g) {x : V} (hx : x ∈ _root_.Formalism.HermitianLatticeCounting.S6.V0 F F') : g x ∈ _root_.Formalism.HermitianLatticeCounting.S6.V0 F F' := by
  have hle : _root_.Formalism.HermitianLatticeCounting.S6.V0 F F' ≤ (_root_.Formalism.HermitianLatticeCounting.S6.V0 F F').comap g := by
    unfold _root_.Formalism.HermitianLatticeCounting.S6.V0
    refine sup_le (sup_le ?_ ?_) ?_
    · intro y hy
      rw [Submodule.mem_comap]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (hermFlagUnipotent_maps_isotropic_lemma_3 hg hy))
    · intro y hy
      rw [Submodule.mem_comap]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (hermFlagUnipotent_maps_isotropic_lemma_3 hg' hy))
    · simp only [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
        SetLike.mem_coe, Submodule.mem_comap]
      refine ⟨?_, ?_⟩
      · have h1 : g F.z - F.z ∈ F.X ⊔ F'.X ⊔ Submodule.span K {F.z, F'.z} :=
          Submodule.mem_sup_left (Submodule.mem_sup_left
            (_root_.GlobalTheory.UnipStab.hermFlagUnipotent_anisotropic_vector_sub_mem hg))
        have h2 : F.z ∈ F.X ⊔ F'.X ⊔ Submodule.span K {F.z, F'.z} :=
          Submodule.mem_sup_right (Submodule.subset_span (by simp))
        simpa using add_mem h1 h2
      · have h1 : g F'.z - F'.z ∈ F.X ⊔ F'.X ⊔ Submodule.span K {F.z, F'.z} :=
          Submodule.mem_sup_left (Submodule.mem_sup_right
            (_root_.GlobalTheory.UnipStab.hermFlagUnipotent_anisotropic_vector_sub_mem hg'))
        have h2 : F'.z ∈ F.X ⊔ F'.X ⊔ Submodule.span K {F.z, F'.z} :=
          Submodule.mem_sup_right (Submodule.subset_span (by simp))
        simpa using add_mem h1 h2
  exact hle hx
open NumberField in
open scoped Pointwise ENNReal Classical in
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r) in
omit [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] in
private theorem hermFramePairCommonUnipotent_conj_mem_fixingBoth_lemma_8 {s t : V ≃ₗ[K] V}
    (hs : s ∈ N.R) (ht : t ∈ N.R1) :
    s * t * s⁻¹ ∈ N.R1 := by
  unfold _root_.GlobalTheory.DegCnt.NF.R1 at ht ⊢
  rw [Subgroup.mem_inf] at ht ⊢
  refine ⟨mul_mem (mul_mem hs ht.1) (inv_mem hs), ?_⟩
  have ht2 := (_root_.GlobalTheory.UnipStab.mem_fixing N _ t).1 ht.2
  rw [_root_.GlobalTheory.UnipStab.mem_fixing]
  intro v hv
  have hinv := (_root_.GlobalTheory.UnipStab.mem_R N s⁻¹).1 (inv_mem hs)
  have hmem : s.symm v ∈ _root_.Formalism.HermitianLatticeCounting.S6.V0 N.F N.F' :=
    hermFramePairCommonUnipotent_maps_span_lemma_9 hinv.1 hinv.2 hv
  change s (t (s.symm v)) = v
  rw [ht2 _ hmem, LinearEquiv.apply_symm_apply]
end Two
end GlobalTheory.UnipStab
end

set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.UnipStab
open NumberField
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.UnipStab
namespace _root_.GlobalTheory.UnipStab
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V), _root_.Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : _root_.GlobalTheory.DegCnt.NF H r), (∀ s : V ≃ₗ[K] V, s ∈ N.R ↔ N.F.InN (s : V →ₗ[K] V) ∧ N.F'.InN (s : V →ₗ[K] V)) ∧ (∀ s ∈ N.R, ∀ y ∈ _root_.GlobalTheory.HermLat.uPerp N.F N.F', s y - y ∈ _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F') ∧ (∀ s ∈ N.R, ∀ t ∈ N.R1, s * t * s⁻¹ ∈ N.R1) ∧ (∀ s ∈ N.R, ∀ t ∈ N.ZI, s * t * s⁻¹ ∈ N.ZI) ∧ ∀ s ∈ N.R, ((s : V →ₗ[K] V) - 1) ^ (2 * r + 1) = 0 := by
  intro K V _ _ _ _ _ _ _ _ H _ r N
  refine ⟨_root_.GlobalTheory.UnipStab.mem_R N,
    fun s hs y hy => _root_.GlobalTheory.UnipStab.sub_mem_II N hs hy,
    fun s hs t ht => hermFramePairCommonUnipotent_conj_mem_fixingBoth_lemma_8 N hs ht,
    fun s hs t ht => _root_.GlobalTheory.UnipStab.conj_ZI N hs ht,
    fun s hs => _root_.GlobalTheory.UnipStab.pow_eq_zero
      ((_root_.GlobalTheory.UnipStab.mem_R N s).1 hs).1⟩
end _root_.GlobalTheory.UnipStab
end GlobalTheory.UnipStab
