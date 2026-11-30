-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.LIOrb.pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:59:19.863895+00:00
-- url     : https://prove2.me/submissions/a65ad9c8-058f-4c90-895a-040c6d5f3d93

import Definitions.hex_b9.hex_f8.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ApplyMemSmulOfMemAutSub
import Definitions.hex_d1.hex_7b.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_CardQuotInfNeZero
import Definitions.hex_b8.hex_65.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomCongr
import Definitions.hex_25.hex_97.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsLatticeVdLeOne
import Definitions.hex_87.hex_bc.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_IsIntegralAtLocF
import Definitions.hex_02.hex_d0.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MemSmulTopIff
import Theorems.hex_a2.hex_17.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_DA_apply_mem
import Theorems.hex_5f.hex_49.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_tube_mul
import Theorems.hex_f2.hex_36.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_tube_refine
import Theorems.hex_40.hex_4e.Thm_Formalism_HermitianLattices_Ext_L3_GoodPrimeTerms_isIntegralAt_locF
import Theorems.hex_a9.hex_e2.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_IA_locF_inf
import Theorems.hex_2f.hex_90.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_card_quot_inf_mul
import Theorems.hex_53.hex_82.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_card_quot_inf_ne_zero
import Theorems.hex_78.hex_97.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_cnt_sub
import Theorems.hex_a5.hex_e6.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_exists_congr_mem_autSub
import Theorems.hex_1f.hex_9a.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_exists_pow_smul_le
import Theorems.hex_3a.hex_3f.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_finite_quot_inf
import Theorems.hex_5b.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_locF_inf
import Theorems.hex_01.hex_40.Thm_Formalism_HermitianLattices_Ext_L3_LIOrb_pow_smul_anti
import Theorems.hex_49.hex_57.Thm_Formalism_HermitianLattices_Ext_L3_LocF_locF_idem
import Theorems.hex_76.hex_e5.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_locF_idem
import Theorems.hex_85.hex_93.Thm_Formalism_HermitianLattices_Ext_L3_reductionMapsOfForms_absNorm_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Filter
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.LIOrb
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
namespace Formalism.HermitianLattices.Ext.L3.LIOrb
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F)
    {h : V →ₗ⋆[K] V →ₗ[K] K} (hs : h.IsSymm) (hd : IsTotPosDef h)
    {M₁ M₂ : Submodule (𝓞 K) V} (hM₁ : Submodule.IsLattice K M₁)
    (hM₁i : Formalism.HermitianLatticesTheory.IsIntegralLat h M₁) (hM₂ : Submodule.IsLattice K M₂)
    (hM₂i : Formalism.HermitianLatticesTheory.IsIntegralLat h M₂) {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) {n : 𝓞 F}
    (hn : n ≠ 0) {x : V} (hx : h x x = algebraMap F K (n : F)) (hx₁ : x ∈ locF 𝔭 M₁)
    (hx₂ : x ∈ locF 𝔭 M₂) :
    ∀ᶠ J in atTop, ∀ᶠ k in atTop,
      cnt h (locF 𝔭 M₁) 𝔭 k n (tube (autSub h (locF 𝔭 M₁)) (locF 𝔭 M₁) 𝔭 J x) *
          Ideal.absNorm 𝔭 ^ vd h (locF 𝔭 M₂) 𝔭 *
          (autSub h (locF 𝔭 M₁)).relIndex (autSub h (locF 𝔭 M₂)) *
          (autSub h (locF 𝔭 M₂) ⊓ fixS x).relIndex (autSub h (locF 𝔭 M₁) ⊓ fixS x) =
        cnt h (locF 𝔭 M₂) 𝔭 k n (tube (autSub h (locF 𝔭 M₂)) (locF 𝔭 M₂) 𝔭 J x) *
          Ideal.absNorm 𝔭 ^ vd h (locF 𝔭 M₁) 𝔭 *
          (autSub h (locF 𝔭 M₂)).relIndex (autSub h (locF 𝔭 M₁)) *
          (autSub h (locF 𝔭 M₁) ⊓ fixS x).relIndex (autSub h (locF 𝔭 M₂) ⊓ fixS x) := by
  set A₁ := locF 𝔭 M₁ with hA₁
  set A₂ := locF 𝔭 M₂ with hA₂
  set C := autSub h A₁ ⊓ autSub h A₂ with hC
  set B := A₁ ⊓ A₂ with hB
  obtain ⟨j₁, hj₁⟩ := exists_congr_mem_autSub h hM₁ hM₂ h𝔭
  obtain ⟨j₂, hj₂⟩ := exists_congr_mem_autSub h hM₂ hM₁ h𝔭
  obtain ⟨r₁, hr₁⟩ := exists_pow_smul_le hM₁ hM₂ h𝔭
  obtain ⟨r₂, hr₂⟩ := exists_pow_smul_le hM₂ hM₁ h𝔭
  have hr₁' : ((extP K 𝔭) ^ r₁ • A₁ : Submodule (𝓞 K) V) ≤ B := le_inf Submodule.smul_le_right hr₁
  have hr₂' : ((extP K 𝔭) ^ r₂ • A₂ : Submodule (𝓞 K) V) ≤ B := le_inf hr₂ Submodule.smul_le_right
  have hlA₁ : locF 𝔭 A₁ = A₁ := LocalizedFibreSets.locF_idem 𝔭 M₁
  have hlA₂ : locF 𝔭 A₂ = A₂ := LocalizedFibreSets.locF_idem 𝔭 M₂
  have hlB : locF 𝔭 B = B := locF_inf h𝔭 hlA₁ hlA₂
  have hCB : ∀ g ∈ C, Formalism.HermitianLatticesTheory.gmap g B = B := by
    rintro g ⟨hg1, hg2⟩
    have e : Formalism.HermitianLatticesTheory.gmap g B = Formalism.HermitianLatticesTheory.gmap g A₁ ⊓ Formalism.HermitianLatticesTheory.gmap g A₂ :=
      Submodule.map_inf _ g.injective
    rw [e, hg1.2, hg2.2]
  filter_upwards [eventually_ge_atTop (4 * vF 𝔭 n + eA h A₁ 𝔭 + 1 + (4 * vF 𝔭 n + eA h A₂ 𝔭 + 1) +
    (j₁ + j₂ + 2 * vF 𝔭 n))] with J hJ
  have hJ₁ : 4 * vF 𝔭 n + eA h A₁ 𝔭 + 1 ≤ J := by omega
  have hJ₂ : 4 * vF 𝔭 n + eA h A₂ 𝔭 + 1 ≤ J := by omega
  have hΓ₁ : ∀ g ∈ autSub h A₁, (∀ z ∈ A₁,
      g z - z ∈ ((extP K 𝔭) ^ (J - 2 * vF 𝔭 n) • A₁ : Submodule (𝓞 K) V)) → g ∈ C :=
    fun g hg hz => ⟨hg, hj₁ _ (by omega) g hg hz⟩
  have hΓ₂ : ∀ g ∈ autSub h A₂, (∀ z ∈ A₂,
      g z - z ∈ ((extP K 𝔭) ^ (J - 2 * vF 𝔭 n) • A₂ : Submodule (𝓞 K) V)) → g ∈ C :=
    fun g hg hz => ⟨hj₂ _ (by omega) g hg hz, hg⟩
  filter_upwards [cnt_tube_refine hK hF hs hd hM₁ hM₁i h𝔭 hn hx₁ hx (J := J) hJ₁
      (C := C) inf_le_left hΓ₁ (B := B) inf_le_left hr₁' (le_refl J),
    cnt_tube_refine hK hF hs hd hM₂ hM₂i h𝔭 hn hx₂ hx (J := J) hJ₂
      (C := C) inf_le_right hΓ₂ (B := B) inf_le_right hr₂' (le_refl J),
    eventually_ge_atTop (J + r₁ + r₂)] with k hk₁ hk₂ hk
  have m₁ := cnt_tube_mul hK hF hs hd hM₁ hM₁i h𝔭 hn hx₁ hx (J := J) (k := k) hJ₁ (by omega)
    (C := C) inf_le_left hΓ₁
  have m₂ := cnt_tube_mul hK hF hs hd hM₂ hM₂i h𝔭 hn hx₂ hx (J := J) (k := k) hJ₂ (by omega)
    (C := C) inf_le_right hΓ₂
  rw [← hA₁] at m₁ hk₁
  rw [← hA₂] at m₂ hk₂
  rw [hk₁] at m₁
  rw [hk₂] at m₂

  have hΩB : tube C B 𝔭 J x ⊆ B := by
    rintro y ⟨g, hg, hy⟩
    have h1 : g x ∈ B := DA.apply_mem (hCB g hg) ⟨hx₁, hx₂⟩
    have := add_mem (Submodule.smul_le_right hy) h1
    rwa [sub_add_cancel] at this
  have hst : ∀ (A : Submodule (𝓞 K) V) (r : ℕ), ((extP K 𝔭) ^ r • A : Submodule (𝓞 K) V) ≤ B →
      J + r ≤ k → ∀ y ∈ tube C B 𝔭 J x, ∀ z ∈ ((extP K 𝔭) ^ k • A : Submodule (𝓞 K) V),
        y + z ∈ tube C B 𝔭 J x := by
    rintro A r hr hrk y ⟨g, hg, hy⟩ z hz
    refine ⟨g, hg, ?_⟩
    rw [add_sub_right_comm]
    refine add_mem hy ?_
    have h2 := pow_smul_anti 𝔭 A hrk hz
    rw [pow_add, mul_smul] at h2
    exact Submodule.smul_mono le_rfl hr h2
  have hle : ∀ (A : Submodule (𝓞 K) V) (r : ℕ), ((extP K 𝔭) ^ r • A : Submodule (𝓞 K) V) ≤ B →
      r ≤ k → ((extP K 𝔭) ^ k • A : Submodule (𝓞 K) V) ≤ B :=
    fun A r hr hrk => (pow_smul_anti 𝔭 A hrk).trans hr
  have hfinB := finite_quot_inf hM₁ hM₂ h𝔭 k
  have s₁ := cnt_sub hF (h := h) h𝔭 hlA₁ hlB (GoodPrimeTerms.isIntegralAt_locF h𝔭.isPrime hF hM₁i) inf_le_left
    (hle A₁ r₁ hr₁' (by omega)) hfinB n hΩB (hst A₁ r₁ hr₁' (by omega))
  have s₂ := cnt_sub hF (h := h) h𝔭 hlA₂ hlB (GoodPrimeTerms.isIntegralAt_locF h𝔭.isPrime hF hM₂i) inf_le_right
    (hle A₂ r₂ hr₂' (by omega)) hfinB n hΩB (hst A₂ r₂ hr₂' (by omega))
  have i0 := card_quot_inf_ne_zero hM₁ hM₂ h𝔭
  have im := card_quot_inf_mul hK hF hs hd hM₁ hM₁i hM₂ hM₂i h𝔭
  rw [← hA₁, ← hA₂, ← hB] at i0 im
  have hq : Ideal.absNorm 𝔭 ≠ 0 := (reductionMapsOfForms.absNorm_pos h𝔭).ne'

  have e1 : C.relIndex (autSub h A₁) = (autSub h A₂).relIndex (autSub h A₁) := by
    rw [hC, Subgroup.inf_relIndex_left]
  have e2 : C.relIndex (autSub h A₂) = (autSub h A₁).relIndex (autSub h A₂) := by
    rw [hC, Subgroup.inf_relIndex_right]
  have e3 : C.relIndex (autSub h A₁ ⊓ fixS x) =
      (autSub h A₂ ⊓ fixS x).relIndex (autSub h A₁ ⊓ fixS x) := by
    rw [← Subgroup.inf_relIndex_right C, ← Subgroup.inf_relIndex_right (autSub h A₂ ⊓ fixS x)]
    congr 1
    rw [hC]
    ac_rfl
  have e4 : C.relIndex (autSub h A₂ ⊓ fixS x) =
      (autSub h A₁ ⊓ fixS x).relIndex (autSub h A₂ ⊓ fixS x) := by
    rw [← Subgroup.inf_relIndex_right C, ← Subgroup.inf_relIndex_right (autSub h A₁ ⊓ fixS x)]
    congr 1
    rw [hC]
    ac_rfl
  rw [e1, e3] at m₁
  rw [e2, e4] at m₂
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mul_ne_zero i0 (pow_ne_zero (vd h A₁ 𝔭) hq)))
  generalize cnt h A₁ 𝔭 k n (tube (autSub h A₁) A₁ 𝔭 J x) = E₁ at *
  generalize cnt h A₂ 𝔭 k n (tube (autSub h A₂) A₂ 𝔭 J x) = E₂ at *
  generalize cnt h A₁ 𝔭 k n (tube C B 𝔭 J x) = D₁ at *
  generalize cnt h A₂ 𝔭 k n (tube C B 𝔭 J x) = D₂ at *
  generalize cnt h B 𝔭 k n (tube C B 𝔭 J x) = W at *
  generalize Nat.card (↥A₁ ⧸ B.submoduleOf A₁) = i₁ at *
  generalize Nat.card (↥A₂ ⧸ B.submoduleOf A₂) = i₂ at *
  generalize Ideal.absNorm 𝔭 ^ vd h A₁ 𝔭 = Q₁ at *
  generalize Ideal.absNorm 𝔭 ^ vd h A₂ 𝔭 = Q₂ at *
  generalize (autSub h A₂).relIndex (autSub h A₁) = a at *
  generalize (autSub h A₁).relIndex (autSub h A₂) = b at *
  generalize (autSub h A₂ ⊓ fixS x).relIndex (autSub h A₁ ⊓ fixS x) = a' at *
  generalize (autSub h A₁ ⊓ fixS x).relIndex (autSub h A₂ ⊓ fixS x) = b' at *
  calc i₁ * Q₁ * (E₁ * Q₂ * b * a') = (E₁ * a') * i₁ * Q₁ * Q₂ * b := by ring
    _ = a * (i₁ * D₁) * Q₁ * Q₂ * b := by rw [m₁]; ring
    _ = a * (i₂ * D₂) * Q₁ * Q₂ * b := by rw [← s₁, s₂]
    _ = (b * D₂) * a * Q₁ * (i₂ * Q₂) := by ring
    _ = (E₂ * b') * a * Q₁ * (i₁ * Q₁) := by rw [← m₂, ← im]
    _ = i₁ * Q₁ * (E₂ * Q₁ * a * b') := by ring
end Formalism.HermitianLattices.Ext.L3.LIOrb
