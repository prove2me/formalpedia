-- Prove2me | solution 1 for Formalism.L2.SG.Pf.G2.mem_locF_dualIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:00:39.982269+00:00
-- url     : https://prove2.me/submissions/1307b720-35f1-4a7d-8f86-6a50c87f1d25

import Mathlib
import Definitions.hex_bb.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CardQuotSmulTopCongr
import Definitions.hex_0f.hex_77.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AlgebraMapIntCastSmul
import Definitions.hex_14.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocFLeSpanK
import Theorems.hex_b0.hex_c9.Thm_Formalism_L2_SG_Pf_G2_mem_dual_iff
import Theorems.hex_be.hex_5b.Thm_Formalism_L2_SG_Pf_G2_smul_eq_jK
import Theorems.hex_22.hex_02.Thm_Formalism_L2_SG_Pf_G2_coords
import Theorems.hex_b1.hex_94.Thm_Formalism_L2_SG_Pf_G2_mem_B_iff
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d4.hex_08.Thm_Formalism_HermitianLattices_Ext_L3_Cell_InI_zero
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_92.hex_aa.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_add
import Theorems.hex_92.hex_79.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_mul
import Theorems.hex_a8.hex_6f.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_one
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_ee.hex_4d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_zero
import Theorems.hex_15.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_conj
import Theorems.hex_46.hex_8d.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_mem_SP
import Theorems.hex_79.hex_4a.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_zero
import Theorems.hex_8f.hex_09.Thm_Formalism_HermitianLattices_Ext_L3_HU_mem_SP
import Theorems.hex_6f.hex_f3.Thm_Formalism_HermitianLattices_Ext_L3_HU_mem_SP_iff_locF
import Theorems.hex_bb.hex_85.Thm_Formalism_HermitianLattices_Ext_L3_LocF_le_locF
import Theorems.hex_b2.hex_a0.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_le_locF
import Theorems.hex_8c.hex_3d.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_add
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_14.hex_47.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_add
import Theorems.hex_68.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_conj
import Theorems.hex_79.hex_64.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_mul
import Theorems.hex_ff.hex_19.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_one
import Theorems.hex_ef.hex_d5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_add
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_c2.hex_87.Thm_Formalism_L2_SG_Pf_G2_star_jK
import Theorems.hex_5c.hex_90.Thm_P2M_Formalism_L2_SG_Pf_G2_star_jK___e61469dbc055
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero


section
open NumberField Module
noncomputable section
namespace Formalism.L2.SG.Pf.G2
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
private theorem coe_iota_eq_algebraMap_coe (a : 𝓞 F) : jK (ι a) = algebraMap F K (a : F) := by
  rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K, IsScalarTower.algebraMap_apply (𝓞 F) F K]
private theorem jK_iota_ne_zero {a : 𝓞 F} (ha : a ≠ 0) : jK (ι a) ≠ 0 := by
  rw [coe_iota_eq_algebraMap_coe]
  refine (map_ne_zero (algebraMap F K)).mpr ?_
  exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr ha
private theorem jK_ne_zero_of_mem_closure_prime_compl {𝔭 : Ideal (𝓞 F)} {s : 𝓞 K}
    (hs : s ∈ Submonoid.closure {s : 𝓞 K | ∃ t : 𝓞 F, t ∉ 𝔭 ∧ algebraMap (𝓞 F) (𝓞 K) t = s}) :
    jK s ≠ 0 := by
  induction hs using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨t, ht, rfl⟩ := hy
    refine jK_iota_ne_zero ?_
    rintro rfl
    exact ht 𝔭.zero_mem
  | one => simp
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_ne_zero hy hz
private theorem star_jK_eq_of_mem_closure_prime_compl (hF : IsFixF K F) {𝔭 : Ideal (𝓞 F)} {s : 𝓞 K}
    (hs : s ∈ Submonoid.closure {s : 𝓞 K | ∃ t : 𝓞 F, t ∉ 𝔭 ∧ algebraMap (𝓞 F) (𝓞 K) t = s}) :
    star (jK s) = jK s := by
  induction hs using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨t, _, rfl⟩ := hy
    exact star_jK_ι hF t
  | one => simp
  | mul y z _ _ hy hz => rw [map_mul, star_mul', hy, hz]
private theorem star_mem_HU_SP (hF : IsFixF K F) {𝔭 : Ideal (𝓞 F)} [𝔭.IsPrime] {a : K}
    (ha : a ∈ HU.SP K 𝔭) : star a ∈ HU.SP K 𝔭 :=
  HU.InP.conj hF ha
section
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {X : Submodule K V} {L : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)}
  {n : ℕ} {b : Fin n → V} {a : Fin n → 𝓞 F}
variable (hbX : ∀ i, b i ∈ X) (hloc : locF 𝔭 (Submodule.span (𝓞 K) (Set.range b)) = locF 𝔭 L)
  (horth : ∀ i j, i ≠ j → h (b i) (b j) = 0)
  (hdiag : ∀ i, h (b i) (b i) = algebraMap F K ((a i : 𝓞 F) : F)) (ha : ∀ i, a i ≠ 0)
include hbX hloc horth hdiag ha
end
end Formalism.L2.SG.Pf.G2
end
end

set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.G2
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {X : Submodule K V} {L : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)}
  {n : ℕ} {b : Fin n → V} {a : Fin n → 𝓞 F}
variable (hbX : ∀ i, b i ∈ X) (hloc : locF 𝔭 (Submodule.span (𝓞 K) (Set.range b)) = locF 𝔭 L)
  (horth : ∀ i j, i ≠ j → h (b i) (b j) = 0)
  (hdiag : ∀ i, h (b i) (b i) = algebraMap F K ((a i : 𝓞 F) : F)) (ha : ∀ i, a i ≠ 0)
include hbX hloc horth hdiag ha
namespace Formalism.L2.SG.Pf.G2
theorem _root_.solution (hF : IsFixF K F) (h𝔭 : 𝔭.IsMaximal) (hL : IsLatIn X L) (x : V) :
    x ∈ locF 𝔭 (dualIn h X L) ↔ x ∈ X ∧ ∀ i, h (b i) x ∈ HU.SP K 𝔭 := by
  haveI := h𝔭.isPrime
  constructor
  · intro hx
    obtain ⟨s, hs, hsx⟩ := hx
    have hs0 : jK s ≠ 0 := jK_ne_zero_of_mem_closure_prime_compl hs
    obtain ⟨hsX, hsD⟩ := Submodule.mem_inf.mp hsx
    rw [Submodule.restrictScalars_mem, smul_eq_jK] at hsX
    have hxX : x ∈ X := by
      have := X.smul_mem (jK s)⁻¹ hsX
      rwa [smul_smul, inv_mul_cancel₀ hs0, one_smul] at this
    refine ⟨hxX, fun i => ?_⟩
    have hbi : b i ∈ locF 𝔭 L := by
      rw [← hloc]
      exact Formalism.HermitianLattices.Ext.L3.localizedQuotients.le_locF 𝔭 _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨t, ht, htb⟩ := hbi
    have h1 := (mem_dual_iff h L (s • x)).mp hsD _ htb
    rw [smul_eq_jK t, smul_eq_jK s, LinearMap.map_smulₛₗ₂, map_smul, starRingEnd_apply,
      star_jK_eq_of_mem_closure_prime_compl hF ht, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← map_mul] at h1
    rw [HU.mem_SP_iff_locF]
    refine Exists.intro (t * s) ⟨Submonoid.mul_mem _ ht hs, ?_⟩
    rw [Algebra.smul_def]
    exact h1
  · rintro ⟨hxX, hq⟩
    have hgx : ∀ y ∈ L, h y x ∈ HU.SP K 𝔭 := by
      intro y hy
      have hyB : y ∈ locF 𝔭 L := Formalism.HermitianLattices.Ext.L3.localizedQuotients.le_locF 𝔭 L hy
      obtain ⟨hyX, hc⟩ := (mem_B_iff hbX hloc horth hdiag ha h𝔭.isPrime hL y).mp hyB
      rw [coords hbX hloc horth hdiag ha h𝔭.isPrime hL hyX, map_sum, LinearMap.sum_apply]
      refine Subring.sum_mem _ fun i _ => ?_
      rw [LinearMap.map_smulₛₗ₂, starRingEnd_apply, smul_eq_mul]
      exact Subring.mul_mem _ (star_mem_HU_SP hF (hc i)) (hq i)
    obtain ⟨S, hS⟩ := hL.1
    have hex : ∀ g : S, ∃ t : 𝓞 F, t ∉ 𝔭 ∧ ∃ z : 𝓞 K, jK z = jK (ι t) * h g x := fun g =>
      HU.mem_SP.mp (hgx g (hS ▸ Submodule.subset_span g.2))
    choose t ht z hz using hex
    have hT : (∏ g, t g) ∉ 𝔭 := by
      refine Finset.prod_induction t (fun c => c ∉ 𝔭) (fun c d hc hd hcd => ?_) ?_ fun g _ => ht g
      · exact (h𝔭.isPrime.mem_or_mem hcd).elim hc hd
      · exact (Ideal.ne_top_iff_one 𝔭).mp h𝔭.ne_top
    have hgen : ∀ g : S, h g (ι (∏ g', t g') • x) ∈ (1 : Submodule (𝓞 K) K) := by
      intro g
      classical
      rw [smul_eq_jK, map_smul, smul_eq_mul,
        ← Finset.prod_erase_mul Finset.univ t (Finset.mem_univ g), map_mul, map_mul, mul_assoc,
        ← hz g, ← map_mul]
      exact Submodule.mem_one.mpr ⟨_, rfl⟩
    have hdual : ∀ y ∈ L, h y (ι (∏ g', t g') • x) ∈ (1 : Submodule (𝓞 K) K) := by
      intro y hy
      rw [← hS] at hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact hgen ⟨y, hy⟩
      | zero => simp
      | add y w _ _ hy hw =>
        rw [map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ hy hw
      | smul r y _ hy =>
        obtain ⟨r', hr'⟩ := star_jK r
        rw [smul_eq_jK r, LinearMap.map_smulₛₗ₂, starRingEnd_apply, ← hr', smul_eq_mul, ← Algebra.smul_def]
        exact Submodule.smul_mem _ r' hy
    refine Exists.intro (ι (∏ g, t g)) ⟨Submonoid.subset_closure ⟨_, hT, rfl⟩, ?_⟩
    refine Submodule.mem_inf.mpr ⟨?_, (mem_dual_iff h L _).mpr hdual⟩
    rw [Submodule.restrictScalars_mem, smul_eq_jK]
    exact X.smul_mem _ hxX
end Formalism.L2.SG.Pf.G2
