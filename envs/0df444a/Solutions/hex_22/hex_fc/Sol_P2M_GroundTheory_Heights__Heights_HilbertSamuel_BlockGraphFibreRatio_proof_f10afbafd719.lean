-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_proof_f10afbafd719
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:49:58.303758+00:00
-- url     : https://prove2.me/submissions/311eb45d-d8ba-47ba-9121-ff628eb1f272

import Mathlib
import Definitions.hex_52.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphFibreRatio
import Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockGraphFibreRatio
import Theorems.hex_5a.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_aeval_smul_of_isMultiHomog_645d263f6335
import Theorems.hex_67.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_aeval_eq_zero_of_mem_5c1495202c51
import Theorems.hex_13.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_isMultiHomog_X_be1bed0839b7
import Theorems.hex_00.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_graphMap_rename_inlV_062464da3d70
import Theorems.hex_d8.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_mem_iff_aeval_inl_d14f9e59d513
import Theorems.hex_17.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockGraphFibreRatio_graphMap_nForm_e685acc6d41b
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
import Theorems.hex_cf.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mConeMap_eq_of_isMultiHomog_e20c57d5fac0
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c0.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open BlockGraphFibreRatio
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace BlockGraphFibreRatio
theorem _root_.solution : BlockGraphFibreRatio.Statement := by
  intro D K _ _ ι _ Ω _ _ κ _ y k₀ M N x hy hB hI G k i j hj
  classical
  set z : (Σ k, ι k) → G.Φ' := fun p => G.x' (inlV p) with hzdef
  have hmem := mem_iff_aeval_inl G
  rw [← hzdef] at hmem
  change z ⟨k, j⟩ ≠ 0 at hj
  change z ⟨k, i⟩ / z ⟨k, j⟩ ∈ _

  have hyj : aeval y (X ⟨k, j⟩ : MRing ι) ≠ 0 := by
    intro h0
    refine hj ?_
    have h1 : (X ⟨k, j⟩ : MRing ι) ∈ mCoordIdeal y := by
      show mConeMap y _ = 0
      rw [ProjLine.mConeMap_eq_of_isMultiHomog y (isMultiHomog_X k j), h0, map_zero, zero_mul]
    simpa using (hmem _).1 h1

  obtain ⟨n, g', h', hg', hh', hh0, hgh⟩ :=
    hB (blockDeg k 1) (X ⟨k, i⟩) (X ⟨k, j⟩) (isMultiHomog_X k i) (isMultiHomog_X k j) hyj
  have hF : (X ⟨k, i⟩ * h' - g' * X ⟨k, j⟩ : MRing ι) ∈ mCoordIdeal y := by
    show mConeMap y _ = 0
    rw [map_sub, map_mul, map_mul, ProjLine.mConeMap_eq_of_isMultiHomog y hh',
      ProjLine.mConeMap_eq_of_isMultiHomog y hg', ProjLine.mConeMap_eq_of_isMultiHomog y (isMultiHomog_X k i),
      ProjLine.mConeMap_eq_of_isMultiHomog y (isMultiHomog_X k j)]
    calc _ = C (aeval y (X ⟨k, i⟩ : MRing ι) * aeval y h' - aeval y g' * aeval y (X ⟨k, j⟩ : MRing ι)) *
          ((∏ k', X k' ^ blockDeg k 1 k') * ∏ k', X k' ^ blockDeg k₀ n k') := by
          rw [map_sub, map_mul, map_mul]
          ring
      _ = 0 := by rw [hgh, sub_self, map_zero, zero_mul]
  have hz := (hmem _).1 hF
  simp only [map_sub, map_mul, aeval_X] at hz
  have hh'z : aeval z h' ≠ 0 := fun h0 => hh0 (aeval_eq_zero_of_mem ((hmem h').2 h0))
  have hratio : z ⟨k, i⟩ / z ⟨k, j⟩ = aeval z g' / aeval z h' := by
    rw [div_eq_div_iff hj hh'z]
    linear_combination hz

  obtain ⟨l, hl⟩ := hy.2.1.2.2 k₀
  have hzl : z ⟨k₀, l⟩ ≠ 0 := fun h0 => hl ((hmem _).2 (by simpa using h0))
  have hw : ∀ a, aeval G.x' (nForm k₀ N a) = algebraMap G.Φ G.Φ' (∑ q, (N a q : G.Φ) * G.x q) := by
    intro a
    simp [nForm, G.compat]
  have hker : ∀ f, aeval G.x' f = 0 ↔ graphMap (mCoordIdeal y) (blockForms k₀ M) f = 0 := by
    intro f
    rw [← RingHom.mem_ker, G.genericFibre_ker_target, graphIdeal, RingHom.mem_ker]
  have hwl : aeval G.x' (nForm k₀ N l) ≠ 0 := by
    intro h0
    rw [hker, graphMap_nForm hI] at h0
    have h1 := congrArg (MvPolynomial.coeff (Finsupp.single () 1)) h0
    rw [coeff_C_mul, coeff_X, if_pos rfl, mul_one, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact hl h1
  have hcross : ∀ a, aeval G.x' (nForm k₀ N a) * z ⟨k₀, l⟩ = z ⟨k₀, a⟩ * aeval G.x' (nForm k₀ N l) := by
    intro a
    have hX : ∀ p : Σ k, ι k, graphMap (mCoordIdeal y) (blockForms k₀ M) (X (inlV p)) =
        C (Ideal.Quotient.mk (mCoordIdeal y) (X p)) := fun p => by
      rw [← rename_X, graphMap_rename_inlV]
    have h0 := (hker (nForm k₀ N a * X (inlV ⟨k₀, l⟩) - X (inlV ⟨k₀, a⟩) * nForm k₀ N l)).2 (by
      rw [map_sub, map_mul, map_mul, graphMap_nForm hI, graphMap_nForm hI, hX, hX]
      ring)
    rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
    exact h0
  set c := aeval G.x' (nForm k₀ N l) / z ⟨k₀, l⟩ with hcdef
  have hc : c ≠ 0 := div_ne_zero hwl hzl
  have hwc : ∀ a, aeval G.x' (nForm k₀ N a) = c * z ⟨k₀, a⟩ := by
    intro a
    rw [hcdef, div_mul_eq_mul_div, eq_div_iff hzl, hcross a, mul_comm]

  let s : K → G.Φ' := fun k' => if k' = k₀ then c else 0
  have hs : ∀ f : MRing ι, IsMultiHomog f (blockDeg k₀ n) →
      aeval (fun p => s p.1 * z p) f = c ^ n * aeval z f := by
    intro f hf
    rw [aeval_smul_of_isMultiHomog z s hf, Finset.prod_eq_single k₀]
    · simp [s, blockDeg]
    · intro b _ hb
      simp [s, blockDeg, hb]
    · simp
  have hex : ∀ p : Σ k, ι k, ∃ a : G.Φ, algebraMap G.Φ G.Φ' a = s p.1 * z p := by
    rintro ⟨k', a⟩
    by_cases hk : k' = k₀
    · subst hk
      exact ⟨_, ((hw a).symm.trans (hwc a)).trans (by simp [s])⟩
    · exact ⟨0, by simp [s, hk]⟩
  choose u hu using hex
  have hmap : ∀ f : MRing ι, aeval (fun p => s p.1 * z p) f = algebraMap G.Φ G.Φ' (aeval u f) := by
    intro f
    have hfun : (fun p => s p.1 * z p) = algebraMap G.Φ G.Φ' ∘ u := funext fun p => (hu p).symm
    rw [hfun, aeval_algebraMap_apply]
  refine RingHom.mem_range.2 ⟨aeval u g' / aeval u h', ?_⟩
  rw [map_div₀, ← hmap, ← hmap, hs g' hg', hs h' hh', hratio, mul_div_mul_left _ _ (pow_ne_zero n hc)]
end BlockGraphFibreRatio
end GroundTheory.Heights₂.Heights.HilbertSamuel
