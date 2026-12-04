-- Prove2me | solution 1 for GlobalTheory.CompHS.Cartier.iSup_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:22:50.791045+00:00
-- url     : https://prove2.me/submissions/0f20783c-532d-49f4-96c8-6e5e93a43ce0

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Theorems.hex_1f.hex_5b.Thm_GlobalTheory_CompHS_Cartier_isLB_moving
import Theorems.hex_b2.hex_ee.Thm_GlobalTheory_CompHS_Cartier_germ_lift
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_c3.hex_15.Thm_GlobalTheory_Vanishing_isUnit_ger_iff
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0
open GlobalTheory.Adelic (cutIdeal mem_support_cutIdeal)
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable {p : Y ⟶ Sp k} {B : LB Y} (hB : B.IsLB)
variable {hB} {W : Submodule k (H0 p B ⊤)} {r : T ⟶ Y} (Δ : Cartier ((baseIdeal hB W).comap r))
open GlobalTheory.CompHS.Cartier
namespace GlobalTheory.CompHS.Cartier
theorem _root_.solution {ι : Type} {v : ι → W} (hv : Submodule.span k (Set.range v) = ⊤) :
    ⨆ i, nonzeroLocus (toSec (Δ.lift (v i))) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  rw [Opens.mem_iSup]
  obtain ⟨j, hj⟩ := exists_chart Δ.isLB_moving z
  have hG : ∀ w : W, ger z hj.2 (Δ.t.f j.2) * germ j z (memTop z) hj (Δ.lift w) =
      germ j.1 z (memTop z) hj.1 (H0.pull r le_top w.1) := fun w => Δ.germ_lift w j z hj
  let J : Ideal (T.presheaf.stalk z) := Ideal.span (Set.range fun i => germ j z (memTop z) hj (Δ.lift (v i)))
  have hJ : ∀ w : W, germ j z (memTop z) hj (Δ.lift w) ∈ J := by
    intro w
    have hw : w ∈ Submodule.span k (Set.range v) := by rw [hv]; exact Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Ideal.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero, map_zero]; exact J.zero_mem
    | add a b _ _ ha hb => rw [map_add, map_add]; exact J.add_mem ha hb
    | smul c a _ ha => rw [map_smul, germ_smul]; exact J.mul_mem_left _ ha
  have hT : ger z hj.2 (Δ.t.f j.2) ∈
      Ideal.span (Set.range fun s : W => germ j.1 z (memTop z) hj.1 (H0.pull r le_top s.1)) := by
    rw [← stalkId_comap_baseIdeal hB W r j.1 z hj.1, Δ.stalkId_eq j.2 z hj.2]
    exact Ideal.mem_span_singleton_self _
  have hsub : Ideal.span (Set.range fun s : W => germ j.1 z (memTop z) hj.1 (H0.pull r le_top s.1)) ≤
      Ideal.span {ger z hj.2 (Δ.t.f j.2)} * J := by
    rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    show germ j.1 z (memTop z) hj.1 (H0.pull r le_top s.1) ∈ _
    rw [← hG s]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hJ s)
  obtain ⟨x, hx, hx'⟩ := Ideal.mem_span_singleton_mul.1 (hsub hT)
  have hn := Δ.reg j.2 z hj.2
  have h1 : x = 1 := by
    have e : ger z hj.2 (Δ.t.f j.2) * (x - 1) = 0 := by rw [mul_sub, hx', mul_one, sub_self]
    exact sub_eq_zero.1 ((mul_left_mem_nonZeroDivisors_eq_zero_iff hn).1 e)
  have htop : J = ⊤ := (Ideal.eq_top_iff_one _).2 (h1 ▸ hx)
  by_contra hne
  push_neg at hne
  have hle : J ≤ IsLocalRing.maximalIdeal _ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hne i
    rw [← isUnit_ger_iff _ hj, ger_toSec]
    exact hu
  rw [htop] at hle
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hle)
end GlobalTheory.CompHS.Cartier
