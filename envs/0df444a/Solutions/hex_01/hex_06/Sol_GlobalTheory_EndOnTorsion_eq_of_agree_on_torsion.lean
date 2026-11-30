-- Prove2me | solution 1 for GlobalTheory.EndOnTorsion.eq_of_agree_on_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:04:48.725278+00:00
-- url     : https://prove2.me/submissions/10816029-a8bc-4d33-9853-0d0894448689

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_15.hex_f8.Thm_GlobalTheory_EndOnTorsion_IsLocus_exists_sec
import Theorems.hex_8b.hex_20.Thm_GlobalTheory_EndOnTorsion_exists_isLocus_sum
import Theorems.hex_5b.hex_cb.Thm_GlobalTheory_EndOnTorsion_le_minor_iff
import Theorems.hex_9b.hex_95.Thm_GlobalTheory_EndOnTorsion_point_eq_of_minors
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_14.hex_4f.Thm_GlobalTheory_veryAmple_lbPow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero
namespace GlobalTheory.EndOnTorsion
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] (hA : AmpleSt) (hN : MulNSt)
    (P P' : PolAV (Sp K)) {d M : ℕ} (hM : (M : K) ≠ 0) (hg : 1 ≤ P.g) (hd : 4 ^ P.g * P.g.factorial * d < M ^ 2)
    (hZ : ∀ s : (lbPow P.L (4 * d)).Sec, (∃ j, s.f j ≠ 0) →
      Nat.card {x : baseOver (Sp K) ⟶ P.A // x ^ M = 1 ∧ ¬ ⊤ ≤ x.left ⁻¹ᵁ nonzeroLocus s} ≤
        4 ^ P.g * P.g.factorial * d * M ^ (2 * P.g - 2))
    (f f' : P.A ⟶ P'.A) {I : Type} [Fintype I] (h : I → (P.A.left ⟶ P'.A.left))
    (hsum : pull f.left (4 • cls P'.L P'.isLB) + pull f'.left (4 • cls P'.L P'.isLB) +
      ∑ k, pull (h k) (4 • cls P'.L P'.isLB) = (4 * d) • cls P.L P.isLB)
    (hf : ∀ x : baseOver (Sp K) ⟶ P.A, x ^ M = 1 → x ≫ f = x ≫ f') : f = f' := by
  have := polAV_isIntegral_of_isAlgClosed K P
  have := P'.isAb.proper
  obtain ⟨m, s, hcov, hs⟩ := veryAmple_lbPow hA K P' 4 le_rfl
  choose haff r hr hgen using hs
  have hL := isLB_lbPow P'.isLB 4
  have hchart : ∀ {F : Type} [Field F] (x : Sp F ⟶ P'.A.left), ∃ k, ⊤ ≤ x ⁻¹ᵁ (lbPow P'.L 4).U k := fun {F} _ x => by
    obtain ⟨k, hk⟩ := exists_chart hL (x (default : PrimeSpectrum F))
    exact ⟨k, (TorsionZero.top_le_iff x _).2 hk⟩
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun e => hM (by rw [e, Nat.cast_zero])
  have hcard := (hN (Sp K) P M hM1).2.2.2.2 K (𝟙 _) hM
  rw [← cls_lbPow P'.isLB 4 hL, ← cls_lbPow P.isLB _ (isLB_lbPow P.isLB _)] at hsum
  obtain ⟨W, hW, hloc⟩ := exists_isLocus_sum hL s hcov h (genericPoint P.A.left) Finset.univ
  have hmin : ∀ i j, genericPoint P.A.left ∉ nonzeroLocus (minor f.left f'.left (s i) (s j)) := fun i j hij => by
    have h₁ : IsLocus (pull f.left (cls _ hL) + pull f'.left (cls _ hL))
        (nonzeroLocus (minor f.left f'.left (s i) (s j))) :=
      ⟨_, isLB_tens (pull_isLB hL _) (pull_isLB hL _), _, rfl, rfl⟩
    have h₂ := h₁.add hloc
    rw [hsum] at h₂
    obtain ⟨u, hu⟩ := h₂.exists_sec
    have h₃ : genericPoint P.A.left ∈ nonzeroLocus u := by rw [hu]; exact ⟨hij, hW⟩
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 h₃
    have h₄ := hZ u ⟨k, fun e => by rw [e, Scheme.basicOpen_zero] at hk; exact hk⟩
    have h₅ : ∀ x : baseOver (Sp K) ⟶ P.A, x ^ M = 1 → ¬ ⊤ ≤ x.left ⁻¹ᵁ nonzeroLocus u := fun x hx hx' => by
      obtain ⟨k, hk⟩ := hchart (F := K) (x ≫ f).left
      rw [hu] at hx'
      exact (le_minor_iff f.left f'.left (s i) (s j) (F := K) x.left (x := (x ≫ f).left) (x' := (x ≫ f).left) rfl
        (congrArg (·.left) (hf x hx)).symm k k hk hk).1 (fun y hy => (hx' hy).1) (mul_comm _ _)
    have e : M ^ (2 * P.g) = M ^ 2 * M ^ (2 * P.g - 2) := by rw [← pow_add]; congr 1; omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x => and_iff_left_of_imp (h₅ x)), hcard, e] at h₄
    exact absurd (Nat.le_of_mul_le_mul_right h₄ (pow_pos hM1 _)) (not_le.2 hd)
  let F : Type := P.A.left.residueField (genericPoint P.A.left)
  let z : Sp F ⟶ P.A.left := P.A.left.fromSpecResidueField (genericPoint P.A.left)
  have hz : ∀ y, z y = genericPoint P.A.left := fun y => Scheme.fromSpecResidueField_apply _ y
  have : IsDominant z := ⟨(genericPoint_spec P.A.left).def.ge |> fun e => dense_iff_closure_eq.2 (top_unique
    (e.trans (closure_mono (Set.singleton_subset_iff.2 ⟨(default : PrimeSpectrum F), hz _⟩))))⟩
  have hw : f.left ≫ P'.A.hom = f'.left ≫ P'.A.hom := (Over.w f).trans (Over.w f').symm
  obtain ⟨k, hk⟩ := hchart (z ≫ f.left)
  obtain ⟨k', hk'⟩ := hchart (z ≫ f'.left)
  refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated P'.A.hom hw z
    (point_eq_of_minors P'.A.hom s hcov haff r hr hgen _ _ (by rw [Category.assoc, Category.assoc, hw]) k k' hk hk'
      fun i j => ?_))
  by_contra hne
  exact hmin i j (hz _ ▸ (TorsionZero.top_le_iff z _).1
    ((le_minor_iff f.left f'.left (s i) (s j) z rfl rfl k k' hk hk').2 hne))
end GlobalTheory.EndOnTorsion
