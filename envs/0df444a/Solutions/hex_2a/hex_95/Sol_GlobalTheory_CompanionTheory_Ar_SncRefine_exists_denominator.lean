-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncRefine.exists_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:48:52.784134+00:00
-- url     : https://prove2.me/submissions/c7196198-7acd-412d-a634-2ccad3c58b3e

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
import Definitions.hex_b2.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoords
import Theorems.hex_f9.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_SncRefine_seg_ratio_mem
import Theorems.hex_48.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_SncRefine_exists_seg_ratio
import Theorems.hex_4e.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_SncRefine_exists_nat_mul_mem_adjoin
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_30.hex_83.Thm_GlobalTheory_T_prime_chart_existsUnique_point
import Theorems.hex_f5.hex_5a.Thm_GlobalTheory_T_regAt_iff_chart_localization
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncRefine
namespace GlobalTheory.CompanionTheory.Ar.SncRefine
theorem _root_.solution {X X' : Scheme.{0}} {Ω : Type} [Field Ω] [CharZero Ω]
    {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω) ⟶ X'} (g : X' ⟶ X)
    {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
    {K' : Type} [Fintype K'] {J' : K' → Type} {y' : (Σ k, J' k) → Ω}
    (bk : K → K') (bx : ∀ k, J k ≃ J' (bk k))
    (hspec : ∀ q : X, genPt ξ ⤳ q)
    (tie : CoordTie ℤ ξ (seg y)) (tie' : CoordTie ℤ ξ' (seg y'))
    (hy : ∀ k a, y' ⟨bk k, bx k a⟩ = y ⟨k, a⟩)
    (hreg : ∀ q' : Cpt ξ', (∀ r : ℕ, r.Prime → ¬ InFibre ξ' r q') → ∀ h : genPt ξ ⤳ g q'.1,
      regAt ξ' q' = regAt ξ ⟨g q'.1, h⟩)
    (c' : (k : K') → J' k) (hc' : ∀ k, y' ⟨k, c' k⟩ ≠ 0) (c : (k : K) → J k)
    (hcc : ∀ k, bx k (c k) = c' (bk k))
    {f : Ω} (hf : f ∈ Algebra.adjoin ℚ (Set.range (bratio y c))) (hf0 : f ≠ 0)
    {S S' : Subalgebra ℚ Ω} (hS : S = Algebra.adjoin ℚ (insert f⁻¹ (Set.range (bratio y c))))
    (hS' : S' = Algebra.adjoin ℚ (insert f⁻¹ (Set.range (bratio y' c')))) (hle : S ≤ S')
    (q : Ideal S') (hq : q.IsPrime) (t : S') :
    ∃ u v : S, Subalgebra.inclusion hle u ∉ q ∧ (v : Ω) = (u : Ω) * t := by
  have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => by
    rw [← hy, hcc]
    exact hc' _
  have hxc' : seg y' c' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hc' k
  have hxc : seg y c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hc k
  have hrat : ∀ p : Σ k, J k, bratio y c p = bratio y' c' ⟨bk p.1, bx p.1 p.2⟩ := fun p => by
    simp only [bratio]
    rw [hy p.1 p.2, ← hcc p.1, hy]
  let B' : Subalgebra ℤ Ω := Algebra.adjoin ℤ (Set.range fun d => seg y' d / seg y' c')
  let B : Subalgebra ℤ Ω := Algebra.adjoin ℤ (Set.range fun d => seg y d / seg y c)
  have hblk' : ∀ p, bratio y' c' p ∈ B' := fun p => by
    obtain ⟨d, hd⟩ := exists_seg_ratio y' c' hc' p
    rw [hd]
    exact Algebra.subset_adjoin ⟨d, rfl⟩
  have hblk : ∀ p, bratio y c p ∈ B' := fun p => by
    rw [hrat]
    exact hblk' _
  have hBB' : B ≤ B' := Algebra.adjoin_le (by
    rintro _ ⟨d, rfl⟩
    exact seg_ratio_mem y c B'.toSubring hblk d)
  have hrS' : ∀ p, bratio y' c' p ∈ S' := fun p => by
    rw [hS']
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨p, rfl⟩)
  have hrS : ∀ p, bratio y c p ∈ S := fun p => by
    rw [hS]
    exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨p, rfl⟩)
  have hB'S' : ∀ b ∈ B', b ∈ S' := fun b hb => by
    have h : B' ≤ S'.restrictScalars ℤ := Algebra.adjoin_le (by
      rintro _ ⟨d, rfl⟩
      exact seg_ratio_mem y' c' S'.toSubring hrS' d)
    exact h hb
  have hBS : ∀ b ∈ B, b ∈ S := fun b hb => by
    have h : B ≤ S.restrictScalars ℤ := Algebra.adjoin_le (by
      rintro _ ⟨d, rfl⟩
      exact seg_ratio_mem y c S.toSubring hrS d)
    exact h hb
  let φ : B' →+* S' := (B'.val : B' →+* Ω).codRestrict S' fun b => hB'S' b b.2
  haveI := hq
  obtain ⟨p', ⟨hpc, hpu⟩, -⟩ := GlobalTheory.T.prime_chart_existsUnique_point X' Ω ξ' ℤ _ (seg y') tie' c' hxc' (q.comap φ) inferInstance
  have hu' : ∀ b (hb : b ∈ B'), (⟨b, hB'S' b hb⟩ : S') ∉ q ↔ unitAt ξ' p' b := fun b hb => hpu ⟨b, hb⟩
  have hnot : ∀ (b b' : Ω) (hb : b ∈ S') (hb' : b' ∈ S'), b * b' = 1 → (⟨b, hb⟩ : S') ∉ q :=
    fun b b' hb hb' h hmem => hq.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (IsUnit.of_mul_eq_one ⟨b', hb'⟩ (Subtype.ext h)))
  have hinvS' : ∀ n : ℕ, (n : Ω)⁻¹ ∈ S' := fun n => by
    have := S'.algebraMap_mem ((n : ℚ)⁻¹)
    simpa using this
  have hnat : ∀ n : ℕ, n ≠ 0 → unitAt ξ' p' (n : Ω) := fun n hn =>
    (hu' _ (natCast_mem B' n)).1 (hnot _ _ _ (hinvS' n) (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)))
  have hchar : ∀ r : ℕ, r.Prime → ¬ InFibre ξ' r p' := fun r hr h => h (hnat r hr.ne_zero)
  have hR : regAt ξ' p' = regAt ξ ⟨g p'.1, hspec _⟩ := hreg p' hchar (hspec _)
  have hB'reg : ∀ b ∈ B', b ∈ regAt ξ' p' := fun b hb => (tie'.ring c' hxc' b).1 hb p' hpc
  have hratreg : ∀ a : ℚ, algebraMap ℚ Ω a ∈ regAt ξ' p' := fun a => by
    have h : algebraMap ℚ Ω a = (a.num : Ω) * (a.den : Ω)⁻¹ := by
      rw [eq_ratCast, Rat.cast_def, div_eq_mul_inv]
    rw [h]
    exact mul_mem (intCast_mem _ _) (hnat _ a.den_ne_zero).2.2
  have hfS' : f ∈ S' := by
    have h : Algebra.adjoin ℚ (Set.range (bratio y c)) ≤ S' := Algebra.adjoin_le (by
      rintro _ ⟨p, rfl⟩
      exact hB'S' _ (hblk p))
    exact h hf
  have hfinvS' : f⁻¹ ∈ S' := by
    rw [hS']
    exact Algebra.subset_adjoin (Set.mem_insert _ _)
  obtain ⟨N, hN, hNf⟩ := exists_nat_mul_mem_adjoin hf
  have hNfB' : (N : Ω) * f ∈ B' := by
    have h : Algebra.adjoin ℤ (Set.range (bratio y c)) ≤ B' := Algebra.adjoin_le (by
      rintro _ ⟨p, rfl⟩
      exact hblk p)
    exact h hNf
  have hN0 : (N : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hfu : unitAt ξ' p' ((N : Ω) * f) := (hu' _ hNfB').1 (hnot _ ((N : Ω)⁻¹ * f⁻¹) _
    (mul_mem (hinvS' N) hfinvS') (by field_simp))
  have hfinv : f⁻¹ ∈ regAt ξ' p' := by
    have h := mul_mem (natCast_mem (regAt ξ' p') N) hfu.2.2
    have h2 : (N : Ω) * ((N : Ω) * f)⁻¹ = f⁻¹ := by field_simp
    rwa [h2] at h
  let T : Subalgebra ℚ Ω := { (regAt ξ' p').toSubsemiring with algebraMap_mem' := hratreg }
  have hS'T : S' ≤ T := by
    rw [hS']
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | ⟨p, rfl⟩)
    · exact hfinv
    · exact hB'reg _ (hblk' p)
  have ht : (t : Ω) ∈ regAt ξ ⟨g p'.1, hspec _⟩ := hR ▸ hS'T t.2
  have hp : InChart ξ (seg y) c ⟨g p'.1, hspec _⟩ :=
    ⟨hxc, fun d => hR ▸ hB'reg _ (hBB' (Algebra.subset_adjoin ⟨d, rfl⟩))⟩
  obtain ⟨s, hs, hsu, hst⟩ := (GlobalTheory.T.regAt_iff_chart_localization X Ω ξ ℤ _ (seg y) tie c _ hp t).1 ht
  refine ⟨⟨s, hBS s hs⟩, ⟨s * t, hBS _ hst⟩, ?_, rfl⟩
  have hsu' : unitAt ξ' p' s := by
    unfold unitAt at *
    rw [hR]
    exact hsu
  exact (hu' s (hBB' hs)).2 hsu'
end GlobalTheory.CompanionTheory.Ar.SncRefine
