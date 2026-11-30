-- Prove2me | solution 1 for GlobalTheory.ChF.linDat_unram_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:41:32.335631+00:00
-- url     : https://prove2.me/submissions/a49857f4-3e43-44d7-8593-6afca4fd09f1

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_IsEigBasisIff
import Definitions.hex_81.hex_52.Def_ReciprocityTheory_DualLattices_FrobeniusOfGroupDivisorsRank
import Definitions.hex_6b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EigenspaceDimAddSplitExactTranspose
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasLenExistsMonoFp
import Definitions.hex_74.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PadicUnitQuotientPrincipalBasis
import Definitions.hex_77.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_EigenbasisRestrictionSurjectiveEquivariant
import Definitions.hex_84.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TateModuleEigenspaceDimEqLieAlgebraSum
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsEigenIdem
import Definitions.hex_a3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_DualNumberPointPreimageTopOfReduction
import Definitions.hex_b7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PadicPlaceBasisOfIdempotent
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsFreeGenerators
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LinearDataUnramifiedLengthBound
import Theorems.hex_26.hex_28.Thm_GlobalTheory_ChF_cokE_surj_res_quot
import Theorems.hex_bd.hex_f0.Thm_GlobalTheory_ChF_eigB_res_surjective
import Theorems.hex_e0.hex_16.Thm_GlobalTheory_ChF_eigDim_eq_of_basis
import Theorems.hex_ec.hex_2d.Thm_GlobalTheory_ChF_eigDim_tate
import Theorems.hex_7c.hex_d4.Thm_GlobalTheory_ChF_exists_unramData
import Theorems.hex_af.hex_7b.Thm_GlobalTheory_ChF_hasLen_exists_mono_fp
import Theorems.hex_bc.hex_30.Thm_GlobalTheory_EigAdd_eigDim_add_transpose
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d4.hex_c0.Thm_GlobalTheory_LocalFactorFree_exists_free_generators
import Theorems.hex_80.hex_ad.Thm_GlobalTheory_PlaceMono_place_monogenic
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_ce.hex_8b.Thm_ReciprocityTheory_PGsh_Up_lenEx
import Theorems.hex_c1.hex_9a.Thm_ReciprocityTheory_PGsh_Up_summable_geom_p
import Theorems.hex_ae.hex_f1.Thm_ReciprocityTheory_PGsh_Up_tsum_geom_p
import Theorems.hex_2c.hex_95.Thm_ReciprocityTheory_PGsh_Up_u7
import Theorems.hex_74.hex_22.Thm_ReciprocityTheory_PGsh_Up_up_full
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2 GlobalTheory.ChF
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ChF
private theorem ofNat_succ_fin (n : ℕ) [NeZero n] (k : ℕ) :
    Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
  ext
  simp [Fin.add_def, Fin.ofNat]
private theorem exp_bound (p : ℕ) [Fact p.Prime] (h : ℕ) (a b c : ℕ → ℕ) (D : ℕ)
    (hab : ∀ n, a n + b n = h) (hbc : ∀ n, b n ≤ c n) (hD : ∀ n, c n ≤ D) :
    (h : ℝ) / (p - 1) - ∑' n : ℕ, (p : ℝ) ^ (-((n : ℝ) + 1)) * (a n : ℝ) ≤
      ∑' n : ℕ, (p : ℝ) ^ (-((n : ℝ) + 1)) * (c n : ℝ) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have sa := summable_geom_p (p := p) (fun n => (a n : ℝ)) (fun _ => Nat.cast_nonneg _) h
    (fun n => by exact_mod_cast (hab n ▸ Nat.le_add_right _ _ : a n ≤ h))
  have sc := summable_geom_p (p := p) (fun n => (c n : ℝ)) (fun _ => Nat.cast_nonneg _) D
    (fun n => by exact_mod_cast hD n)
  have sh := summable_geom_p (p := p) (fun _ => (h : ℝ)) (fun _ => Nat.cast_nonneg _) h
    (fun _ => le_rfl)
  have e : (h : ℝ) / (p - 1) = ∑' n : ℕ, (p : ℝ) ^ (-((n : ℝ) + 1)) * (h : ℝ) := by
    rw [tsum_mul_right, tsum_geom_p]; ring
  rw [e, ← Summable.tsum_sub sh sa]
  refine Summable.tsum_le_tsum (fun n => ?_) (sh.sub sa) sc
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hp0 _)
  have h1 : (a n : ℝ) + b n = h := by exact_mod_cast hab n
  have h2 : (b n : ℝ) ≤ c n := by exact_mod_cast hbc n
  linarith
private theorem eigDim_le (C : Type) [Field C] {O OE : Type} [CommRing O] [Algebra O C] [CommRing OE]
    {d : ℕ} (ρ : OE → Matrix (Fin d) (Fin d) O) (τ : OE →+* C) : eigDim C ρ τ ≤ d := by
  unfold eigDim
  simpa using Submodule.finrank_le (⨅ a : OE, Module.End.eigenspace
    (Matrix.toLin' ((ρ a).map (algebraMap O C))) (τ a))
end GlobalTheory.ChF
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2 GlobalTheory.ChF
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChF
namespace GlobalTheory.ChF
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C], v.Integers O → ∀ [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] (OE : Type) [CommRing OE] [IsDedekindDomain OE] [CharZero OE] [Module.Free ℤ OE] [Module.Finite ℤ OE] [StarRing OE] (cp : O), HodgeTateSetting p v O (ℤ_[p] ⊗[ℤ] OE) (sigE p OE) cp → ∀ (g : ℕ) (H : HodgeTateDatum p g v O (ℤ_[p] ⊗[ℤ] OE) (sigE p OE) cp) (d r m : ℕ) (A : Matrix (Fin d) (Fin r) O) (B : Matrix (Fin g) (Fin d) O) (ρG : OE →+* Matrix (Fin d) (Fin d) O) (N : OE →+* Matrix (Fin r) (Fin r) ℤ) (s : Fin m → Fin d → O), LinDat H A B ρG N s → ∀ [IsLocalRing O], p ≠ 2 → ¬ ((p : ℤ) ∣ Algebra.discr ℤ (Module.Free.chooseBasis ℤ OE)) → ∀ (w : PlaceU p OE) [NeZero w.n] (t : Fin w.n ≃ Emb (O := O) w.e), (∀ (j : Fin w.n) (a : OE), ((t (j + 1) : Emb (O := O) w.e) : OE →+* O) a - (((t j : Emb (O := O) w.e) : OE →+* O) a) ^ p ∈ IsLocalRing.maximalIdeal O) → ∀ (rk : (OE →+* O) → ℕ) (W : ∀ τ : OE →+* O, Fin (rk τ) → Fin d → O), (∀ τ, EigB ρG τ (W τ)) → ∀ j : Fin w.n, ∃ xs : NNReal, HasLen v O ((Fin (rk ((t j : Emb (O := O) w.e) : OE →+* O)) → O) ⧸ Submodule.span O (Set.range fun k => Pdiv.ChartF.res (W ((t j : Emb (O := O) w.e) : OE →+* O)) (s k))) xs ∧ v (algebraMap O C (p : O)) ^ (∑' n : ℕ, ((p : ℝ) ^ (-((n : ℝ) + 1))) * (rk (((t (j + Fin.ofNat w.n (n + 1)) : Emb (O := O) w.e) : OE →+* O).comp ((starRingAut : RingAut OE) : OE ≃+* OE).toRingHom) : ℝ)) ≤ xs := by
  intro p _ C _ _ _ v O _ _ hv _ _ _ OE _ _ _ _ _ _ cp hS g H d r m A B ρG N s hL _ hp2 hdisc w _ t ht
    rk W hW j
  obtain ⟨U, τ, ε, hsg, hr, -, -, hcj, hφ⟩ :=
    GlobalTheory.ChF.exists_unramData p C v O hv OE cp hS g H hL.noPad.1 hL.noPad.2 hdisc
  obtain ⟨hex, hmono, -⟩ := GlobalTheory.ChF.hasLen_exists_mono_fp C v O hv
  set ix : Fin w.n → Fin U.m := fun k => τ.symm ((t k : Emb (O := O) w.e) : OE →+* O) with hix
  have hτ : ∀ k, τ (ix k) = ((t k : Emb (O := O) w.e) : OE →+* O) := fun k => τ.apply_symm_apply _
  have hφ1 : ∀ k, U.φ (ix k) = ix (k + 1) := fun k => hφ _ _ (fun a => by rw [hτ, hτ]; exact ht k a)
  have hφn : ∀ n : ℕ, (U.φ ^ n) (ix j) = ix (j + Fin.ofNat w.n n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ1, ofNat_succ_fin, add_assoc]

  obtain ⟨-, -, α, b, -⟩ := GlobalTheory.PlaceMono.place_monogenic p OE w
  obtain ⟨h, y, hy1, hy2⟩ := GlobalTheory.LocalFactorFree.exists_free_generators p OE w b (Ix g) H.ρ
  have hh : ∀ k, U.r (ix k) + U.r (U.cj (ix k)) = h := by
    intro k
    have e1 := GlobalTheory.ChF.eigDim_eq_of_basis p C v O hv OE w b (Ix g) H.ρ h y hy1 hy2 _ (t k).2
    have e2 := GlobalTheory.ChF.eigDim_tate p C v O hv OE cp hS g H
      ((algebraMap O C).comp ((t k : Emb (O := O) w.e) : OE →+* O))
    rw [hr, hr, hcj, hτ, ← e1, e2, RingHom.comp_assoc]

  have hrk : ∀ σ : OE →+* O, eigDim C ρG ((algebraMap O C).comp σ) = rk σ := fun σ =>
    (GlobalTheory.ChF.eigB_res_surjective C v O hv OE d (rk σ) ρG σ (W σ) (hW σ)).2.2
  have hle : ∀ i, U.r i ≤ rk (τ i) := by
    intro i
    have e := (GlobalTheory.EigAdd.eigDim_add_transpose C O OE d r g A B hL.exact ρG
      ((Int.castRingHom O).mapMatrix.comp N)
      (H.ρL.comp (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℤ_[p]) (B := OE)).toRingHom)
      hL.eqB hL.eqA ((algebraMap O C).comp (τ i))).1
    rw [hr, ← hrk, e]
    exact Nat.le_add_left _ _
  have hD : ∀ σ, rk σ ≤ d := fun σ => hrk σ ▸ eigDim_le C _ _

  obtain ⟨V1, hV1⟩ := lenEx C v O hv g H.Ht (U.εL (ix j)) (U.εT (U.cj (ix j)))
  obtain ⟨f, hf⟩ := GlobalTheory.ChF.cokE_surj_res_quot p C v O hv OE cp hS g H d r m A B ρG N s hL U (ix j)
    ((t j : Emb (O := O) w.e) : OE →+* O) (fun x => by rw [hsg, hτ]) _ _ (hW _)
  obtain ⟨xs, hxs⟩ := hex ((Fin (rk ((t j : Emb (O := O) w.e) : OE →+* O)) → O) ⧸ Submodule.span O
      (Set.range fun k => Pdiv.ChartF.res (W ((t j : Emb (O := O) w.e) : OE →+* O)) (s k)))
    (Module.finitePresentation_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
      (by rw [Submodule.ker_mkQ]; exact Submodule.fg_span (Set.finite_range _)))
  refine ⟨xs, hxs, ?_⟩
  have h1 := hmono _ _ f V1 xs hf hV1 hxs
  have h2 := up_full u7 p g C v O _ _ cp hp2 hS H U (ix j) _ (LinearEquiv.refl _ _) V1 hV1
  refine le_trans ?_ h1
  rw [← NNReal.coe_le_coe, NNReal.coe_rpow]
  refine le_trans ?_ h2
  refine Real.rpow_le_rpow_of_exponent_ge ?_ ?_ ?_
  · exact_mod_cast pos_iff_ne_zero.2 hS.p_ne
  · exact_mod_cast hS.p_lt.le
  · have e : ((U.r (ix j) : ℝ) + U.r (U.cj (ix j))) = h := by exact_mod_cast hh j
    rw [e]
    unfold frobSum
    refine exp_bound p h (fun n => U.r ((U.φ ^ (n + 1)) (ix j)))
      (fun n => U.r (U.cj (ix (j + Fin.ofNat w.n (n + 1))))) _ d (fun n => ?_) (fun n => ?_)
      (fun n => hD _)
    · rw [hφn]; exact hh _
    · have := hle (U.cj (ix (j + Fin.ofNat w.n (n + 1))))
      rwa [hcj, hτ] at this
end GlobalTheory.ChF
