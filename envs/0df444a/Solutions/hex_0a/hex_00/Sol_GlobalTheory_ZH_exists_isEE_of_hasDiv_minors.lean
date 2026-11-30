-- Prove2me | solution 1 for GlobalTheory.ZH.exists_isEE_of_hasDiv_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:18:39.015071+00:00
-- url     : https://prove2.me/submissions/bd57d2e3-2db0-4138-bce9-93c0c005342f

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Theorems.hex_06.hex_d1.Thm_GlobalTheory_ZH_MinorBundle_dual_dual
import Theorems.hex_73.hex_07.Thm_GlobalTheory_ZH_MinorBundle_exists_inv
import Theorems.hex_60.hex_43.Thm_GlobalTheory_ZH_MinorBundle_det_mem
import Theorems.hex_a9.hex_30.Thm_GlobalTheory_ZH_MinorBundle_span_eq_std
import Theorems.hex_e2.hex_a9.Thm_GlobalTheory_ZH_MinorBundle_mem_OA
import Theorems.hex_6c.hex_f7.Thm_GlobalTheory_ZH_MinorBundle_mem_span_OO
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_ZH_MinorBundle_val_det
import Theorems.hex_67.hex_ec.Thm_GlobalTheory_ZH_MinorBundle_val_inv
import Theorems.hex_c9.hex_cc.Thm_GlobalTheory_ZH_MinorBundle_span_val_image
import Theorems.hex_59.hex_47.Thm_GlobalTheory_ZH_MinorBundle_at_test
import Theorems.hex_b7.hex_1a.Thm_GlobalTheory_ZH_MinorBundle_exists_basis
import Theorems.hex_00.hex_97.Thm_GlobalTheory_ZH_DualLattice_exists_lat_dual
import Theorems.hex_cd.hex_27.Thm_GlobalTheory_ZH_DualLattice_smul_mul_smul_inv
import Theorems.hex_96.hex_d9.Thm_GlobalTheory_ZH_DualLattice_span_eq_span_minor
import Theorems.hex_5b.hex_70.Thm_GlobalTheory_ZH_RatModel_Cen_norm_val_le_one
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_ZH_RatModel_Div_of_specializes
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_ZH_RatModel_O_le_of_specializes
import Theorems.hex_ca.hex_9e.Thm_GlobalTheory_ZH_RatModel_gPt_specializes
import Theorems.hex_d9.hex_12.Thm_GlobalTheory_ZH_RatModel_norm_val_eq_one_iff
import Theorems.hex_ef.hex_b5.Thm_GlobalTheory_ZH_RatModel_norm_val_le_one
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_ZH_RatModel_range_eq_singleton
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH
open MinorBundle
namespace GlobalTheory.ZH
theorem _root_.solution : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (M : RatModel o Ω) (U₀ : M.Z.Opens) (R' : Subalgebra o Ω) (hR : S.R ≤ R') (n a : ℕ) (GG : Fin n → S.J → R'), S.Over₀ M U₀ → R' ≤ M.ringOn U₀ → ((∀ U₁ : M.Z.Opens, U₁ ≤ U₀ → (U₁ : Set M.Z).Nonempty → ∀ z : M.Z, IsClosed ({z} : Set M.Z) → (∃ (p : ℕ) (_ : Fact p.Prime) (y : Sp (OO p) ⟶ M.Z), M.Cen U₁ z y) ∧ ∀ φ ∈ M.ringOn U₁, (∀ (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z), M.Cen U₁ z y → ‖M.val (gPt p ≫ y) φ‖ ≤ 1) → φ ∈ M.O z) ∧ JacobsonSpace M.Z) → (∀ (z : M.Z) (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z), M.Cen U₀ z y → ∃ y₀ : S.R →+* PadicAlgCl p, S.At M y y₀ ∧ (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) ∧ Nonempty (S.Test p y₀)) → (∀ (z : M.Z) (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z) (y₀ : S.R →+* PadicAlgCl p) (τ : S.Test p y₀), M.Cen U₀ z y → S.At M y y₀ → (∀ x, x ∈ S.supI M z ↔ ‖M.val (gPt p ≫ y) (S.th x)‖ = τ.δ) ∧ S.HH M z = τ.yy.ker) → (∀ (p : ℕ) [Fact p.Prime] (y' : R' →+* PadicAlgCl p) (τ : S.Test p (y'.comp (Subalgebra.inclusion hR).toRingHom)), (∀ b : o, ‖y' (algebraMap o R' b)‖ ≤ 1) → ∀ w : S.J → PadicAlgCl p, w ∈ Submodule.span (OO p) (Set.range fun k j => y' (GG k j)) ↔ ∀ v ∈ τ.E, ‖w ⬝ᵥ v‖ ≤ τ.δ ^ a) → M.HasDiv (fun k : S.J → Fin n => Matrix.det (Matrix.of fun i j => (GG (k i) j : Ω))) → ∃ EE : M.Lat S.J, S.IsEE M U₀ EE ∧ ∀ z : M.Z, ∀ x₀ ∈ S.supI M z, ∀ w : S.J → Ω, w ∈ Submodule.span (M.O z) (Set.range fun k j => (GG k j : Ω) / S.th x₀ ^ a) ↔ ∀ v ∈ EE.E z, w ⬝ᵥ v ∈ M.O z := by
  intro o Ω _ _ _ _ S M U₀ R' hR n a GG hO hR' hLL hT hS hgen hd
  haveI : NeZero (S.r * S.N) := ⟨by nlinarith [S.N_ge, S.r_pos]⟩
  choose x₀ hx₀ using hO.div
  choose k hk using id hd
  have hpow : ∀ {z : M.Z} {x x' : S.Gam}, M.Div S.th x z → S.th x' ^ a / S.th x ^ a ∈ M.O z := fun h => by
    rw [← div_pow]
    exact pow_mem (h.2 _) a
  obtain ⟨EE, hEE⟩ := exists_lat_dual o Ω M S.J n (fun m j => (GG m j : Ω)) (fun z => S.th (x₀ z) ^ a)
    (fun z => ⟨pow_ne_zero _ (hx₀ z).1, ⟨_, M.isOpen_setOf_div S.th (x₀ z)⟩, hx₀ z,
      fun x hx => ⟨hpow (hx₀ x), hpow hx⟩⟩) hd
  have hmin : ∀ (z : M.Z) (x : S.Gam) (l : S.J → Fin n), M.Div S.th x z →
      M.Div (fun k : S.J → Fin n => Matrix.det (Matrix.of fun i j => (GG (k i) j : Ω))) l z →
      Submodule.span (M.O z) (Set.range fun m j => (GG m j : Ω) / S.th x ^ a) =
        Submodule.span (M.O z) (Set.range ((S.th (x₀ z) ^ a)⁻¹ • Matrix.of fun i j => (GG (l i) j : Ω) :
          Matrix S.J S.J Ω)) := fun z x l hx hl =>
    span_eq_span_minor (M.O z) (fun m j => (GG m j : Ω)) l hl.1 hl.2 (pow_ne_zero _ hx.1)
      (pow_ne_zero _ (hx₀ z).1) (hpow (hx₀ z)) (hpow hx)
  have hE : ∀ (z : M.Z) (l : S.J → Fin n),
      M.Div (fun k : S.J → Fin n => Matrix.det (Matrix.of fun i j => (GG (k i) j : Ω))) l z →
      EE.E z = Submodule.span (M.O z) (Set.range
        (S.th (x₀ z) ^ a • (Matrix.of fun i j => (GG (l i) j : Ω))⁻¹ᵀ : Matrix S.J S.J Ω)) := by
    intro z l hl
    obtain ⟨U, b, hz, hb, hU⟩ := EE.loc z
    rw [hU z hz]
    refine (dual_dual (M.O z) (pow_ne_zero _ (hx₀ z).1) hb ?_).2.symm
    rw [← hmin z _ l (hx₀ z) hl, ← hU z hz]
    ext w
    rw [hEE]
    exact forall₂_congr fun v _ => by rw [dotProduct_comm]
  have hval : ∀ (z : M.Z) (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z), M.Cen U₀ z y → ∀ x,
      M.val (gPt p ≫ y) (S.th x ^ a) = M.val (gPt p ≫ y) (S.th x) ^ a := fun z p _ y hc x =>
    map_pow (RatModel.valHom _ _ (RatModel.range_eq_singleton (gPt p ≫ y) (IsLocalRing.closedPoint _)))
      ⟨S.th x, RatModel.ringOn_le_O (hc.2 ⟨_, rfl⟩) (hO.le (S.th_mem x))⟩ a
  have hint : ∀ (z : M.Z) (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z) (y₀ : S.R →+* PadicAlgCl p),
      M.Cen U₀ z y → S.At M y y₀ → ∀ b : o, ‖y₀ (algebraMap o S.R b)‖ ≤ 1 := fun z p _ y y₀ hc hat b => by
    rw [hat]
    exact RatModel.norm_val_le_one hc.1 ((M.O z).algebraMap_mem b)
  have hclosed : ∀ z ∈ U₀, IsClosed ({z} : Set M.Z) →
      (Matrix.det (Matrix.of fun i j => (GG (k z i) j : Ω)))⁻¹ ∈ M.O z := by
    intro z hz hcl
    obtain ⟨p, _, y, hc⟩ := (hLL.1 U₀ le_rfl hO.ne z hcl).1
    obtain ⟨y₀, hat, hy₀, ⟨τ⟩⟩ := hT z p y hc
    obtain ⟨hsup, hH⟩ := hS z p y y₀ τ hc hat
    obtain ⟨L, hL, hEL, hL1⟩ := exists_basis τ hy₀
    have hth : ∀ x, S.th x ∈ M.O z := fun x => RatModel.ringOn_le_O hz (hO.le (S.th_mem x))
    have hthi : ∀ x, S.th x ≠ 0 → (S.th x)⁻¹ ∈ M.O z := fun x hx => RatModel.ringOn_le_O hz (hO.th_unit x hx)
    have hker : τ.yy.ker = ⊤ := by
      rw [← hH, eq_top_iff, ← S.supp]
      exact AddSubgroup.closure_mono fun x hx => ⟨hx, fun x' => by
        rw [div_eq_mul_inv]
        exact mul_mem (hth x') (hthi x hx)⟩
    have hδ : τ.δ = 1 := ((hsup _).1 (hx₀ z)).symm.trans
      ((RatModel.norm_val_eq_one_iff hc.1 (hth _)).2 ((RatModel.isUnit_O_iff _).2 ⟨(hx₀ z).1, hthi _ (hx₀ z).1⟩))
    obtain ⟨h0, hsp⟩ := at_test hR' τ hc hat (hgen p) (hk z) (t := 1) (by simp [hδ]) hL hEL
    have hG : ∀ i j, (Matrix.of fun i j => (GG (k z i) j : Ω)) i j ∈ M.O z :=
      fun i j => RatModel.ringOn_le_O hz (hR' (GG _ _).2)
    set G := Matrix.of fun i j => (GG (k z i) j : Ω)
    have hinv : ∀ i j, (G.map (M.val (gPt p ≫ y)))⁻¹ᵀ i j ∈ OA p := by
      intro i j
      have := hsp.le (Submodule.subset_span ⟨i, rfl⟩)
      rw [hEL, mem_span_OO, one_smul] at this
      obtain ⟨c, hc1, hc2⟩ := this
      rw [← hc2]
      exact sum_mem fun m _ => mul_mem ((mem_OA _).2 (hc1 m)) ((mem_OA _).2 (hL1 hker m j))
    have h1 := (mem_OA _).1 (det_mem _ hinv)
    rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', norm_inv,
      ← val_det (RatModel.gPt_specializes hc.1) hG] at h1
    rw [← val_det (RatModel.gPt_specializes hc.1) hG] at h0
    have h2 := RatModel.norm_val_le_one hc.1 (det_mem _ hG)
    have h3 := (inv_le_one₀ (norm_pos_iff.2 h0)).1 h1
    exact ((RatModel.isUnit_O_iff _).1
      ((RatModel.norm_val_eq_one_iff hc.1 (det_mem _ hG)).1 (le_antisymm h2 h3))).2
  refine ⟨EE, ⟨fun z hz => ?_, fun z p _ y y₀ τ hc hat => ?_⟩, fun z x hx w => ?_⟩
  · haveI := hLL.2
    obtain ⟨z', ⟨hz'U, hz'⟩, hcl⟩ := nonempty_inter_closedPoints (Z := (U₀ : Set M.Z) ∩ closure {z})
      ⟨z, hz, subset_closure rfl⟩ (U₀.isOpen.isLocallyClosed.inter isClosed_closure.isLocallyClosed)
    have hs : z ⤳ z' := specializes_iff_mem_closure.2 hz'
    have hG : ∀ i j, (Matrix.of fun i j => (GG (k z' i) j : Ω)) i j ∈ M.O z :=
      fun i j => RatModel.ringOn_le_O hz (hR' (GG _ _).2)
    obtain ⟨C, -, hC⟩ := exists_inv (M.O z) hG (hk z').1 (RatModel.O_le_of_specializes hs (hclosed z' hz'U hcl))
    rw [hE z _ ((hk z').of_specializes hs)]
    have hA := congrArg transpose (smul_mul_smul_inv (hk z').1 (pow_ne_zero a (hx₀ z).1))
    rw [transpose_mul, transpose_transpose, transpose_one] at hA
    refine span_eq_std (M.O z) (fun i j => ?_) (fun i j => ?_) (mul_eq_one_comm.1 hA)
    · rw [hC]
      exact mul_mem (pow_mem (RatModel.ringOn_le_O hz (hO.le (S.th_mem _))) a) (C j i).2
    · rw [← inv_pow]
      exact mul_mem (pow_mem (RatModel.ringOn_le_O hz (hO.th_unit _ (hx₀ z).1)) a) (hG j i)
  · obtain ⟨L, hL, hEL, -⟩ := exists_basis τ (hint z p y y₀ hc hat)
    obtain ⟨h0, hsp⟩ := at_test hR' τ hc hat (hgen p) (hk z) (t := M.val (gPt p ≫ y) (S.th (x₀ z) ^ a))
      (by rw [hval z p y hc, norm_pow, ((hS z p y y₀ τ hc hat).1 _).1 (hx₀ z)]) hL hEL
    have hξ := RatModel.range_eq_singleton (gPt p ≫ y) (IsLocalRing.closedPoint _)
    set ξ := (gPt p ≫ y) (IsLocalRing.closedPoint _)
    have hξU : ξ ∈ U₀ := hc.2 ⟨_, rfl⟩
    have hG : ∀ i j, (Matrix.of fun i j => (GG (k z i) j : Ω)) i j ∈ M.O ξ :=
      fun i j => RatModel.ringOn_le_O hξU (hR' (GG _ _).2)
    obtain ⟨h1, h2⟩ := val_inv hξ hG h0
    have hθ : S.th (x₀ z) ^ a ∈ M.O ξ := pow_mem (RatModel.ringOn_le_O hξU (hO.le (S.th_mem _))) a
    rw [hE z _ (hk z), span_val_image (B := S.th (x₀ z) ^ a • (Matrix.of fun i j => (GG (k z i) j : Ω))⁻¹ᵀ) hc.1 hξ
      fun i j => mul_mem hθ (h1 j i), ← hsp, ← h2]
    congr 2
    ext i j
    exact RatModel.val_mul (RatModel.specializes_of_range_eq hξ) hθ (h1 j i)
  · rw [hmin z x _ hx (hk z), ← hmin z _ _ (hx₀ z) (hk z)]
    exact hEE z w
end GlobalTheory.ZH
