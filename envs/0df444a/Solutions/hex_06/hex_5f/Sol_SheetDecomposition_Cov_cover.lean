-- Prove2me | solution 1 for SheetDecomposition.Cov.cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:29:29.543879+00:00
-- url     : https://prove2.me/submissions/77fa503a-a1dc-46ee-9dbb-1d7161900011

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f8.hex_55.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRoots
import Theorems.hex_0d.hex_5e.Thm_SheetDecomposition_Cov_centre_eq
import Theorems.hex_67.hex_3c.Thm_SheetDecomposition_Cov_val_of_point
import Theorems.hex_66.hex_61.Thm_SheetDecomposition_Cov_point_of_root
import Theorems.hex_2e.hex_81.Thm_SheetDecomposition_Cov_root_iff
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_cpt_open_integral
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_05.hex_cb.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_res
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_35.hex_98.Thm_P2M_SheetDecomposition_CovAlg_eval__low_b2d0e4b73c31
import Theorems.hex_b4.hex_17.Thm_P2M_SheetDecomposition_CovSch_genMap_germ__6ce6ccb1638c
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_86.hex_a4.Thm_SheetDecomposition_CovAlg_exists_prim
import Theorems.hex_df.hex_fe.Thm_SheetDecomposition_CovAlg_mon_map
import Theorems.hex_27.hex_dc.Thm_SheetDecomposition_CovAlg_mon_monic
import Theorems.hex_6f.hex_1d.Thm_SheetDecomposition_CovSch_coordsAt_of_val
import Theorems.hex_e1.hex_cc.Thm_SheetDecomposition_CovSch_exists_frac
import Theorems.hex_fa.hex_28.Thm_SheetDecomposition_CovSch_exists_open
import Theorems.hex_d8.hex_65.Thm_SheetDecomposition_CovSch_v_unique
import Theorems.hex_0a.hex_15.Thm_SheetDecomposition_CovSch_val_injective
import Theorems.hex_72.hex_63.Thm_SheetDecomposition_CovSch_val_of_coordsAt
import Theorems.hex_96.hex_51.Thm_SheetDecomposition_CovSch_val_res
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
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar CovSch CovAlg
open SheetDecomposition.Cov
variable {X Y : Scheme.{0}} {Ω Ω₀ : Type} [Field Ω] [Field Ω₀] {ξ : Sp Ω ⟶ X} {ξ₀ : Sp Ω₀ ⟶ Y} {f : X ⟶ Y}
  {fn : Ω₀ →+* Ω}
namespace SheetDecomposition.Cov
theorem _root_.solution {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} [CharZero Ω]
    [IsLocallyNoetherian Y] (T : CoordTie ℤ ξ fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)
    (hall : ∀ q : X, genPt ξ ⤳ q) (hn : IsNormalScheme X) (hξ₀ : IsCptGen ξ₀) (hdom : ξ ≫ f = spMap fn ≫ ξ₀)
    (d : ℕ) (hd : 0 < d) (hfin : letI := fn.toAlgebra; Module.finrank Ω₀ Ω = d) :
    ∃ (U : Y.Opens) (a : Fin d → Γ(Y, U)) (cf : (Σ k, J k) → Fin d → Γ(Y, U)), centre ξ₀ ∈ U ∧
      ∀ (p : Sp ℂ ⟶ Y) (hp : centre p ∈ U), (monicOf fun i => val p U hp (a i)).Separable ∧
        (∀ θ, (monicOf fun i => val p U hp (a i)).IsRoot θ → ∃ z : Sp ℂ ⟶ X, z ≫ f = p ∧
          CoordsAt ξ y z fun s => ∑ i, val p U hp (cf s i) * θ ^ (i : ℕ)) ∧
        (∀ z : Sp ℂ ⟶ X, z ≫ f = p → ∃ θ, (monicOf fun i => val p U hp (a i)).IsRoot θ ∧
          CoordsAt ξ y z fun s => ∑ i, val p U hp (cf s i) * θ ^ (i : ℕ)) ∧
        ∀ θ θ' (z : Sp ℂ ⟶ X), (monicOf fun i => val p U hp (a i)).IsRoot θ →
          (monicOf fun i => val p U hp (a i)).IsRoot θ' →
          (CoordsAt ξ y z fun s => ∑ i, val p U hp (cf s i) * θ ^ (i : ℕ)) →
          (CoordsAt ξ y z fun s => ∑ i, val p U hp (cf s i) * θ' ^ (i : ℕ)) → θ = θ' := by
  classical
  have hξ := T.gen
  let _ := fn.toAlgebra
  obtain ⟨c, hc⟩ := T.cover ⟨genPt ξ, specializes_rfl⟩
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => Finset.prod_ne_zero_iff.1 hc.1 k (Finset.mem_univ k)
  obtain ⟨W, hW, hWm⟩ := T.affine c hc.1
  have hηW : centre ξ ∈ W := (hWm _).2 ⟨specializes_rfl, hc⟩
  let t : (Σ k, J k) → Ω := fun s => y s / y ⟨s.1, c s.1⟩
  have hreg : ∀ q : X, q ∈ W → ∀ s, t s ∈ regAt ξ ⟨q, hall q⟩ := by
    rintro q hq ⟨k, i⟩
    obtain ⟨_, -, h2⟩ := (hWm q).1 hq
    have h3 := h2 (Function.update c k i)
    have e : (∏ l, y ⟨l, Function.update c k i l⟩) / (∏ l, y ⟨l, c l⟩) = t ⟨k, i⟩ := by
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single k (fun l _ hl => by
        rw [Function.update_of_ne hl, div_self (hy l)]) (by simp), Function.update_self]
    exact e ▸ h3
  have hA : ∀ B : Subring Ω, (∀ s, t s ∈ B) → ∀ a, val ξ W hηW a ∈ B := by
    intro B hB a
    have h1 := (T.ring c hc.1 (val ξ W hηW a)).2 fun q hq =>
      ⟨_, genMap_germ' q W ((hWm q.1).2 ⟨q.2, hq⟩) hηW a⟩
    have h2 : Algebra.adjoin ℤ (Set.range fun j : (k : K) → J k => (∏ k, y ⟨k, j k⟩) / ∏ k, y ⟨k, c k⟩) ≤
        subalgebraOfSubring B := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      show (∏ k, y ⟨k, j k⟩) / ∏ k, y ⟨k, c k⟩ ∈ B
      rw [← Finset.prod_div_distrib]
      exact prod_mem fun k _ => hB ⟨k, j k⟩
    exact h2 h1
  have ht : Algebra.adjoin Ω₀ (Set.range t) = ⊤ := by
    have : FiniteDimensional Ω₀ Ω := Module.finite_of_finrank_pos (hfin ▸ hd)
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨g, rfl⟩ := hξ.bij.2 x
    obtain ⟨a, b, hb, hab⟩ := exists_frac hW ξ hηW g
    have e1 : (Scheme.stalkClosedPointTo ξ).hom g * val ξ W hηW b = val ξ W hηW a :=
      (map_mul _ _ _).symm.trans (congrArg (Scheme.stalkClosedPointTo ξ).hom hab)
    have hm := hA (Algebra.adjoin Ω₀ (Set.range t)).toSubring fun s => Algebra.subset_adjoin ⟨s, rfl⟩
    rw [(eq_mul_inv_iff_mul_eq₀ hb).2 e1]
    exact mul_mem (hm a) (Subalgebra.inv_mem_of_algebraic _ (x := ⟨_, hm b⟩) (Algebra.IsAlgebraic.isAlgebraic _))
  obtain ⟨U₀, hU₀, hη₀, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := centre ξ₀) (U := ⊤) trivial
  have hηf : centre ξ ∈ f ⁻¹ᵁ U₀ := by
    have : centre (ξ ≫ f) ∈ U₀ := by rw [centre_eq hdom]; exact hη₀
    exact this
  obtain ⟨g, hgU, hηg⟩ := hW.exists_basicOpen_le (V := f ⁻¹ᵁ U₀) ⟨centre ξ, hηf⟩ hηW
  obtain ⟨θ, S, hS, hmain⟩ := exists_prim Ω₀ Ω d hd hfin t ht (val ξ W hηW g)⁻¹
  obtain ⟨Uc, hUc, -⟩ := Flat.cpt_open_integral Y Ω₀ ξ₀ hξ₀
  obtain ⟨U, h₀, hUle, hSU⟩ := exists_open hξ₀ S hS (U₀ ⊓ Uc) ⟨hη₀, (hUc _).2 specializes_rfl⟩
  obtain ⟨a, cf, G, Q, hsep, hker, hcf, hG, hQ⟩ := hmain Γ(Y, U) (val ξ₀ U h₀)
    (val_injective hξ₀ U h₀ fun q hq => (hUc q).1 (hUle hq).2) hSU
  have hfn : algebraMap Ω₀ Ω = fn := rfl
  rw [hfn] at hker hcf hG hQ
  let ev : Γ(Y, U)[X] →+* Ω := eval₂RingHom (fn.comp (val ξ₀ U h₀)) θ
  have hr : ∀ s, ∃ G : Γ(Y, U)[X], eval₂ (fn.comp (val ξ₀ U h₀)) θ G = val ξ (X.basicOpen g) hηg s := by
    intro s
    have := hW.isLocalization_basicOpen g
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj g s
    have e1 := congrArg (val ξ (X.basicOpen g) hηg) hb
    rw [map_mul, map_pow] at e1
    have e2 : ∀ b, val ξ (X.basicOpen g) hηg (algebraMap Γ(X, W) Γ(X, X.basicOpen g) b) = val ξ W hηW b :=
      fun b => val_res ξ (X.basicOpen_le g) hηg b
    have hg0 : val ξ W hηW g ≠ 0 := by
      rw [← e2]
      exact ((IsLocalization.Away.algebraMap_isUnit g).map _).ne_zero
    rw [e2, e2] at e1
    have hm := hA ev.range fun s => ⟨_, hcf s⟩
    have : val ξ (X.basicOpen g) hηg s ∈ ev.range := by
      rw [(eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n hg0)).2 e1, ← inv_pow]
      exact mul_mem (hm b) (pow_mem (show _ ∈ ev.range from ⟨G, hG⟩) n)
    exact this
  refine ⟨U, a, cf, h₀, fun p hp => ?_⟩
  have key : ∀ x, eval₂ (val p U hp) x (mon a) = 0 → ∀ G : Γ(Y, U)[X],
      eval₂ (fn.comp (val ξ₀ U h₀)) θ G = 0 → eval₂ (val p U hp) x G = 0 := by
    intro x hx G hG
    obtain ⟨H, rfl⟩ := (hker G).1 hG
    rw [eval₂_mul, hx, zero_mul]
  have key' : ∀ x, eval₂ (val p U hp) x (mon a) = 0 → ∀ G G' : Γ(Y, U)[X],
      eval₂ (fn.comp (val ξ₀ U h₀)) θ G = eval₂ (fn.comp (val ξ₀ U h₀)) θ G' →
        eval₂ (val p U hp) x G = eval₂ (val p U hp) x G' := by
    intro x hx G G' e
    rw [← sub_eq_zero, ← eval₂_sub]
    exact key x hx _ (by rw [eval₂_sub, e, sub_self])
  have hone : ∀ x, eval₂ (val p U hp) x (mon a) = 0 → ∀ k,
      ∑ i, val p U hp (cf ⟨k, c k⟩ i) * x ^ (i : ℕ) = 1 := by
    intro x hx k
    rw [← eval₂_low, key' x hx _ 1 (by rw [hcf, eval₂_one]; exact div_self (hy k)), eval₂_one]
  simp only [root_iff]
  refine ⟨?_, fun x hx => ?_, fun z hz => ?_, fun x x' z hx hx' hc1 hc2 => ?_⟩
  · have := hsep.map (f := val p U hp)
    rw [mon_map] at this
    exact this
  · obtain ⟨z, hz, hzp, hv⟩ := point_of_root hξ hall hdom hU₀ (hUle.trans inf_le_left) h₀ (hW.basicOpen g) hgU hηg θ
      hr p hp x (key x hx)
    refine ⟨z, hzp, coordsAt_of_val c hy (fun s => ?_) (hone x hx)⟩
    have := hv (low (cf s)) (by rw [hcf]; exact hreg _ (X.basicOpen_le g hz) s)
    rwa [hcf, eval₂_low] at this
  · subst hz
    obtain ⟨x, hv⟩ := val_of_point hξ hall hn hdom U h₀ θ (mon a) (mon_monic a) ((hker _).2 dvd_rfl) z hp
    have hx : eval₂ (val (z ≫ f) U hp) x (mon a) = 0 := by
      have h1 := hv (mon a)
      have h2 := hv 0
      rw [(hker _).2 dvd_rfl] at h1
      rw [eval₂_zero, eval₂_zero] at h2
      exact v_unique hξ h1 h2
    refine ⟨x, hx, coordsAt_of_val c hy (fun s => ?_) (hone x hx)⟩
    have := hv (low (cf s))
    rwa [hcf, eval₂_low] at this
  · have hw : ∀ s, eval₂ (val p U hp) x (low (cf s)) = eval₂ (val p U hp) x' (low (cf s)) := fun s => by
      rw [eval₂_low, eval₂_low]
      exact v_unique hξ (val_of_coordsAt c hc1 (hone x hx) s) (val_of_coordsAt c hc2 (hone x' hx') s)
    have hev : ∀ {S : Type} [CommRing S] (φ : Γ(Y, U) →+* S) (u : S),
        eval₂ φ u (MvPolynomial.eval₂ C (fun s => low (cf s)) Q) =
          MvPolynomial.eval₂ φ (fun s => eval₂ φ u (low (cf s))) Q := by
      intro S _ φ u
      have := MvPolynomial.eval₂_comp_left (eval₂RingHom φ u) C (fun s => low (cf s)) Q
      rw [show (eval₂RingHom φ u).comp C = φ from RingHom.ext fun r => eval₂_C _ _] at this
      exact this
    have hX : ∀ u, eval₂ (val p U hp) u (mon a) = 0 →
        u = MvPolynomial.eval₂ (val p U hp) (fun s => eval₂ (val p U hp) u (low (cf s))) Q := by
      intro u hu
      rw [← hev, key' u hu _ Polynomial.X (by rw [hev, eval₂_X, funext hcf, hQ]), eval₂_X]
    rw [hX x hx, funext hw, ← hX x' hx']
end SheetDecomposition.Cov
