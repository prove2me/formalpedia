-- Prove2me | solution 1 for GlobalTheory.TwistBC.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:34:04.321618+00:00
-- url     : https://prove2.me/submissions/cd878a34-429f-41ca-add0-252934de24e6

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionsPowerTwistBasisStableBaseChange
import Theorems.hex_28.hex_5d.Thm_GlobalTheory_TwistBC_trEnd_comp
import Theorems.hex_33.hex_86.Thm_GlobalTheory_TwistBC_finrank_of_isSecBasis
import Theorems.hex_d6.hex_05.Thm_GlobalTheory_TwistBC_exists_basis_pow
import Theorems.hex_79.hex_fd.Thm_GlobalTheory_TwistBC_cstTop_pull
import Theorems.hex_22.hex_77.Thm_GlobalTheory_TwistBC_existsUnique_comb
import Theorems.hex_ac.hex_4f.Thm_GlobalTheory_TwistBC_exists_gen_translate
import Theorems.hex_ca.hex_a8.Thm_GlobalTheory_AbLaw_SecBC_exists_geomPoint
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_exists_h1Zero
import Theorems.hex_c0.hex_1d.Thm_GlobalTheory_AbLaw_SecBC_isPullback_snd
import Theorems.hex_5f.hex_23.Thm_GlobalTheory_AbLaw_SecBC_rep_main
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gs gm gs_eq gs_res gs_pull gs_mul gs_unit fn_ext sec_trans ChartPull chartPullSame
  gm_pull_g gm_linComb gm_div mem_pull LBIso Good val sval FormEq exists_sec exists_gen pullMulSec sval_pullMulSec
  val_pull val_inv exists_chart trF gen_chartPull chartPullId)
open GlobalTheory.AbLaw.SecBC
noncomputable section
open GlobalTheory GlobalTheory.TwistBC
namespace GlobalTheory.TwistBC
theorem _root_.solution : (∀ (R : Type) [CommRing R] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)), Smooth f → IsProjBy f → ∀ M : LB X, M.IsLB → Nonempty (Perf f M)) → (∀ (S : Scheme.{0}) (P : PolAV S) (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ S) (X : Scheme.{0}) (π : X ⟶ P.A.left) (f : X ⟶ Spec (CommRingCat.of R)), IsPullback π f P.A.hom t → ∃ N : ℕ, 1 ≤ N ∧ ∃ (m : ℕ) (s : Fin (m + 1) → LB.Sec (pw (P.L.pull π) N)), (pw (P.L.pull π) N).IsLB ∧ VeryAmpleBy f (pw (P.L.pull π) N) s) → (∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (n : ℕ), 1 ≤ n → FirstCohomologyVanishes (pw P.L n)) → (∀ (X X' : Scheme.{0}) (e : X' ⟶ X) (M : LB X) (M' : LB X'), IsIso e → M.IsLB → M'.IsLB → (∃ w : LB.Iso M' (M.pull e), w.IsGen) → FirstCohomologyVanishes M → FirstCohomologyVanishes M') → (∀ (R K : Type) [CommRing R] [Field K] (g₀ : R →+* K) (a b c : ℕ) (D₀ : Matrix (Fin b) (Fin a) R) (D₁ : Matrix (Fin c) (Fin b) R), D₁ * D₀ = 0 → (∀ w : Fin b → K, (D₁.map g₀).mulVec w = 0 → ∃ v, (D₀.map g₀).mulVec v = w) → ∃ (r : R) (n : ℕ) (B : Matrix (Fin a) (Fin n) R), g₀ r ≠ 0 ∧ D₀ * B = 0 ∧ ∀ (R' : Type) [CommRing R'] (g : R →+* R'), IsUnit (g r) → ∀ v : Fin a → R', (D₀.map g).mulVec v = 0 → ∃! z : Fin n → R', (B.map g).mulVec z = v) → PolBaseChangeSt → (∀ (S : Scheme.{0}) (P : PolAV S) (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S) (n : ℕ), 1 ≤ n → Module.finrank Γ((Over.mk t).left, ⊤) (SecM P.A P.L n (Over.mk t)) = n ^ P.g) → (∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S) (q : ℕ), 1 ≤ q → ∀ c : Over.mk t ⟶ P.A, ∃ d : Over.mk t ⟶ P.A, d ^ q = c ∧ ∃ w : LB.Gen (LB.LinComb P.L (K := Fin 3) ![(snd (Over.mk t) P.A).left, (translPt P.A c).left, (translPt P.A d).left] ![(q : ℤ) - 1, 1, -(q : ℤ)]), w.IsGen) → DVR.TwistBaseChangeStatement := by
  intro hPerf hProj hV hI hM hP h0 hT R _ _ _ _ D k hk α
  have hL := D.P.isLB
  have hpr : IsProjBy (R := R) D.P.A.hom := by
    obtain ⟨N, -, m, s, h₁, h₂⟩ := hProj _ D.P R (𝟙 _) _ (𝟙 _) D.P.A.hom (IsPullback.of_horiz_isIso ⟨by simp⟩)
    exact ⟨_, h₁, m, s, h₂⟩
  obtain ⟨F⟩ := hPerf R _ D.P.A.hom D.P.isAb.smooth hpr _ (LB.isLB_linComb hL (D.famφB α) (DegPre.famε k))
  obtain ⟨K, _, _, g₀, hg₀⟩ := exists_geomPoint (R := R) (IsLocalRing.closedPoint R)
  let t := Spec.map (CommRingCat.ofHom g₀)
  obtain ⟨d, -, w, hw⟩ := hT _ D.P K t k hk (toUnit _ ≫ D.c α)
  obtain ⟨u, hu⟩ := exists_gen_translate D k α t w hw
  have hH : FirstCohomologyVanishes ((LB.LinComb D.P.L (D.famφB α) (DegPre.famε k)).pull (snd (Over.mk t) D.P.A).left) := by
    obtain ⟨X', π, f', hX', hH⟩ := exists_h1Zero hV hI hP D.P k hk (Over.mk t) K (𝟙 _)
    have : IsIso π := hX'.isIso_fst_of_isIso
    have : IsIso (trEnd d).left := ⟨_, trEnd_comp (inv_mul_cancel d), trEnd_comp (mul_inv_cancel d)⟩
    refine hI _ _ ((trEnd d).left ≫ inv π) _ _ inferInstance (LB.isLB_pull (LB.isLB_linComb hL _ _) π)
      (LB.isLB_pull (LB.isLB_linComb hL _ _) _) ?_ hH
    have i₁ : LBIso _ _ := gen_chartPull (chartQuot D.P.L
      (fun _ : Fin 1 => (trEnd d).left ≫ (snd (Over.mk t) D.P.A).left) (fun _ => (k : ℤ))
      (fun i => (snd (Over.mk t) D.P.A).left ≫ D.famφB α i) (DegPre.famε k)) u hu
    exact (i₁.symm.chartPull (chartOut D.P.L _ _ _ _ fun _ => rfl) (chartOut D.P.L _ _ _ _ fun _ => rfl)).chartPull
      (chartPullId _) (chartTwice _ π _ (trEnd d).left (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]))
  obtain ⟨r, m, B, hr, hB, hU⟩ := hM R K g₀ _ _ _ F.D₀ F.D₁ F.comp
    (F.exact K g₀ _ _ _ (isPullback_snd D.P.A (Over.mk t)) hH)
  have hr' : IsUnit r := by
    by_contra hn
    exact hr (hg₀ r hn)
  have H₀ : IsPullback (𝟙 D.P.A.left) D.P.A.hom D.P.A.hom (Spec.map (CommRingCat.ofHom (RingHom.id R))) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  choose b hb using fun i => (rep_main (F := F) (ψ := D.famφB α) (fun _ => (Category.id_comp _).symm) (RingHom.id R)
    D.P.A.hom H₀ (cstTop D.P.A.hom) fun _ => rfl).1 (fun l => B l i) (by
      funext l
      exact congrFun (congrFun hB l) i)
  have key : ∀ (R' : Type) [CommRing R'] (f : R →+* R'),
      ∀ b' : Fin m → LB.Sec (LB.LinComb D.P.L
          (fun i => (snd (Over.mk (Spec.map (CommRingCat.ofHom f))) D.P.A).left ≫ DegPre.famφB D α i)
          (DegPre.famε k)),
        (∀ i, IsPullSecLC D.P.L (DegPre.famφB D α) (DegPre.famε k)
          (snd (Over.mk (Spec.map (CommRingCat.ofHom f))) D.P.A).left (b i) (b' i)) →
        IsSecBasis (T := Over.mk (Spec.map (CommRingCat.ofHom f))) (A := D.P.A) _ b' := by
    intro R' _ g b' hb' s
    have H := isPullback_snd D.P.A (Over.mk (Spec.map (CommRingCat.ofHom g)))
    have h := existsUnique_comb (F := F) g H (fun _ => rfl) B hB (hU R' g (hr'.map g)) b' (fun i =>
      Rep.pull (fun _ => (Category.id_comp _).symm) (hb i) _ (Category.comp_id _).symm (fun _ => rfl)
        (fun l => cstTop_pull g H.w _) _ (hb' i)) s
    exact (Equiv.existsUnique_congr (Equiv.piCongrRight fun _ : Fin m =>
      (Scheme.ΓSpecIso (CommRingCat.of R')).symm.commRingCatIsoToRingEquiv.toEquiv) fun _ => Iff.rfl).1 h
  refine ⟨m, b, ?_, key⟩
  obtain ⟨bK, hbK⟩ := exists_basis_pow hL u hu
    (key K g₀ (fun i => DVR.pullSec D.P.L _ _ (b i) _) fun _ _ => rfl)
  have : Nontrivial Γ((Over.mk t).left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.domain_nontrivial
  rw [← h0 _ D.P K t k hk, finrank_of_isSecBasis hbK]
end GlobalTheory.TwistBC
