-- Prove2me | solution 1 for Formalism.MainNotions.G.ChF.twUnit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:27:32.604463+00:00
-- url     : https://prove2.me/submissions/2eaf29d7-a311-4a53-bb73-cd8c6b552d96

import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Definitions.hex_b7.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVin
import Definitions.hex_df.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_IntWOfPow
import Theorems.hex_bf.hex_42.Thm_Formalism_MainNotions_G_ChF_epsU_val
import Theorems.hex_c6.hex_1b.Thm_Formalism_MainNotions_G_ChF_epsU_iw
import Theorems.hex_3f.hex_39.Thm_Formalism_MainNotions_G_ChF_zpow_calc
import Theorems.hex_c1.hex_35.Thm_Formalism_MainNotions_G_ChF_intW_of_pow
import Theorems.hex_4a.hex_52.Thm_Formalism_MainNotions_G_ChF_exists_pow
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_da.hex_51.Thm_Formalism_L2_G_Cmp_tEL_emb
import Theorems.hex_b8.hex_96.Thm_Formalism_L2_G_RelativeIndexFlags_rho_int
import Theorems.hex_ed.hex_25.Thm_Formalism_L2_G_RelativeIndexFlags_unitsW_inv
import Theorems.hex_3d.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_gramN_det
import Theorems.hex_a1.hex_08.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_forms_involution_eq_host_conj
import Theorems.hex_0c.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_host_conj_involutive
import Theorems.hex_0c.hex_49.Thm_Formalism_MainNotions_G_CmpJ_PValIntN_le_dual_chart
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PValIntN
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
set_option maxHeartbeats 4000000
namespace Formalism.MainNotions.G.ChF
theorem _root_.solution (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) (w : D.what₂.places.Pl) (β : S.Ch) (H : S.Core e β)
    (hR0 : ∀ x, x ∈ intW D.what₂.places w ↔ e x ∈ Set.range (algebraMap G.O G.Kf)) (L : LatIn S w β) : S.TwUnit w β := by
  intro cl B' hB'
  have hpw := L.resChar
  subst hpw
  obtain ⟨b, k, hk, g, κ, γ, hγ, hg, hκ, hpow⟩ := exists_pow S β cl
  have hσσ : ∀ x : D.host.E, sigD D (sigD D x) = x := fun x => by
    rw [Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.forms_involution_eq_host_conj, Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.forms_involution_eq_host_conj, Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.host_conj_involutive]
  have hpow' : ((S.K β).y cl).1 ^ (b + k) =
      bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ * ((S.K β).y cl).1 ^ b * (⟨κ.1, hκ⟩ : (S.K β).lev.U).1 := by
    have := congrArg Subtype.val hpow
    rw [← hg]
    exact this
  have hiw := epsU_iw (S.K β).lev (S.loc β) H.int L.prime L.siteGood_prime_torsion L.alg L.base (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwB_gramN_det D i hi) H.std
    (S.lat cl.1) ((S.K β).y cl) ((S.K β).y_lat cl) (le_dual_chart (S.K β) cl) B' hB' γ hγ ⟨κ.1, hκ⟩ b k hpow'
  set ε : D.host.E := ((epsU (S.loc β).B B' γ k : D.host.Eˣ) : D.host.E) with hε

  have hint : ∀ x : D.host.E, (∀ v, (S.loc β).iw v x ∈ (algebraMap (G.P.W v) (G.P.Qq v)).range ∧
      (S.loc β).iw v (sigD D x) ∈ (algebraMap (G.P.W v) (G.P.Qq v)).range) → ∀ τ, tEL D τ x ∈ intW D.what₂.places w := by
    intro x hx τ
    obtain ⟨⟨v, s⟩, rfl⟩ := S.pos.surjective τ
    rw [hR0]
    by_cases hs : Even s.val
    · have h1 := H.pos_emb v s x
      rw [if_pos hs] at h1
      rw [h1]
      exact rho_int v s.val _ (hx v).1
    · have h1 := H.pos_emb v s (sigD D x)
      rw [if_neg hs, hσσ] at h1
      rw [h1]
      exact rho_int v s.val _ (hx v).2
  have i1 : ∀ τ, tEL D τ ε ∈ intW D.what₂.places w := hint ε fun v => (hiw v).1
  have i2 : ∀ τ, (tEL D τ ε)⁻¹ ∈ intW D.what₂.places w := fun τ => by
    rw [← map_inv₀]
    exact hint ε⁻¹ (fun v => (hiw v).2) τ
  have i3 : ∀ τ, D.what₂.embLL (tEL D τ ε) ∈ unitsW D w := fun τ => ⟨_, i1 τ, i2 τ, rfl⟩

  obtain ⟨rc, hrc⟩ := H.chRat cl
  set r : D.what₂.LL := (∏ τ, (tEL D τ (S.loc β).B.1.det) ^ (-(cTw D i))) * rc *
    ∏ τ, (tEL D τ ((B'⁻¹ : GL (Fin (D.R.N i)) D.host.E).1.det)) ^ (-(cTw D i)) with hr
  have hrs : D.what₂.embLL r = S.sTw β cl B' := by
    rw [hr, map_mul, map_mul, map_prod, map_prod, hrc]
    unfold StepIn.sTw StepIn.kTw
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [map_zpow₀, tEL_emb]
    · refine Finset.prod_congr rfl fun τ _ => ?_
      rw [map_zpow₀, tEL_emb]
      congr 1
      exact RingHom.map_det (embT D τ) _

  have hch : (((S.tw β).ch ((S.K β).y cl) : ℂˣ) : ℂ) ^ k * ∏ τ, (embT D τ γ.1.det) ^ (cTw D i) = 1 := by
    have h1 := congrArg (S.tw β).ch hpow
    rw [map_mul, map_mul, map_pow, map_pow, (S.tw β).ch_U κ hκ, mul_one, pow_add, mul_comm] at h1
    have h2 : (S.tw β).ch ((S.K β).y cl) ^ k = (S.tw β).ch g := mul_right_cancel h1
    have h3 := (S.tw β).ch_rat γ hγ g hg
    rw [← h2, Units.val_pow_eq_pow_val] at h3
    exact h3
  have hdet : ((B'⁻¹ : GL (Fin (D.R.N i)) D.host.E).1.det) = (B'.1.det)⁻¹ := by
    have := congrArg Units.val (map_inv Matrix.GeneralLinearGroup.det B')
    rw [Units.val_inv_eq_inv_val] at this
    exact this
  have hpw : D.what₂.embLL (r ^ k) = ∏ τ, (D.what₂.embLL (tEL D τ ε)) ^ (cTw D i) := by
    have hP0 : (∏ τ, (embT D τ γ.1.det) ^ (cTw D i)) ≠ 0 := right_ne_zero_of_mul_eq_one hch
    have hchk : (((S.tw β).ch ((S.K β).y cl) : ℂˣ) : ℂ) ^ k = (∏ τ, (embT D τ γ.1.det) ^ (cTw D i))⁻¹ :=
      eq_inv_of_mul_eq_one_left hch
    rw [map_pow, hr, map_mul, map_mul, map_prod, map_prod, hrc, mul_pow, mul_pow, hchk, ← Finset.prod_pow, ← Finset.prod_pow,
      mul_right_comm, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [map_zpow₀, map_zpow₀, tEL_emb, tEL_emb, tEL_emb, hdet, map_inv₀, zpow_calc, hε, epsU_val, map_mul, map_pow, map_mul, map_inv₀,
      map_inv₀, mul_zpow, _root_.inv_zpow]
  have hU : D.what₂.embLL (r ^ k) ∈ unitsW D w := by
    rw [hpw]
    refine Submonoid.prod_mem _ fun τ _ => ?_
    rcases Int.eq_nat_or_neg (cTw D i) with ⟨m, hm | hm⟩
    · rw [hm, zpow_natCast]
      exact Submonoid.pow_mem _ (i3 τ) m
    · rw [hm, _root_.zpow_neg, zpow_natCast]
      exact unitsW_inv (Submonoid.pow_mem _ (i3 τ) m)
  obtain ⟨r', hr1, hr2, hr3⟩ := hU
  have hrr : r' = r ^ k := D.what₂.embLL.injective hr3
  rw [hrr] at hr1 hr2
  obtain ⟨a1, a2⟩ := intW_of_pow w r k hk hr1 hr2
  exact ⟨r, a1, a2, hrs⟩
end Formalism.MainNotions.G.ChF
