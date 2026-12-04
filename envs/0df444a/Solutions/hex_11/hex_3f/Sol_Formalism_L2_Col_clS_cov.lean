-- Prove2me | solution 1 for Formalism.L2.Col.clS_cov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:49.823979+00:00
-- url     : https://prove2.me/submissions/bb1c3c54-daf0-404a-a255-7114d368bdc4

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Theorems.hex_16.hex_9e.Thm_Formalism_L2_Col_clS_rep_unique
import Theorems.hex_9b.hex_aa.Thm_Formalism_L2_Col_clS_sum_perm
import Theorems.hex_25.hex_85.Thm_Formalism_L2_Col_clS_apply_sum
import Theorems.hex_a9.hex_f9.Thm_Formalism_L2_Col_free_point_column_formula
import Theorems.hex_df.hex_f9.Thm_Formalism_L2_Col_clS_comp
import Theorems.hex_50.hex_f9.Thm_Formalism_L2_Col_clS_chArg
import Theorems.hex_7d.hex_4c.Thm_Formalism_L2_Col_clS_bd_mono
import Theorems.hex_74.hex_c1.Thm_Formalism_L2_Col_clS_bd_add
import Theorems.hex_2a.hex_95.Thm_Formalism_L2_Col_clS_bd_neg
import Theorems.hex_42.hex_9b.Thm_Formalism_L2_Col_clS_bd_sub
import Theorems.hex_1c.hex_26.Thm_Formalism_L2_Col_clS_bd_sum
import Theorems.hex_7a.hex_df.Thm_Formalism_L2_Col_clS_T_eq
import Theorems.hex_ef.hex_6a.Thm_Formalism_L2_Col_clS_phi_bd
import Theorems.hex_49.hex_08.Thm_Formalism_L2_Col_clS_phi_congr
import Theorems.hex_f1.hex_32.Thm_Formalism_L2_Col_clS_chArg_bd
import Theorems.hex_f4.hex_95.Thm_Formalism_L2_Col_free_argument_integral
import Theorems.hex_7e.hex_f5.Thm_Formalism_L2_Col_clS_G_congr
import Theorems.hex_77.hex_a0.Thm_Formalism_L2_Col_clS_rp_spec
import Theorems.hex_d7.hex_86.Thm_Formalism_L2_Col_clS_bd_of_congr
import Theorems.hex_3d.hex_48.Thm_Formalism_L2_Col_free_point_block_entry
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_08.hex_70.Thm_Formalism_L2_Col_ciIntAt_neg
import Theorems.hex_fc.hex_15.Thm_Formalism_L2_Col_ciIntAt_sub
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_7a.hex_86.Thm_Formalism_L2_Col_ciSingle_mem
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_4f.hex_95.Thm_Formalism_L2_Ker_IntOff_zero
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_8e.hex_ae.Thm_Formalism_L2_Th1_F_ThreeTermRelation_step
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_c9.hex_f6.Thm_Formalism_MainNotions_OrbitPlaces_KG_step
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Classical
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ} {K : Type} [Field K] {n' n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (hp : q.Prime)
    (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = q) (psi : E → K) (D a b e : ℕ)
    (hadd : ∀ x y : E, IntAt P ((q : E) ^ D * x) → IntAt P ((q : E) ^ D * y) → psi (x + y) = psi x * psi y)
    (hint : ∀ x : E, IntAt P x → psi x = 1) (Ψ : Loc.SF E K (n' + (c + 1)) (n + c))
    (hsupp : ∀ x, Ψ x ≠ 0 → ∀ s l, IntAt P ((q : E) ^ a * x (Pi.single s 1) l)) (haD : a ≤ D)
    (hinv : ∀ x z, (∀ s l, IntAt P (((q : E) ^ b)⁻¹ * z (Pi.single s 1) l)) → Ψ (x + z) = Ψ x)
    {r : Sp E (n' + (c + 1)) ≃ₗ[E] Sp E (n' + (c + 1))} (hr : r ∈ Loc.R1 E n' (c + 1)) {g : Sp E n' ≃ₗ[E] Sp E n'} (hgG : g ∈ GLint E n' P)
    (hg : ∀ x, r (Loc.inX E n' (c + 1) x) = Loc.inX E n' (c + 1) (g x)) (hre : ∀ s s', IntAt P ((q : E) ^ e * r (Pi.single s 1) s'))
    (heD : e ≤ D) (A B : ℕ) (hA : a + (c + 1) * e ≤ A) (hB : b ≤ B) (wt : K) (y : HomE E n' n) :
    Loc.E1 (n' := n') (c' := c + 1) (n := n) (c := c) psi (LocE.valsQ E q A B) wt (fun x => Ψ (x ∘ₗ r.toLinearMap)) y =
      psi (Loc.n1Arg r) * Loc.E1 (n' := n') (c' := c + 1) (n := n) (c := c) psi (LocE.valsQ E q A B) wt Ψ (y ∘ₗ g.toLinearMap) := by
  have hq0 : (q : E) ≠ 0 := ciQ_ne_zero hu
  have hr1 : Loc.R1cond E n' (c + 1) r := hr.1

  have hterm : ∀ t : Loc.FC n' (c + 1) n c → E,
      Ψ (Loc.xx1 y t ∘ₗ r.toLinearMap) * psi (-Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y t)) =
        psi (Loc.n1Arg r) * clS_G psi Ψ (y ∘ₗ g.toLinearMap) (freeCoordinatesTransform y r t) := by
    intro t
    have e1 := clS_comp hr1 hg y t
    have e2 := clS_chArg hr1 y t
    rw [e1] at e2
    unfold clS_G
    rw [e1]
    by_cases h0 : Ψ (Loc.xx1 (y ∘ₗ g.toLinearMap) (freeCoordinatesTransform y r t)) = 0
    · rw [h0, zero_mul, zero_mul, mul_zero]
    · have hx : -Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y t) =
          Loc.n1Arg r + -Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 (y ∘ₗ g.toLinearMap) (freeCoordinatesTransform y r t)) := by
        rw [e2]
        ring
      rw [hx, hadd _ _ (clS_bd_mono (free_argument_integral hre) heD) (clS_bd_neg (clS_bd_mono (clS_chArg_bd (hsupp _ h0)) haD))]
      ring

  have hsum : ∑ t ∈ Fintype.piFinset (fun _ : Loc.FC n' (c + 1) n c => LocE.valsQ E q A B), clS_G psi Ψ (y ∘ₗ g.toLinearMap) (freeCoordinatesTransform y r t) =
      ∑ u ∈ Fintype.piFinset (fun _ : Loc.FC n' (c + 1) n c => LocE.valsQ E q A B), clS_G psi Ψ (y ∘ₗ g.toLinearMap) u := by
    by_cases hyg : ∀ s l, IntAt P ((q : E) ^ a * (y ∘ₗ g.toLinearMap) (Pi.single s 1) l)
    ·
      have hgi : g.symm ∈ GLint E n' P := (GLint E n' P).inv_mem hgG
      have hy : ∀ s l, IntAt P ((q : E) ^ a * y (Pi.single s 1) l) := by
        intro s l
        have e0 : y (Pi.single s 1) l = (y ∘ₗ g.toLinearMap) (g.symm (Pi.single s 1)) l := by
          show _ = y (g (g.symm _)) l
          rw [LinearEquiv.apply_symm_apply]
        rw [e0, clS_apply_sum]
        refine clS_bd_sum _ _ fun j _ => ?_
        have h1 : IntAt P (g.symm (Pi.single s 1) j) := (ciMem_stdAt P _).1 ((hgi _).2 (ciSingle_mem s)) j
        have e3 : (q : E) ^ a * (g.symm (Pi.single s 1) j * (y ∘ₗ g.toLinearMap) (Pi.single j 1) l) =
            g.symm (Pi.single s 1) j * ((q : E) ^ a * (y ∘ₗ g.toLinearMap) (Pi.single j 1) l) := by ring
        rw [e3]
        exact h1.mul (hyg j l)
      have hlev : ∀ p : Loc.FC n' (c + 1) n c, a + (p.1.2.1 - n' + 1) * e ≤ A := by
        intro p
        have h1 := p.1.2.2
        exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right e (by omega)) a) hA

      have hTW : ∀ t : Loc.FC n' (c + 1) n c → E, (∀ p, IntAt P ((q : E) ^ (a + (p.1.2.1 - n' + 1) * e) * t p)) →
          ∀ p, IntAt P ((q : E) ^ (a + (p.1.2.1 - n' + 1) * e) * freeCoordinatesTransform y r t p) := by
        intro t ht p
        rw [clS_T_eq hr1]
        exact clS_bd_add (ht p) (clS_phi_bd hy hre p fun p' _ => ht p')
      refine clS_sum_perm _ ((Fintype.piFinset fun _ : Loc.FC n' (c + 1) n c => LocE.valsQ E q A B).filter fun t =>
        ∀ p, IntAt P ((q : E) ^ (a + (p.1.2.1 - n' + 1) * e) * t p)) (Finset.filter_subset _ _) (freeCoordinatesTransform y r)
        (fun t p => clS_rp P q A B (freeCoordinatesTransform y r t p)) (clS_G psi Ψ (y ∘ₗ g.toLinearMap)) ?_ ?_ ?_ ?_ ?_
      ·
        intro t ht h
        refine Finset.mem_filter.2 ⟨ht, ?_⟩
        have hΨ : Ψ (Loc.xx1 (y ∘ₗ g.toLinearMap) (freeCoordinatesTransform y r t)) ≠ 0 := left_ne_zero_of_mul h
        have hT : ∀ p, IntAt P ((q : E) ^ a * freeCoordinatesTransform y r t p) := by
          intro p
          have h1 := hsupp _ hΨ p.1.2 p.1.1
          rwa [free_point_column_formula, dif_pos p.2] at h1
        have key : ∀ N : ℕ, ∀ p : Loc.FC n' (c + 1) n c, p.1.2.1 - n' ≤ N → IntAt P ((q : E) ^ (a + (p.1.2.1 - n' + 1) * e) * t p) := by
          intro N
          induction N with
          | zero =>
            intro p hpN
            have e0 : t p = freeCoordinatesTransform y r t p - clS_phi y r t p := by rw [clS_T_eq hr1]; ring
            rw [e0]
            exact clS_bd_sub (clS_bd_mono (hT p) (Nat.le_add_right _ _)) (clS_phi_bd hy hre p fun p' hp' => absurd hp' (by omega))
          | succ N ih =>
            intro p hpN
            have e0 : t p = freeCoordinatesTransform y r t p - clS_phi y r t p := by rw [clS_T_eq hr1]; ring
            rw [e0]
            exact clS_bd_sub (clS_bd_mono (hT p) (Nat.le_add_right _ _)) (clS_phi_bd hy hre p fun p' hp' => ih p' (by omega))
        exact fun p => key _ p le_rfl
      ·
        intro u hu' h
        refine Finset.mem_filter.2 ⟨hu', fun p => ?_⟩
        have hΨ : Ψ (Loc.xx1 (y ∘ₗ g.toLinearMap) u) ≠ 0 := left_ne_zero_of_mul h
        have h1 := hsupp _ hΨ p.1.2 p.1.1
        rw [free_point_column_formula, dif_pos p.2] at h1
        exact clS_bd_mono h1 (Nat.le_add_right _ _)
      ·
        intro t ht
        have ht2 := (Finset.mem_filter.1 ht).2
        have hsp := fun p => clS_rp_spec hq hu hp hcard (A := A) (B := B) (clS_bd_mono (hTW t ht2 p) (hlev p))
        exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun p => (hsp p).1, fun p => clS_bd_of_congr hq0 (hTW t ht2 p) (hsp p).2⟩
      ·
        intro t ht t' ht' hσ
        have ht1 := Fintype.mem_piFinset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).1
        have ht1' := Fintype.mem_piFinset.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ht')).1
        have ht2 := (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
        have ht2' := (Finset.mem_filter.1 (Finset.mem_coe.1 ht')).2
        have hsp := fun p => clS_rp_spec hq hu hp hcard (A := A) (B := B) (clS_bd_mono (hTW t ht2 p) (hlev p))
        have hsp' := fun p => clS_rp_spec hq hu hp hcard (A := A) (B := B) (clS_bd_mono (hTW t' ht2' p) (hlev p))
        have step : ∀ p : Loc.FC n' (c + 1) n c, (∀ p' : Loc.FC n' (c + 1) n c, p'.1.2.1 - n' < p.1.2.1 - n' → t p' = t' p') → t p = t' p := by
          intro p hlow
          refine clS_rep_unique hq hu hp (ht1 p) (ht1' p) ?_
          have e0 : clS_rp P q A B (freeCoordinatesTransform y r t p) = clS_rp P q A B (freeCoordinatesTransform y r t' p) := congrFun hσ p
          have e1 : (t p - t' p) / (q : E) ^ B = (freeCoordinatesTransform y r t p - clS_rp P q A B (freeCoordinatesTransform y r t p)) / (q : E) ^ B -
              (freeCoordinatesTransform y r t' p - clS_rp P q A B (freeCoordinatesTransform y r t' p)) / (q : E) ^ B := by
            rw [e0, clS_T_eq hr1, clS_T_eq hr1, clS_phi_congr y r p hlow]
            ring
          rw [e1]
          exact ciIntAt_sub (hsp p).2 (hsp' p).2
        have key : ∀ N : ℕ, ∀ p : Loc.FC n' (c + 1) n c, p.1.2.1 - n' ≤ N → t p = t' p := by
          intro N
          induction N with
          | zero => exact fun p hpN => step p fun p' hp' => absurd hp' (by omega)
          | succ N ih => exact fun p hpN => step p fun p' hp' => ih p' (by omega)
        exact funext fun p => key _ p le_rfl
      ·
        intro t ht
        have ht2 := (Finset.mem_filter.1 ht).2
        refine clS_G_congr hq0 psi hadd hint Ψ hsupp haD hinv hB _ _ _ fun p => ?_
        have h1 := (clS_rp_spec hq hu hp hcard (A := A) (B := B) (clS_bd_mono (hTW t ht2 p) (hlev p))).2
        have e1 : (clS_rp P q A B (freeCoordinatesTransform y r t p) - freeCoordinatesTransform y r t p) / (q : E) ^ B =
            -((freeCoordinatesTransform y r t p - clS_rp P q A B (freeCoordinatesTransform y r t p)) / (q : E) ^ B) := by ring
        rw [e1]
        exact ciIntAt_neg h1
    ·
      have hG0 : ∀ u, clS_G psi Ψ (y ∘ₗ g.toLinearMap) u = 0 := by
        intro u
        by_contra hne
        have hΨ : Ψ (Loc.xx1 (y ∘ₗ g.toLinearMap) u) ≠ 0 := left_ne_zero_of_mul hne
        refine hyg fun s l => ?_
        have h1 := hsupp _ hΨ (Fin.castAdd (c + 1) s) (Fin.castAdd c l)
        rwa [free_point_block_entry] at h1
      rw [Finset.sum_eq_zero fun t _ => hG0 _, Finset.sum_eq_zero fun u _ => hG0 u]
  show wt ^ _ * ∑ t ∈ _, Ψ (Loc.xx1 y t ∘ₗ r.toLinearMap) * psi (-Loc.chArg (n' := n') (c' := c + 1) (n := n) (c := c) (Loc.xx1 y t)) =
    psi (Loc.n1Arg r) * (wt ^ _ * ∑ u ∈ _, clS_G psi Ψ (y ∘ₗ g.toLinearMap) u)
  rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum, hsum]
  ring
end Formalism.L2.Col
