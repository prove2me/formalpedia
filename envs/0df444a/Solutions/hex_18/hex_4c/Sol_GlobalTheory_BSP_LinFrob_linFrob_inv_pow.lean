-- Prove2me | solution 1 for GlobalTheory.BSP.LinFrob.linFrob_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:26:46.278454+00:00
-- url     : https://prove2.me/submissions/26ab5aa6-adc0-4783-8f98-869506800071

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomEisensteinSpanAndNonZeroDivisorStatement
import Definitions.hex_be.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismCoverInjectiveAndDescentStatement
import Definitions.hex_fc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteProjectiveModuleElementDescentEqualizerStatement
import Definitions.hex_bb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveAndRangeOfPrismCoverStatement
import Definitions.hex_f7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearizedFrobeniusInvertibleUpToPow
import Theorems.hex_d0.hex_d0.Thm_GlobalTheory_BSP_LinFrob_induction_bc
import Theorems.hex_a6.hex_a7.Thm_GlobalTheory_BSP_LinFrob_ker_gen
import Theorems.hex_6c.hex_d5.Thm_GlobalTheory_BSP_LinFrob_img_gen
import Theorems.hex_57.hex_41.Thm_GlobalTheory_BSP_LinFrob_smul_pow_two_mul
import Theorems.hex_47.hex_76.Thm_GlobalTheory_BSP_LinFrob_piMap_apply
import Theorems.hex_25.hex_42.Thm_GlobalTheory_BSP_LinFrob_piMapMul_apply
import Theorems.hex_6e.hex_c0.Thm_GlobalTheory_BSP_LinFrob_mul_eq_smul_comm
import Theorems.hex_5c.hex_a7.Thm_GlobalTheory_BSP_LinFrob_map_A_mul
import Theorems.hex_21.hex_ac.Thm_GlobalTheory_BSP_LinFrob_exists_kappa
import Theorems.hex_d7.hex_7f.Thm_GlobalTheory_BSP_LinFrob_descent_compat
import Theorems.hex_7d.hex_10.Thm_GlobalTheory_BSP_LinFrob_coord_relation
import Theorems.hex_d7.hex_58.Thm_GlobalTheory_Prism_SemiBC_finite_projective
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_T_breuilKisinHom_eisenstein_span_and_nonZeroDivisor
import Theorems.hex_3b.hex_95.Thm_GlobalTheory_T_exists_prism_cover_receiving_breuilKisin
import Theorems.hex_4b.hex_39.Thm_GlobalTheory_T_finite_projective_module_element_descent_equalizer
import Theorems.hex_91.hex_e7.Thm_GlobalTheory_T_injective_and_range_of_prism_cover
import Theorems.hex_2f.hex_2b.Thm_GlobalTheory_T_prism_cover_injective_and_descent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.LinFrob
open scoped Matrix
set_option maxHeartbeats 400000
namespace GlobalTheory.BSP.LinFrob
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (d : ℕ) (S : Strat bk d)
    (B : Obj l ↥(OL K)) (N : Type) [AddCommGroup N] [Module B.A N] (V : Eval S B N) (t : B.A), t ∈ B.I →
    ∀ Ψ : N →ₛₗ[B.D.φ] N, IsPsi V t Ψ → ∀ (P : Type) [AddCommGroup P] [Module B.A P] (u : N →ₛₗ[B.D.φ] P),
    SemiBC u → ∀ L : P →ₗ[B.A] N, (∀ x, L (u x) = Ψ x) →
    ∃ n : ℕ, (∀ y, L y = 0 → t ^ n • y = 0) ∧ ∀ x, ∃ y, L y = t ^ n • x := by
  intro l _ K bk d S B N _ _ V t ht Ψ hΨ P _ _ u hu L hL
  haveI := V.fin
  haveI := V.proj
  obtain ⟨hPf, hPp⟩ := hu.finite_projective
  obtain ⟨C, h, ⟨f⟩, hC⟩ := GlobalTheory.T.exists_prism_cover_receiving_breuilKisin l K bk B
  obtain ⟨D, p, q, hpo⟩ := hC.stable.po C h
  obtain ⟨hinj, heq⟩ := GlobalTheory.T.prism_cover_injective_and_descent l ↥(OL K) B C h hC
  obtain ⟨hEC, hEnzd⟩ := GlobalTheory.T.breuilKisinHom_eisenstein_span_and_nonZeroDivisor l K bk C f
  obtain ⟨hVinj, -⟩ := GlobalTheory.T.injective_and_range_of_prism_cover l K bk d S B C N V h f hC
  obtain ⟨κ, hκbc, hκu⟩ := exists_kappa V hu h f
  obtain ⟨κD, hκDbc, hκDu⟩ := exists_kappa V hu (p.comp h) (p.comp f)
  have htC : h.f t ∈ C.I := h.f_I t ht
  rw [hEC] at htC
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 htC
  have hAC := map_A_mul S (BK.hf f)
  have hA'C := mul_eq_smul_comm (pow_mem hEnzd S.b) hAC
  have hR := coord_relation V hΨ hu L hL h f hEnzd κ hκu c hc

  have hV2 : ∀ x, V.v (p.comp h) (q.comp f) x = V.v (q.comp h) (q.comp f) x := fun x =>
    congrArg (fun a : Hom B D => V.v a (q.comp f) x) hpo.comm
  have e1 : ∀ x, V.v (p.comp h) (p.comp f) x =
      (S.ε (p.comp f) (q.comp f)) *ᵥ (fun j => q.f (V.v h f x j)) := fun x =>
    (V.v_ε (p.comp h) (p.comp f) (q.comp f) x).trans (congrArg (Matrix.mulVec (S.ε (p.comp f) (q.comp f)))
      ((hV2 x).trans (funext fun j => V.v_nat q h f x j)))
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : (Fin d → C.A) →ₛₗ[p.f] (Fin d → D.A), ∀ z, u₁ z = fun i => p.f (z i) :=
    ⟨piMap p.f, piMap_apply p.f⟩
  obtain ⟨u₂, hu₂⟩ : ∃ u₂ : (Fin d → C.A) →ₛₗ[q.f] (Fin d → D.A),
      ∀ z, u₂ z = ((S.ε (p.comp f) (q.comp f)).map D.D.φ) *ᵥ (fun i => q.f (z i)) :=
    ⟨piMapMul q.f _, piMapMul_apply q.f _⟩
  have hw1 : ∀ y, κD y = u₁ (κ y) := by
    intro y
    refine induction_bc hu (fun y => κD y = u₁ (κ y)) (fun x => ?_)
      (fun y z (hy : κD y = _) (hz : κD z = _) => ?_) (fun b y (hy : κD y = _) => ?_) y
    · exact (funext fun i => (hκDu x i).trans ((congrArg D.D.φ (V.v_nat p h f x i)).trans
        ((p.f_φ _).symm.trans (congrArg p.f (hκu x i).symm)))).trans (hu₁ _).symm
    · exact (κD.map_add y z).trans ((congrArg₂ (· + ·) hy hz).trans
        ((congrArg u₁ (κ.map_add y z)).trans (u₁.map_add _ _)).symm)
    · exact (κD.map_smulₛₗ b y).trans ((congrArg ((p.comp h).f b • ·) hy).trans
        ((congrArg u₁ (κ.map_smulₛₗ b y)).trans (u₁.map_smulₛₗ _ _)).symm)
  have hw2 : ∀ y, κD y = u₂ (κ y) := by
    intro y
    refine induction_bc hu (fun y => κD y = u₂ (κ y)) (fun x => ?_)
      (fun y z (hy : κD y = _) (hz : κD z = _) => ?_) (fun b y (hy : κD y = _) => ?_) y
    · refine (funext fun i => ?_).trans (hu₂ _).symm
      exact (hκDu x i).trans ((congrArg (fun v => D.D.φ (v i)) (e1 x)).trans
        ((RingHom.map_mulVec D.D.φ _ _ i).trans
          (congrArg (fun v => (((S.ε (p.comp f) (q.comp f)).map D.D.φ) *ᵥ v) i)
            (funext fun j => (q.f_φ _).symm.trans (congrArg q.f (hκu x j).symm)))))
    · exact (κD.map_add y z).trans ((congrArg₂ (· + ·) hy hz).trans
        ((congrArg u₂ (κ.map_add y z)).trans (u₂.map_add _ _)).symm)
    · have hb : (p.comp h).f b = q.f (h.f b) := RingHom.congr_fun (congrArg Hom.f hpo.comm) b
      exact (κD.map_smulₛₗ b y).trans ((congrArg ((p.comp h).f b • ·) hy).trans
        ((congrArg (· • u₂ (κ y)) hb).trans ((congrArg u₂ (κ.map_smulₛₗ b y)).trans (u₂.map_smulₛₗ _ _)).symm))
  haveI := hPf
  haveI := hPp
  obtain ⟨hκinj, hdesc⟩ := GlobalTheory.T.finite_projective_module_element_descent_equalizer B.A C.A D.A h.f p.f q.f (congrArg Hom.f hpo.comm) hinj
    (fun b hb => heq D p q hpo b hb) P (Fin d → C.A) (Fin d → D.A) κ u₁ u₂ κD hκbc hκDbc hw1 hw2
  refine ⟨2 * (S.a + S.b), fun y hy => ?_, fun x => ?_⟩
  ·
    have h0 : t ^ (S.a + S.b) • y = 0 := hκinj (((κ.map_smulₛₗ _ _).trans
      ((congrArg (· • κ y) ((map_pow h.f t _).trans (congrArg (· ^ (S.a + S.b)) hc.symm))).trans
        (ker_gen hA'C ((hR y).symm.trans ((congrArg (V.v h f) hy).trans (map_zero _)))))).trans (map_zero κ).symm)
    exact smul_pow_two_mul h0
  ·
    have hcomp : u₁ ((h.f t ^ (S.a + S.b) * (BK.hf f bk.E ^ S.a * c ^ S.b)) •
        ((S.A'.map (BK.hf f)) *ᵥ (V.v h f x))) = u₂ ((h.f t ^ (S.a + S.b) * (BK.hf f bk.E ^ S.a * c ^ S.b)) •
        ((S.A'.map (BK.hf f)) *ᵥ (V.v h f x))) :=
      (hu₁ _).trans ((descent_compat S f p q c (h.f t) (RingHom.congr_fun (congrArg Hom.f hpo.comm) t) hc
        (V.v h f x) ((funext fun i => (V.v_nat p h f x i).symm).trans (e1 x))).trans (hu₂ _).symm)
    obtain ⟨y, hy⟩ := hdesc _ hcomp
    refine ⟨y, hVinj ?_⟩
    have e3 : c ^ S.a • (S.A.map (BK.hf f)) *ᵥ ((h.f t ^ (S.a + S.b) * (BK.hf f bk.E ^ S.a * c ^ S.b)) •
        ((S.A'.map (BK.hf f)) *ᵥ (V.v h f x))) = h.f t ^ (2 * (S.a + S.b)) • V.v h f x :=
      img_gen hAC hc.symm _
    exact (hR y).trans ((congrArg (fun v => c ^ S.a • (S.A.map (BK.hf f)) *ᵥ v) hy).trans
      (e3.trans (((V.v h f).map_smulₛₗ _ _).trans (congrArg (· • V.v h f x) (map_pow h.f t _))).symm))
end GlobalTheory.BSP.LinFrob
