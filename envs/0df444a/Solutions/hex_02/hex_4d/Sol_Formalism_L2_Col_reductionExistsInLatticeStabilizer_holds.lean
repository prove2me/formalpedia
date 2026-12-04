-- Prove2me | solution 1 for Formalism.L2.Col.reductionExistsInLatticeStabilizer_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:07:59.277797+00:00
-- url     : https://prove2.me/submissions/46b8d36b-8d44-4435-8eb3-7858d3ec6f1d

import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Theorems.hex_2b.hex_7f.Thm_Formalism_L2_Col_firstUnfolding_omega_factor
import Theorems.hex_a2.hex_ee.Thm_Formalism_L2_Col_ocbA_om_ne
import Theorems.hex_49.hex_1d.Thm_Formalism_L2_Col_ocbA_res_om
import Theorems.hex_f1.hex_08.Thm_Formalism_L2_Col_ocbA_red_exists
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_09.hex_76.Thm_Formalism_L2_Col_ciLift_mk
import Theorems.hex_10.hex_08.Thm_Formalism_L2_Col_ciQ_mem
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_3b.hex_81.Thm_Formalism_L2_Col_firstUnfolding_eq_zero_of_not_integral
import Theorems.hex_97.hex_92.Thm_Formalism_L2_Col_firstUnfolding_reduction_eq
import Theorems.hex_29.hex_8d.Thm_Formalism_L2_Col_ocbPhiGS_red
import Theorems.hex_e1.hex_17.Thm_Formalism_L2_Col_ocbPhiGS_supp
import Theorems.hex_a4.hex_ab.Thm_Formalism_L2_Col_ocbRanks_step
import Theorems.hex_3a.hex_90.Thm_Formalism_L2_Col_ocbT_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_0c.hex_b3.Thm_P2M_Formalism_L2_Col_ocbS_atN_toLin__e12e146aa77f
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
namespace Formalism.L2.Col
theorem _root_.solution (σ : X.K →+* ℂ) (m2 : ℕ) : ReductionExistsInLatticeStabilizer Ch sel mu cst σ m2 := by
  intro hB i hi P hP h₀ hh₀
  classical
  have hq : ((qOf P.1 : ℕ) : 𝓞 X.E) ∈ P.1.asIdeal := ciQ_mem P.1
  have hu := ciQ_notMem_sq hB.hX hB.hPr hP
  have hp := ciQOf_prime hB.hPr hP
  have hcard := ciCard P.1
  have hq0 : (qOf P.1 : X.E) ≠ 0 := ciQ_ne_zero hu
  have hlam : lamYat (Pr := Pr) (R := R) (i + 1) P.1 =
      LocE.lamY P.1 (qOf P.1) (R.N (i + 1)) (cOf R (i + 1)) (fun i => i + 1) := by
    unfold lamYat
    rw [if_pos hP]
  rw [hlam] at hh₀
  refine ⟨ocbA_red_exists hq0 hh₀, fun hbar hred₀ => ?_⟩
  have hr := ocbRanks_step (R := R) hB.hm hi
  have hc' : cOf R i = cOf R (i + 1) + 1 := by
    unfold cOf
    have := hB.hm
    omega
  have hPhi : PhiAt Ch mu cst.sharp i P.1 = LocE.PhiGS (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k (R.m / 2 - 1)
      (R.k + R.m - 1) R.t (i + 1) (cOf R i) (R.N i) (cOf R (i + 1)) (R.N (i + 1)) := by
    unfold PhiAt
    rw [if_pos hP, hB.sharp]
    rfl
  let Φ : Loc.SF X.E X.K (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)) :=
    LocE.PhiGS (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k (R.m / 2 - 1) (R.k + R.m - 1) R.t (i + 1) (cOf R i) (R.N i)
      (cOf R (i + 1)) (R.N (i + 1))
  let Φr := @ocbPhiS (𝓞 X.E ⧸ P.1.asIdeal) (resField P.1) (ocbPsiC Ch σ P.1) (ocbChiC Ch σ P.1) R.k R.m R.t (i + 1) (R.N i)
    (cOf R (i + 1)) (R.N (i + 1))
  obtain ⟨htsupp, htred⟩ := ocbT_trans hq0 σ hc' hh₀ hred₀ Φ Φr
    (fun y hy => ocbPhiGS_supp (psi0P Ch P.1) (chiP Ch P.1) hr hc' y hy)
    (fun y ybar hint hrd => ocbPhiGS_red hq hu σ (psi0P Ch P.1) (chiP Ch P.1) hr hc' y ybar hint hrd)
  let Ψ : Loc.SF X.E X.K (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1)) := fun x => Φ (h₀.symm.toLinearMap ∘ₗ x)
  let Ψr := Loc.om (fun _ => (1 : ℂ)) (fun _ => (0 : ℤ)) 1 (LinearEquiv.refl (𝓞 X.E ⧸ P.1.asIdeal) _) hbar Φr
  have hΨr : ∀ y ybar, (∀ l s, l < R.N (i + 1) + cOf R (i + 1) → s < R.N i + cOf R i →
      IntAt P.1 (ocbBEnt (R.N i) (R.N (i + 1)) (qOf P.1) y l s)) →
      (∀ l s, l < R.N (i + 1) + cOf R (i + 1) → s < R.N i + cOf R i →
        Loc.atN (ybar (Loc.eN _ _ s)) l = redP P.1 (ocbBEnt (R.N i) (R.N (i + 1)) (qOf P.1) y l s)) → σ (Ψ y) = Ψr ybar := by
    intro y ybar hint hrd
    exact (htred y ybar hint hrd).trans (ocbA_res_om hbar Φr ybar).symm
  have hpsi : ∀ a, IntAt P.1 a → σ (cst.psi P (a / (qOf P.1 : X.E))) = (fun u => ocbPsiC Ch σ P.1 u) (redP P.1 a) := by
    intro a ha
    rw [hB.psi0 P a hP ha]
    rfl
  have hE1 : ∀ A' B' xj, E1at Ch sel mu { cst with A := A', B := B' } i P 1 h₀ xj =
      Loc.om (muAt Ch sel mu cst i P) (LocE.vP P.1 (qOf P.1)) (cst.sq P) (1 : AutY X R i) h₀ (fun _ => (1 : X.K)) 0 *
        Loc.E1 (cst.psi P) (LocE.valsQ X.E (qOf P.1) A' B') (((qOf P.1 : X.K) ^ B')⁻¹) Ψ xj := by
    intro A' B' xj
    unfold E1at omPhi
    rw [firstUnfolding_omega_factor, show PhiAt Ch mu ({ cst with A := A', B := B' } : LocCst X (rowSG Pr sel mu)).sharp i P.1 = Φ from hPhi]
    rfl
  have hC : Loc.om (muAt Ch sel mu cst i P) (LocE.vP P.1 (qOf P.1)) (cst.sq P) (1 : AutY X R i) h₀ (fun _ => (1 : X.K)) 0 ≠ 0 := by
    unfold muAt
    exact ocbA_om_ne hq hu _ _ _ hh₀
  unfold FiniteSumNonzeroLargeDepth ocbNeAt ocbNe
  constructor
  · rintro ⟨A₀, B₀, hAB⟩
    have h1 := hAB (max A₀ (cOf R (i + 1) + 1)) (max B₀ 1) (le_max_left _ _) (le_max_left _ _)
    obtain ⟨xj, hxj⟩ := Function.ne_iff.1 h1
    rw [Pi.zero_apply, hE1] at hxj
    have hE := right_ne_zero_of_mul hxj
    have hxI : ocbXInt P.1 xj := by
      by_contra hn
      exact hE (firstUnfolding_eq_zero_of_not_integral hc' Ψ htsupp _ _ _ xj hn)
    let xbj : (Fin (R.N i) → 𝓞 X.E ⧸ P.1.asIdeal) →ₗ[𝓞 X.E ⧸ P.1.asIdeal] (Fin (R.N (i + 1)) → 𝓞 X.E ⧸ P.1.asIdeal) :=
      Matrix.toLin' (Matrix.of fun l s => redP P.1 (Loc.atN (xj (Loc.eN X.E (R.N i) s.1)) l.1))
    have hxR : ocbXRed P.1 xj xbj := by
      intro l s hl hs
      show Loc.atN (Matrix.toLin' _ (Loc.eN _ (R.N i) s)) l = _
      rw [ocbS_atN_toLin' _ hl hs]
      rfl
    have heq := firstUnfolding_reduction_eq hq hu hp hcard hc' σ Ψ Ψr htsupp hΨr (cst.psi P) (fun u => ocbPsiC Ch σ P.1 u) hpsi
      (le_max_right A₀ (cOf R (i + 1) + 1)) (le_max_right B₀ 1) xj xbj hxI hxR
    refine ⟨xbj, fun h0 => hE (σ.injective ?_)⟩
    rw [heq, map_zero]
    exact mul_eq_zero_of_right _ h0
  · rintro ⟨xbj, hne⟩
    refine ⟨cOf R (i + 1) + 1, 1, fun A' B' hA hB' hzero => ?_⟩
    let xj : (Fin (R.N i) → X.E) →ₗ[X.E] (Fin (R.N (i + 1)) → X.E) :=
      Matrix.toLin' (Matrix.of fun l s => algebraMap (𝓞 X.E) X.E (ciLift P.1 (Loc.atN (xbj (Loc.eN _ (R.N i) s.1)) l.1)))
    have hxI : ocbXInt P.1 xj := by
      intro l s hl hs
      show IntAt P.1 (Loc.atN (Matrix.toLin' _ (Loc.eN X.E (R.N i) s)) l)
      rw [ocbS_atN_toLin' _ hl hs]
      exact IntAt.coe P.1 _
    have hxR : ocbXRed P.1 xj xbj := by
      intro l s hl hs
      show _ = redP P.1 (Loc.atN (Matrix.toLin' _ (Loc.eN X.E (R.N i) s)) l)
      rw [ocbS_atN_toLin' _ hl hs, Matrix.of_apply, reduction_coe, ciLift_mk]
    have heq := firstUnfolding_reduction_eq hq hu hp hcard hc' σ Ψ Ψr htsupp hΨr (cst.psi P) (fun u => ocbPsiC Ch σ P.1 u) hpsi
      hA hB' xj xbj hxI hxR
    have h1 := congrFun hzero xj
    rw [hE1, Pi.zero_apply] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left hC
    rw [h2, map_zero] at heq
    exact hne ((mul_eq_zero.1 heq.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)))
end Formalism.L2.Col
