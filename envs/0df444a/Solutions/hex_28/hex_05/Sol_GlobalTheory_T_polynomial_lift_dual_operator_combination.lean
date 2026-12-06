-- Prove2me | solution 1 for GlobalTheory.T.polynomial_lift_dual_operator_combination
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:59:23.912332+00:00
-- url     : https://prove2.me/submissions/d445ca4c-83fb-4c7a-b814-bcd6e23dcd08

import Mathlib
import Definitions.hex_61.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombination
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_82.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombinationStatement
import Theorems.hex_de.hex_c9.Thm_Formalism_FourierDecayAlt_P_JCx2_bc_JF_smul
import Theorems.hex_c5.hex_b7.Thm_Formalism_FourierDecayAlt_P_PBN_cell_dom
import Theorems.hex_f9.hex_ca.Thm_Formalism_FourierDecayAlt_P_PBN_cpt_smul
import Theorems.hex_e9.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBN_jf_congr_pos
import Theorems.hex_ba.hex_45.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_const
import Theorems.hex_88.hex_2e.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_det
import Theorems.hex_3f.hex_e9.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mono
import Theorems.hex_83.hex_33.Thm_Formalism_FourierDecayAlt_P_PartialDerivativeAlgebra_pd_mul
import Theorems.hex_60.hex_f9.Thm_Formalism_FourierDecayAlt_P_TLB_radIs_add
import Theorems.hex_8d.hex_1a.Thm_Formalism_FourierDecayAlt_P_TLB_radIs_smul
import Theorems.hex_a0.hex_0f.Thm_Formalism_FourierDecayAlt_P_TLB_radIs_zero
import Theorems.hex_8d.hex_14.Thm_Formalism_FourierDecayAlt_P_TLB_wCell_om
import Theorems.hex_a5.hex_00.Thm_Formalism_FourierDecayAlt_P_actual_algebra_facts
import Theorems.hex_29.hex_7d.Thm_Formalism_FourierDecayAlt_P_big_cell_values
import Theorems.hex_06.hex_35.Thm_Formalism_FourierDecayAlt_P_zhat_pd
import Theorems.hex_c4.hex_13.Thm_Formalism_FourierDecayAlt_TL_bFromCap
import Theorems.hex_4e.hex_24.Thm_GlobalTheory_HatNF_MirrorLift_act_fns
import Theorems.hex_b2.hex_07.Thm_GlobalTheory_HatNF_MirrorLift_coef_poly
import Theorems.hex_72.hex_72.Thm_GlobalTheory_HatNF_MirrorLift_cpt_cap
import Theorems.hex_3e.hex_80.Thm_GlobalTheory_HatNF_MirrorLift_cpt_mul
import Theorems.hex_28.hex_48.Thm_GlobalTheory_HatNF_MirrorLift_dZ_eq
import Theorems.hex_79.hex_0c.Thm_GlobalTheory_HatNF_MirrorLift_dZ_ne
import Theorems.hex_30.hex_32.Thm_GlobalTheory_HatNF_MirrorLift_group_identity
import Theorems.hex_97.hex_63.Thm_GlobalTheory_HatNF_MirrorLift_jf_mul_det
import Theorems.hex_cc.hex_f9.Thm_GlobalTheory_HatNF_MirrorLift_jf_sum
import Theorems.hex_c2.hex_64.Thm_GlobalTheory_HatNF_MirrorLift_mulAt_pow
import Theorems.hex_2c.hex_47.Thm_GlobalTheory_HatNF_MirrorLift_rad_cap
import Theorems.hex_b8.hex_92.Thm_GlobalTheory_HatNF_polyOp_ok
import Theorems.hex_01.hex_a9.Thm_GlobalTheory_T_quantumMinor_sum_polynomialOperator
import Theorems.hex_17.hex_71.Thm_GlobalTheory_T_rightOperatorDual_mem_of_infinite
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
namespace GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end GlobalTheory.HatNF.MirrorLift
end
section
namespace GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section group
variable {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ)
end group
end
end GlobalTheory.HatNF.MirrorLift
end
section
namespace GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section radial
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} {X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π'}
  {μ : Measure (Mt P.k P.r)} {L : LevelData (RA P Bs) P.r} {st : Start (RA P Bs)} {l0 : ℕ}
theorem lift_regular {d : Q.NFData P (RA P Bs)} (hD : P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0) (hd : IsNF X d)
    (y : ℝ) (h1 : (y : ℂ) ∈ st.inv) (h2 : (y : ℂ) - 1 ∈ st.inv) :
    PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (rhv d y) := by
  have hy : star (y : ℂ) = y := Complex.conj_ofReal y
  obtain ⟨hA, hC, -⟩ := actual_algebra_facts Wp Wq P _ _ _ _ X μ L st l0 hD
  have hB := (TL.bFromCap _ P.r L st hA y hy h1 (Or.inl h2)).2
  have hL := hD.2.2.1
  have hdL := hd.1
  obtain ⟨Qm, w, hG⟩ := group_identity (E := Wq →L[ℂ] Wp) Bs.z Bs.z' Bs.z'_mem Bs.T'_pos (y : ℂ)
  obtain ⟨Θ, hΘ, hap⟩ := GlobalTheory.T.quantumMinor_sum_polynomialOperator Wp Wq P.k P.r (P.r + P.k) (P.r + 1 + (P.r + P.k)) _
    (fun i : (Fin (P.r + P.k) → Fin (P.r + 1 + (P.r + P.k))) × (Fin (P.r + P.k) → Fin (P.r + 1 + (P.r + P.k))) =>
      pos P.k P.r ∘ i.1) (fun i => pos P.k P.r ∘ i.2) w (fun i g => -coef Bs.z Qm i g)
    (fun i => by
      have := PartialDerivativeAlgebra.pd_mul (PartialDerivativeAlgebra.pd_const (-1) 0) (coef_poly Bs.z Qm i)
      simpa using this)
  refine ⟨Θ, fun T hT => ?_, fun F hF Φ hΦ x hx => ?_⟩
  · obtain ⟨hl, φ, hφ, hc⟩ := hΘ T hT
    exact ⟨by omega, φ, PartialDerivativeAlgebra.pd_mono (by nlinarith) hφ, hc⟩
  have hT : L.Tvprod y = d.L.Tvprod y := by
    unfold LevelData.Tvprod
    congr 3
    funext l
    unfold LevelData.Tvl
    rw [hL.2.1 l, hdL.2.1 l, hL.2.2.2.2.1 l, hdL.2.2.2.2.1 l, hL.2.2.2.2.2.1 l, hdL.2.2.2.2.2.1 l]
  set s : ℂ := M.sgn P l0 with hs
  have hss : s * s = 1 := by rw [hs, M.sgn, ← mul_pow]; simp
  set W : RA P Bs := d.QQ y 0 1 * d.L.Avr y + d.QQ y 1 1 * d.L.Bvr y with hW
  have hbM : TL.bM L st y = L.ζi * (s • W) := by
    unfold TL.bM
    rw [hD.2.2.2.1, hd.2.2.2, hW]
    simp only [Matrix.smul_apply, smul_add, smul_mul_assoc, LevelData.Avr, LevelData.Bvr, hT]
    rfl
  set h := Q.wCell P.k P.r (Fin.last P.r) x.1 * x.2 with hh
  have hdom : h ∈ C6.domL Bs ∅ := PBN.cell_dom Bs hx
  have hD0 := dZ_ne hdom
  have hcell := (big_cell_values P.k P.r Wp Wq Bs x hx).2.2.1
  rw [← dZ_eq] at hcell
  have hζ : Q.zetaL P.k P.r Bs.z Bs.z' (Fin.last P.r) x.2 ≠ 0 := fun h0 => hD0 (by rw [hh, hcell, h0, mul_zero])
  have hφ : ∀ t : ℕ, ContDiff ℝ ∞ fun g => dZ Bs.z Bs.z' g ^ t := fun t =>
    (contDiff_of_poly (dZ_poly Bs.z Bs.z')).pow t
  have e1 : ((rhv d y).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 =
      (s * dZ Bs.z Bs.z' h) • ((TL.bM L st y).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 := by
    have a1 := (act_fns hdL hx).1 (W.1 Φ)
    have a2 := (act_fns hL hx).2.1 ((s • W).1 Φ)
    have a3 : ((s • W).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 = s • (W.1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 :=
      rfl
    rw [hbM]
    refine a1.trans (Eq.symm ((congrArg _ a2).trans ?_))
    rw [a3, smul_smul, smul_smul, hh, hcell]
    congr 1
    calc _ = s * s * (∏ a, x.1 a) * (Q.zetaL P.k P.r Bs.z Bs.z' (Fin.last P.r) x.2 *
        (Q.zetaL P.k P.r Bs.z Bs.z' (Fin.last P.r) x.2)⁻¹) := by ring
      _ = _ := by rw [hss, mul_inv_cancel₀ hζ, one_mul, mul_one]
  have e2 : ∀ t : ℕ, ((L.Di ^ t * TL.cst L st y * L.D ^ t).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 =
      (dZ Bs.z Bs.z' h)⁻¹ ^ t • s •
        Q.resG P.k P.r (Fin.last P.r) (B.JF Bs (Q.CV P.k P.r y fun g => dZ Bs.z Bs.z' g ^ t • F g)) x.1 x.2 := by
    intro t
    have r1 : Top.IsRadOf P Bs ((L.D ^ t).1 Φ) (fun g => dZ Bs.z Bs.z' g ^ t • F g) := by
      intro x' hx'
      rw [mulAt_pow (act_fns hL hx').2.2.1 t Φ, hΦ x' hx']
      simp only [Q.resG]
      rw [jf_mul_det, smul_comm]
    have r2 := rad_cap hD y (cpt_mul hF (hφ t)) r1 x hx
    rw [hC y hy] at r2
    refine (mulAt_pow (act_fns hL hx).2.2.2 t ((TL.cst L st y).1 ((L.D ^ t).1 Φ))).trans ?_
    rw [r2]
    simp only [Q.resG]
    rw [JCx2.bc_JF_smul, smul_comm s]
  have e3 : ((TL.bM L st y).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 =
      -∑ t : Fin (P.r + 2), ((F7.lagCo (fun j : Fin (P.r + 2) => ((j : ℕ) : ℝ)) t : ℝ) : ℂ) •
        ((L.Di ^ (t : ℕ) * TL.cst L st y * L.D ^ (t : ℕ)).1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2 := by
    let ev : RA P Bs →ₗ[ℂ] (Wq →L[ℂ] Wp) :=
      { toFun := fun a => (a.1 Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have := congrArg ev hB
    rw [map_neg, map_sum] at this
    simp only [map_smul] at this
    exact this
  have e4 : dZ Bs.z Bs.z' h ^ P.r • B.JF Bs (B.opApply Θ F) h =
      -∑ t : Fin (P.r + 2), ((F7.lagCo (fun j : Fin (P.r + 2) => ((j : ℕ) : ℝ)) t : ℝ) : ℂ) •
        (dZ Bs.z Bs.z' h ^ (P.r + 1 - (t : ℕ)) •
          B.JF Bs (Q.CV P.k P.r y fun g => dZ Bs.z Bs.z' g ^ (t : ℕ) • F g) h) := by
    have hj := (jf_sum Bs Finset.univ (fun (t : Fin (P.r + 2)) g =>
      ((F7.lagCo (fun j : Fin (P.r + 2) => ((j : ℕ) : ℝ)) t : ℝ) : ℂ) • (dZ Bs.z Bs.z' g ^ (P.r + 1 - (t : ℕ)) •
        Q.CV P.k P.r y (fun g => dZ Bs.z Bs.z' g ^ (t : ℕ) • F g) g))
      (fun t => PBN.cpt_smul Bs _ (cpt_mul (cpt_cap (cpt_mul hF (hφ t)) y) (hφ _))) (TLB.wCell_om Bs hx)).2
    simp only [JCx2.bc_JF_smul, jf_mul_det] at hj
    rw [← hj, ← jf_mul_det, ← neg_one_smul ℂ, ← JCx2.bc_JF_smul]
    refine PBN.jf_congr_pos Bs (fun g hg => ?_) hdom
    rw [hG F hF.1 g hg.1 (dZ_ne hg), hap F g hg.1 Set.univ isOpen_univ trivial (by rw [Set.inter_univ]; exact hF.1)]
    simp only [neg_smul, Finset.sum_neg_distrib, smul_neg, one_smul]
  rw [e1, e3]
  simp only [e2, Q.resG]
  rw [← hh, ← inv_smul_smul₀ (pow_ne_zero P.r hD0) (B.JF Bs (B.opApply Θ F) h), e4]
  simp only [smul_neg, Finset.smul_sum, smul_smul, neg_inj]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  have ht : (t : ℕ) ≤ P.r + 1 := Nat.lt_succ_iff.1 t.isLt
  rw [pow_sub₀ _ hD0 ht, inv_pow, pow_succ]
  field_simp
  rw [pow_two, hss, one_mul]
end radial
end
end GlobalTheory.HatNF.MirrorLift
end
section
namespace GlobalTheory.HatNF.MirrorLift
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open scoped ContDiff
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem polyLift_rhv : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ y : ℝ, PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (rhv d y) := by
  intro Wp Wq _ _ _ _ _ _ P Bs X μ L st l0 d hD hd y
  let K : Submodule ℂ (RA P Bs) :=
    { carrier := {a | PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) a}
      zero_mem' := ⟨[], fun T hT => by simp at hT, TLB.radIs_zero P Bs⟩
      add_mem' := by
        rintro a b ⟨Θ₁, h₁, r₁⟩ ⟨Θ₂, h₂, r₂⟩
        refine ⟨Θ₁ ++ Θ₂, fun T hT => ?_, TLB.radIs_add P Bs ((polyOp_ok _ _ _ _ _ _ _ h₁).1 _)
          ((polyOp_ok _ _ _ _ _ _ _ h₂).1 _) r₁ r₂⟩
        rcases List.mem_append.1 hT with h | h
        · exact h₁ T h
        · exact h₂ T h
      smul_mem' := by
        rintro c a ⟨Θ, h, r⟩
        refine ⟨Θ.map (TLB.smulT c), fun T hT => ?_, TLB.radIs_smul P Bs c r⟩
        obtain ⟨T₀, h₀, rfl⟩ := List.mem_map.1 hT
        obtain ⟨hl, φ, hφ, hc, hc'⟩ := h T₀ h₀
        refine ⟨hl, fun g => c * φ g, by simpa using PartialDerivativeAlgebra.pd_mul (PartialDerivativeAlgebra.pd_const c 0) hφ, fun g => ?_, fun g => ?_⟩
        · show c • T₀.coef g = _
          rw [hc, smul_smul]
        · show (starRingEnd ℂ) c • T₀.coefAdj g = _
          rw [hc', smul_smul, star_mul']
          rfl }
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ (ρ : M.Ty P) (i : Finset.Icc 1 (P.k - 1)), -(M.rho P ρ i : ℝ) ≤ b := by
    obtain ⟨b, hb⟩ := (Set.finite_range fun x : M.Ty P × Finset.Icc 1 (P.k - 1) => -(M.rho P x.1 x.2 : ℝ)).bddAbove
    exact ⟨b, fun ρ i => hb ⟨(ρ, i), rfl⟩⟩
  have hinv : ∀ t : ℝ, b < t → (t : ℂ) ∈ st.inv := by
    intro t ht
    rw [hD.2.2.2.2.2.1]
    intro ρ
    unfold M.xC
    refine Finset.prod_ne_zero_iff.2 fun i hi h0 => ?_
    have h1 := hb ρ ⟨i, hi⟩
    have h2 : t + M.rho P ρ i = 0 := by exact_mod_cast h0
    simp only at h1
    linarith
  refine GlobalTheory.T.rightOperatorDual_mem_of_infinite P _ d K ((fun t : ℝ => (t : ℂ)) '' Set.Ioi (b + 1))
    ((Set.Ioi_infinite _).image Complex.ofReal_injective.injOn) ?_ y
  rintro _ ⟨t, ht, rfl⟩
  have ht' : b + 1 < t := ht
  refine lift_regular hD hd t (hinv t (by linarith)) ?_
  have := hinv (t - 1) (by linarith)
  rwa [Complex.ofReal_sub, Complex.ofReal_one] at this
end
end GlobalTheory.HatNF.MirrorLift
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000
theorem solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ y : ℝ, PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (rhv d y) := by
  first | exact @GlobalTheory.HatNF.MirrorLift.polyLift_rhv | exact GlobalTheory.HatNF.MirrorLift.polyLift_rhv | (intros; apply GlobalTheory.HatNF.MirrorLift.polyLift_rhv <;> assumption)
