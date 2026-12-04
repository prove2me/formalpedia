-- Prove2me | Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:27:37.44616+00:00
-- url     : https://prove2.me/theorems/edc46fb2-9e68-5940-a510-b91dc1741320
-- title:
--   Square Integrable Gamma Zetabar Inv
-- statement:
--   Definitions and structural lemmas for Square Integrable Gamma Zetabar Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SquareIntegrableGammaZetabarInv.lean

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vz
import Theorems.hex_01.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx1_An_coordE_vzb
import Theorems.hex_86.hex_33.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_of_mem
import Theorems.hex_5b.hex_39.Thm_Formalism_FourierDecayAlt_P_MAx1_An_gg_apply
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a7.hex_e7.Thm_Formalism_FourierDecayAlt_P_MAx1_eci
import Theorems.hex_b1.hex_e4.Thm_Formalism_FourierDecayAlt_P_MAx1_ev_one
import Theorems.hex_71.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_vz_ne
import Theorems.hex_35.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx1_vz_ne
import Theorems.hex_58.hex_80.Thm_Formalism_FourierDecayAlt_P_Mx2_eci
import Theorems.hex_de.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx2_vz_ne
import Theorems.hex_f7.hex_b3.Thm_Formalism_FourierDecayAlt_P_Mx4_eci
import Theorems.hex_ca.hex_e7.Thm_Formalism_FourierDecayAlt_P_Mx4_vz_ne
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_49.hex_fa.Thm_Formalism_FourierDecayAlt_P_analytic_coordinates
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws
import Theorems.hex_5a.hex_7a.Thm_Formalism_FourierDecayAlt_P_analytic_leibniz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
abbrev S (τ : ℝ) := SmQ 0 τ
def z : S τ := coordQ M.vz
def zb : S τ := coordQ M.vzb
def zi : S τ := Ring.inverse z
def zbi : S τ := Ring.inverse zb
def gg : S τ := (anQ 0 τ).gg τ
def ggi : S τ := Ring.inverse gg
def th : Module.End ℂ (S τ) := eulerQ M.vz
def thb : Module.End ℂ (S τ) := eulerQ M.vzb
def ev (f : S τ) (q : Qp 0 τ) : ℂ := f.1 q
@[simp] theorem ev_mul (f g : S τ) (q) : ev (f * g) q = ev f q * ev g q := rfl
@[simp] theorem ev_add (f g : S τ) (q) : ev (f + g) q = ev f q + ev g q := rfl
@[simp] theorem ev_sub (f g : S τ) (q) : ev (f - g) q = ev f q - ev g q := rfl
@[simp] theorem ev_neg (f : S τ) (q) : ev (-f) q = -ev f q := rfl
@[simp] theorem ev_smul (c : ℂ) (f : S τ) (q) : ev (c • f) q = c * ev f q := rfl
@[simp] theorem ev_one (q) : ev (1 : S τ) q = 1 := rfl
@[simp] theorem ev_zero (q) : ev (0 : S τ) q = 0 := rfl
theorem S_ext {f g : S τ} (h : ∀ q, ev f q = ev g q) : f = g := Subtype.ext (funext h)
theorem eval_zeta (q) : ev (z : S τ) q = q.1.2 := coordE_vz q.1
theorem ev_zb (q) : ev (zb : S τ) q = conj q.1.2 := coordE_vzb q.1
theorem ev_gg (q) : ev (gg : S τ) q = q.1.2 * conj q.1.2 - τ := by
  have := gg_apply (r := 0) (TT := τ) q
  rw [coordE_vz, coordE_vzb] at this
  exact this
theorem laws (hτ : 1 ≤ τ) : (anQ 0 τ).Laws τ := Formalism.FourierDecayAlt.P.analytic_laws 0 τ (by linarith)
theorem one_le (hτ : 1 ≤ τ) (q : Qp 0 τ) : 1 ≤ ‖q.1.2‖ := by
  have h : τ < Complex.normSq q.1.2 := q.2.2
  rw [Complex.normSq_eq_norm_sq] at h
  by_contra h1
  push Not at h1
  nlinarith [norm_nonneg q.1.2]
theorem th_mul (f g : S τ) : th (f * g) = th f * g + f * th g := Formalism.FourierDecayAlt.P.analytic_leibniz 0 τ _ f g
theorem thb_mul (f g : S τ) : thb (f * g) = thb f * g + f * thb g := Formalism.FourierDecayAlt.P.analytic_leibniz 0 τ _ f g
theorem theta_zeta : th (z : S τ) = z := by
  have := Formalism.FourierDecayAlt.P.analytic_coordinates 0 τ M.vz M.vz; rwa [if_pos rfl] at this
theorem th_zb : th (zb : S τ) = 0 := by
  have := Formalism.FourierDecayAlt.P.analytic_coordinates 0 τ M.vz M.vzb; rwa [if_neg Formalism.FourierDecayAlt.P.MAx1.vz_ne] at this
theorem theta_bar_zeta : thb (z : S τ) = 0 := by
  have := Formalism.FourierDecayAlt.P.analytic_coordinates 0 τ M.vzb M.vz; rwa [if_neg Formalism.FourierDecayAlt.P.MAx1.vz_ne.symm] at this
theorem thb_zb : thb (zb : S τ) = zb := by
  have := Formalism.FourierDecayAlt.P.analytic_coordinates 0 τ M.vzb M.vzb; rwa [if_pos rfl] at this
theorem th_zi (hτ : 1 ≤ τ) : th (zi : S τ) = -zi := by
  have := Formalism.FourierDecayAlt.P.MAx1.eci (laws hτ) M.vz M.vz; rwa [if_pos rfl] at this
theorem th_zbi (hτ : 1 ≤ τ) : th (zbi : S τ) = 0 := by
  have := Formalism.FourierDecayAlt.P.MAx1.eci (laws hτ) M.vz M.vzb; rwa [if_neg Formalism.FourierDecayAlt.P.MAx1.vz_ne] at this
theorem thb_zi (hτ : 1 ≤ τ) : thb (zi : S τ) = 0 := by
  have := Formalism.FourierDecayAlt.P.MAx1.eci (laws hτ) M.vzb M.vz; rwa [if_neg Formalism.FourierDecayAlt.P.MAx1.vz_ne.symm] at this
theorem thb_zbi (hτ : 1 ≤ τ) : thb (zbi : S τ) = -zbi := by
  have := Formalism.FourierDecayAlt.P.MAx1.eci (laws hτ) M.vzb M.vzb; rwa [if_pos rfl] at this
theorem th_one (hτ : 1 ≤ τ) : th (1 : S τ) = 0 := Formalism.FourierDecayAlt.P.MAx1.ev_one (laws hτ) M.vz
theorem thb_one (hτ : 1 ≤ τ) : thb (1 : S τ) = 0 := Formalism.FourierDecayAlt.P.MAx1.ev_one (laws hτ) M.vzb
theorem ext_conj (f : Qp 0 τ → ℂ) : ext (fun q => conj (f q)) = fun x => Complex.conjCLE (ext f x) := by
  funext x; by_cases hx : x ∈ Qset 0 τ <;> simp [ext, hx]
def cj (f : S τ) : S τ := ⟨fun q => conj (f.1 q), by
  show ContDiffOn ℝ sm (ext fun q => conj (f.1 q)) (Qset 0 τ)
  rw [ext_conj]
  exact Complex.conjCLE.contDiff.comp_contDiffOn f.2⟩
@[simp] theorem ev_cj (f : S τ) (q) : ev (cj f) q = conj (ev f q) := rfl
theorem direction_zeta : dirE (M.vz : M.Var 0) = (0, 1) := by simp [dirE, M.vz]
theorem dir_zb : dirE (M.vzb : M.Var 0) = (0, 1) := by simp [dirE, M.vzb]
theorem wirt_alt (F : E 0 → ℂ) (x) : wirt M.vz F x =
    (1 / 2 : ℂ) * (fderiv ℝ F x (0, 1) - Complex.I * fderiv ℝ F x (Complex.I • ((0, 1) : E 0))) := by
  rw [wirt, direction_zeta, if_pos (by simp [M.vz])]; ring
theorem wirt_zb (F : E 0 → ℂ) (x) : wirt M.vzb F x =
    (1 / 2 : ℂ) * (fderiv ℝ F x (0, 1) + Complex.I * fderiv ℝ F x (Complex.I • ((0, 1) : E 0))) := by
  rw [wirt, dir_zb, if_neg (by simp [M.vzb])]
theorem ev_th (f : S τ) (q) : ev (th f) q = q.1.2 * wirt M.vz (ext f.1) q.1 := by
  rw [← coordE_vz]; rfl
theorem ev_thb (f : S τ) (q) : ev (thb f) q = conj q.1.2 * wirt M.vzb (ext f.1) q.1 := by
  rw [← coordE_vzb]; rfl
theorem fd_conj (f : S τ) (q : Qp 0 τ) (e : E 0) :
    fderiv ℝ (ext (cj f).1) q.1 e = conj (fderiv ℝ (ext f.1) q.1 e) := by
  have : ext (cj f).1 = Complex.conjCLE ∘ ext f.1 := ext_conj f.1
  rw [this, ContinuousLinearEquiv.comp_fderiv]
  simp
theorem th_cj (f : S τ) : th (cj f) = cj (thb f) := S_ext fun q => by
  rw [ev_cj, ev_th, ev_thb, wirt_alt, wirt_zb, fd_conj, fd_conj]
  simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring
theorem thb_cj (f : S τ) : thb (cj f) = cj (th f) := S_ext fun q => by
  rw [ev_cj, ev_th, ev_thb, wirt_alt, wirt_zb, fd_conj, fd_conj]
  simp only [map_mul, map_sub, Complex.conj_conj, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring
def Bd (K : ℤ) (f : S τ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖ev f q‖ ≤ C * ‖q.1.2‖ ^ K
theorem Bd.add {K} {f g : S τ} (hf : Bd K f) (hg : Bd K g) : Bd K (f + g) := by
  obtain ⟨C, hC, h⟩ := hf; obtain ⟨C', hC', h'⟩ := hg
  exact ⟨C + C', by positivity, fun q => by
    rw [ev_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h q) (h' q))⟩
theorem Bd.smul {K} {f : S τ} (c : ℂ) (hf : Bd K f) : Bd K (c • f) := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨‖c‖ * C, by positivity, fun q => by
    rw [ev_smul, norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h q) (norm_nonneg _)⟩
theorem Bd.neg {K} {f : S τ} (hf : Bd K f) : Bd K (-f) := by
  have := hf.smul (-1); rwa [neg_one_smul] at this
theorem Bd.sub {K} {f g : S τ} (hf : Bd K f) (hg : Bd K g) : Bd K (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg
theorem Bd.mul (hτ : 1 ≤ τ) {K K'} {f g : S τ} (hf : Bd K f) (hg : Bd K' g) : Bd (K + K') (f * g) := by
  obtain ⟨C, hC, h⟩ := hf; obtain ⟨C', hC', h'⟩ := hg
  refine ⟨C * C', by positivity, fun q => ?_⟩
  have h0 : ‖q.1.2‖ ≠ 0 := by have := one_le hτ q; positivity
  rw [ev_mul, norm_mul, zpow_add₀ h0]
  calc _ ≤ (C * ‖q.1.2‖ ^ K) * (C' * ‖q.1.2‖ ^ K') := mul_le_mul (h q) (h' q) (norm_nonneg _) (by positivity)
    _ = _ := by ring
theorem Bd.cj {K} {f : S τ} (hf : Bd K f) : Bd K (cj f) := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨C, hC, fun q => by rw [ev_cj, Complex.norm_conj]; exact h q⟩
instance haarE : (volume : Measure (E 0)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin 0 → ℂ)) (volume : Measure ℂ)
end
end Formalism.FourierDecayAlt.P.MAx2.R2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
inductive Cl : ℤ → S τ → Prop
  | one : Cl 0 1
  | zero (K) : Cl K 0
  | mz {K f} : Cl K f → Cl (K + 1) (z * f)
  | mzb {K f} : Cl K f → Cl (K + 1) (zb * f)
  | mzi {K f} : Cl K f → Cl (K - 1) (zi * f)
  | mzbi {K f} : Cl K f → Cl (K - 1) (zbi * f)
  | up {K f} : Cl K f → Cl (K + 1) f
  | add {K f g} : Cl K f → Cl K g → Cl K (f + g)
  | smul {K f} (c : ℂ) : Cl K f → Cl K (c • f)
theorem Cl.cast {K K' : ℤ} {f : S τ} (h : Cl K f) (e : K = K') : Cl K' f := e ▸ h
theorem Cl.neg {K} {f : S τ} (h : Cl K f) : Cl K (-f) := by
  have := h.smul (-1); rwa [neg_one_smul] at this
theorem Cl.sub {K} {f g : S τ} (h : Cl K f) (h' : Cl K g) : Cl K (f - g) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem gg_eq : (gg : S τ) = z * zb - (τ : ℂ) • 1 := S_ext fun q => by
  rw [ev_sub, ev_mul, ev_smul, ev_one, ev_gg, eval_zeta, ev_zb, mul_one]
theorem Cl.mgg {K} {f : S τ} (h : Cl K f) : Cl (K + 2) (gg * f) := by
  rw [gg_eq, sub_mul, mul_assoc, smul_mul_assoc, one_mul]
  exact (h.mzb.mz.cast (by ring)).sub ((h.up.up.cast (by ring)).smul _)
theorem Cl.th (hτ : 1 ≤ τ) {K} {f : S τ} (h : Cl K f) : Cl K (th f) := by
  induction h with
  | one => rw [th_one hτ]; exact Cl.zero _
  | zero K => rw [map_zero]; exact Cl.zero _
  | mz h ih => rw [th_mul, theta_zeta]; exact h.mz.add ih.mz
  | mzb h ih => rw [th_mul, th_zb, zero_mul, zero_add]; exact ih.mzb
  | mzi h ih => rw [th_mul, th_zi hτ, neg_mul]; exact h.mzi.neg.add ih.mzi
  | mzbi h ih => rw [th_mul, th_zbi hτ, zero_mul, zero_add]; exact ih.mzbi
  | up _ ih => exact ih.up
  | add _ _ ih ih' => rw [map_add]; exact ih.add ih'
  | smul c _ ih => rw [map_smul]; exact ih.smul c
theorem Cl.thb (hτ : 1 ≤ τ) {K} {f : S τ} (h : Cl K f) : Cl K (thb f) := by
  induction h with
  | one => rw [thb_one hτ]; exact Cl.zero _
  | zero K => rw [map_zero]; exact Cl.zero _
  | mz h ih => rw [thb_mul, theta_bar_zeta, zero_mul, zero_add]; exact ih.mz
  | mzb h ih => rw [thb_mul, thb_zb]; exact h.mzb.add ih.mzb
  | mzi h ih => rw [thb_mul, thb_zi hτ, zero_mul, zero_add]; exact ih.mzi
  | mzbi h ih => rw [thb_mul, thb_zbi hτ, neg_mul]; exact h.mzbi.neg.add ih.mzbi
  | up _ ih => exact ih.up
  | add _ _ ih ih' => rw [map_add]; exact ih.add ih'
  | smul c _ ih => rw [map_smul]; exact ih.smul c
def T1 (K : ℤ) (f : S τ) : Prop := Bd K f ∧ Bd K (th f) ∧ Bd K (thb f)
theorem T1.mul (hτ : 1 ≤ τ) {K K'} {f g : S τ} (h : T1 K f) (h' : T1 K' g) : T1 (K + K') (f * g) :=
  ⟨h.1.mul hτ h'.1, by rw [th_mul]; exact (h.2.1.mul hτ h'.1).add (h.1.mul hτ h'.2.1),
    by rw [thb_mul]; exact (h.2.2.mul hτ h'.1).add (h.1.mul hτ h'.2.2)⟩
theorem T1.cj {K} {f : S τ} (h : T1 K f) : T1 K (cj f) :=
  ⟨h.1.cj, by rw [th_cj]; exact h.2.2.cj, by rw [thb_cj]; exact h.2.1.cj⟩
def opR (c : ℂ) (f : S τ) : S τ := -(gg * (zi * th f)) - c • (zb * f)
def opRs (c : ℂ) (g : S τ) : S τ := zbi * thb (gg * g) - conj c • (z * g)
def opV (c : ℂ) (f : S τ) : S τ := gg * (zbi * thb f) - c • (z * f)
def opVs (c : ℂ) (g : S τ) : S τ := -(zi * th (gg * g)) - conj c • (zb * g)
theorem Cl.opR (hτ : 1 ≤ τ) {K} {f : S τ} (h : Cl K f) (c) : Cl (K + 1) (opR c f) :=
  (((h.th hτ).mzi.mgg.cast (by ring)).neg).sub (h.mzb.smul c)
theorem Cl.opV (hτ : 1 ≤ τ) {K} {f : S τ} (h : Cl K f) (c) : Cl (K + 1) (opV c f) :=
  (((h.thb hτ).mzbi.mgg.cast (by ring))).sub (h.mz.smul c)
theorem Cl.opRs (hτ : 1 ≤ τ) {K} {f : S τ} (h : Cl K f) (c) : Cl (K + 1) (opRs c f) :=
  (((h.mgg.thb hτ).mzbi.cast (by ring))).sub (h.mz.smul _)
theorem Cl.opVs (hτ : 1 ≤ τ) {K} {f : S τ} (h : Cl K f) (c) : Cl (K + 1) (opVs c f) :=
  (((h.mgg.th hτ).mzi.cast (by ring)).neg).sub (h.mzb.smul _)
def Gf (τ : ℝ) (x : E 0) : ℝ := Complex.normSq x.2 - τ
theorem Gf_smooth : ContDiff ℝ sm (Gf τ) := by
  have : Gf τ = fun x : E 0 => x.2.re * x.2.re + x.2.im * x.2.im - τ := by
    funext x; simp [Gf, Complex.normSq_apply]
  rw [this]
  have h1 : ContDiff ℝ sm fun x : E 0 => x.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ sm fun x : E 0 => x.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact ((h1.mul h1).add (h2.mul h2)).sub contDiff_const
theorem Gf_pos (q : Qp 0 τ) : 0 < Gf τ q.1 := sub_pos.2 q.2.2
theorem phi_smooth {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ) :
    (fun q : Qp 0 τ => ((φ (Gf τ q.1) : ℝ) : ℂ)) ∈ smSub 0 τ := by
  have h1 : ContDiffOn ℝ sm (fun x => Real.log (Gf τ x)) (Qset 0 τ) :=
    Gf_smooth.contDiffOn.log fun x hx => (Gf_pos ⟨x, hx⟩).ne'
  have h2 : ContDiffOn ℝ sm (fun x => ((φ (Real.exp (Real.log (Gf τ x))) : ℝ) : ℂ)) (Qset 0 τ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiff.comp_contDiffOn (g := fun u => φ (Real.exp u)) hφ h1)
  exact h2.congr fun x hx => by rw [ext_of_mem _ hx, Real.exp_log (Gf_pos ⟨x, hx⟩)]
def phiS {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ) : S τ := ⟨_, phi_smooth hφ⟩
end
end Formalism.FourierDecayAlt.P.MAx2.R2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
section Act
variable (P : M.Par)
def Phi : (DQ P).Pr →+* Module.End ℂ (SmQ P.r P.TT) :=
  RingHom.fst (Module.End ℂ (SmQ P.r P.TT)) (Module.End ℂ (SmQ P.r P.TT))ᵐᵒᵖ
end Act
section R0
variable {B : Type} [Ring B] [Algebra ℂ B] (L : LevelData B 0)
end R0
abbrev Pb (b : ℕ) : M.Par := ⟨1, 0, 1, 1, fun _ => 0, fun _ => 2 * b⟩
variable (b : ℕ)
variable {b}
variable {L : LevelData (A (Pb b) (DQ (Pb b))) 0} (hL : IsModelLevel (Pb b) (DQ (Pb b)) L)
include hL
end
end Formalism.FourierDecayAlt.P.MAx2.R2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
def jf (b n : ℕ) : S τ := gg ^ b * zi ^ n
def lamb (b d : ℕ) : Fin ((Pb b).k + 2 * (Pb b).r + 1) → ℝ := fun i => if (i : ℕ) = 0 then -1 / 2 else -1 / 2 - d
end
end Formalism.FourierDecayAlt.P.MAx2.R2
namespace Formalism.FourierDecayAlt.P.MAx2.R2
open Formalism.FourierDecayAlt.MA
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Matrix
section G
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
noncomputable def low : (ℂ → M2 A) → List (Site A) → ℂ → M2 A
  | QQ, [] => QQ
  | QQ, σ :: s => low (fun Y => (Ts σ (star Y))ᴴ * QQ Y * Ts σ Y) s
end G
end Formalism.FourierDecayAlt.P.MAx2.R2
namespace Formalism.FourierDecayAlt.P.MAx2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA
end Formalism.FourierDecayAlt.P.MAx2
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA
end Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P.MAx2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Wd
end Formalism.FourierDecayAlt.P.MAx2
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.Jet
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
def Gr (x : E P.r) : ℝ := (∏ l, Complex.normSq (x.1 l)) * (Complex.normSq x.2 - P.TT)
theorem normSq_smooth {f : E P.r → ℂ} (hf : ContDiff ℝ sm f) : ContDiff ℝ sm (fun x => Complex.normSq (f x)) := by
  have : (fun x => Complex.normSq (f x)) = fun x => (f x).re * (f x).re + (f x).im * (f x).im := by
    funext x; simp [Complex.normSq_apply]
  rw [this]
  have h1 : ContDiff ℝ sm fun x => (f x).re := Complex.reCLM.contDiff.comp hf
  have h2 : ContDiff ℝ sm fun x => (f x).im := Complex.imCLM.contDiff.comp hf
  exact (h1.mul h1).add (h2.mul h2)
theorem Gr_smooth : ContDiff ℝ sm (Gr P) := by
  unfold Gr
  refine ContDiff.mul ?_ ((normSq_smooth P contDiff_snd).sub contDiff_const)
  exact contDiff_prod fun l _ => normSq_smooth P ((contDiff_apply ℝ ℂ l).comp contDiff_fst)
def Phi (φ : ℝ → ℝ) (n : ℕ) : SmQ P.r P.TT := toSm P (fun x => ((LE.ld n φ (Gq P x) : ℝ) : ℂ))
theorem G_mem : (fun x : Qp P.r P.TT => ((Gq P x : ℝ) : ℂ)) ∈ smSub P.r P.TT := by
  have h2 : ContDiffOn ℝ sm (fun x => ((Gr P x : ℝ) : ℂ)) (Qset P.r P.TT) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (Gr_smooth P).contDiffOn
  exact h2.congr fun x hx => by rw [ext_of_mem _ hx]; rfl
def GQ : SmQ P.r P.TT := ⟨_, G_mem P⟩
def kapG (v : M.Var P.r) : SmQ P.r P.TT := eulerQ v (GQ P) * Ring.inverse (GQ P)
def IsJ (F : (ℝ → ℝ) → SmQ P.r P.TT) : Prop :=
  ∃ (n : ℕ) (qs : Fin n → ℕ) (c : Fin n → SmQ P.r P.TT), ∀ φ, LE.SmoothLog φ → F φ = ∑ t, Phi P φ (qs t) * c t
theorem isJ_add {F G : (ℝ → ℝ) → SmQ P.r P.TT} (hF : IsJ P F) (hG : IsJ P G) : IsJ P (fun φ => F φ + G φ) := by
  obtain ⟨n, qs, c, h⟩ := hF
  obtain ⟨m, qs', c', h'⟩ := hG
  refine ⟨n + m, Fin.append qs qs', Fin.append c c', fun φ hφ => ?_⟩
  beta_reduce
  rw [h φ hφ, h' φ hφ, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]
theorem isJ_smul (z : ℂ) {F : (ℝ → ℝ) → SmQ P.r P.TT} (hF : IsJ P F) : IsJ P (fun φ => z • F φ) := by
  obtain ⟨n, qs, c, h⟩ := hF
  refine ⟨n, qs, fun t => z • c t, fun φ hφ => ?_⟩
  beta_reduce
  rw [h φ hφ, Finset.smul_sum]
  simp [mul_smul_comm]
def okSub : Subalgebra ℂ (Module.End ℂ (SmQ P.r P.TT)) where
  carrier := {T | ∀ F, IsJ P F → IsJ P (fun φ => T (F φ))}
  mul_mem' {a b} ha hb F hF := ha _ (hb F hF)
  add_mem' {a b} ha hb F hF := isJ_add P (ha F hF) (hb F hF)
  algebraMap_mem' z F hF := by
    show IsJ P (fun φ => (algebraMap ℂ (Module.End ℂ (SmQ P.r P.TT)) z) (F φ))
    simp only [Module.algebraMap_end_apply]
    exact isJ_smul P z hF
def prSub : Subalgebra ℂ (DQ P).Pr where
  carrier := {a | a.1 ∈ okSub P}
  mul_mem' {a b} ha hb := by show a.1 * b.1 ∈ okSub P; exact mul_mem ha hb
  add_mem' {a b} ha hb := by show a.1 + b.1 ∈ okSub P; exact add_mem ha hb
  algebraMap_mem' z := Subalgebra.algebraMap_mem (okSub P) z
end
end Formalism.FourierDecayAlt.P.MAx2.Jet
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.Jet
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
def matSub {R : Type} [Ring R] [Algebra ℂ R] (S : Subalgebra ℂ R) (n : Type) [Fintype n] [DecidableEq n] :
    Subalgebra ℂ (Matrix n n R) where
  carrier := {M | ∀ i j, M i j ∈ S}
  mul_mem' {a b} ha hb i j := by
    rw [Matrix.mul_apply]; exact Subalgebra.sum_mem _ fun k _ => mul_mem (ha i k) (hb k j)
  add_mem' {a b} ha hb i j := add_mem (ha i j) (hb i j)
  algebraMap_mem' z i j := by
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs
    · exact S.algebraMap_mem z
    · exact S.zero_mem
section Gen
variable {R : Type} [Ring R] [Algebra ℂ R] (S : Subalgebra ℂ R) {n : Type} [Fintype n] [DecidableEq n]
end Gen
variable (P : M.Par)
abbrev TS : Subalgebra ℂ (A P (DQ P)) := matSub (prSub P) (M.Ty P)
section Lev
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hL
end Lev
section SlopeTestRemainingChoices
variable {S : Type} [Fintype S] [DecidableEq S]
abbrev US (S : Type) [Fintype S] [DecidableEq S] : Subalgebra ℂ (SlopeTestRemainingChoices S (A P (DQ P))) := matSub (TS P) (Ix S)
end SlopeTestRemainingChoices
end
end Formalism.FourierDecayAlt.P.MAx2.Jet
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.Jet
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable (P : M.Par)
def JF (N : ℕ) (X : (ℝ → ℝ) → Qp P.r P.TT → Iota P N → ℂ) : Prop :=
  ∀ i, ∃ F : (ℝ → ℝ) → SmQ P.r P.TT, IsJ P F ∧ ∀ φ, LE.SmoothLog φ → ∀ x, X φ x i = evQ P (F φ) x
end
end Formalism.FourierDecayAlt.P.MAx2.Jet
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
abbrev S (τ : ℝ) := SmQ 0 τ
def z : S τ := coordQ M.vz
def zb : S τ := coordQ M.vzb
def zi : S τ := Ring.inverse z
def zbi : S τ := Ring.inverse zb
def gg : S τ := (anQ 0 τ).gg τ
def ggi : S τ := Ring.inverse gg
def th : Module.End ℂ (S τ) := eulerQ M.vz
def thb : Module.End ℂ (S τ) := eulerQ M.vzb
def ev (f : S τ) (q : Qp 0 τ) : ℂ := f.1 q
@[simp] theorem ev_mul (f g : S τ) (q) : ev (f * g) q = ev f q * ev g q := rfl
@[simp] theorem ev_add (f g : S τ) (q) : ev (f + g) q = ev f q + ev g q := rfl
@[simp] theorem ev_sub (f g : S τ) (q) : ev (f - g) q = ev f q - ev g q := rfl
@[simp] theorem ev_neg (f : S τ) (q) : ev (-f) q = -ev f q := rfl
@[simp] theorem ev_smul (c : ℂ) (f : S τ) (q) : ev (c • f) q = c * ev f q := rfl
@[simp] theorem ev_one (q) : ev (1 : S τ) q = 1 := rfl
@[simp] theorem ev_zero (q) : ev (0 : S τ) q = 0 := rfl
@[simp] theorem ev_sum {ι : Type} (s : Finset ι) (f : ι → S τ) (q) : ev (∑ i ∈ s, f i) q = ∑ i ∈ s, ev (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, ev_add, ih, Finset.sum_insert ha]
def GR (q : Qp 0 τ) : ℝ := Complex.normSq q.1.2 - τ
theorem th_mul (f g : S τ) : th (f * g) = th f * g + f * th g := Formalism.FourierDecayAlt.P.analytic_leibniz 0 τ _ f g
theorem thb_mul (f g : S τ) : thb (f * g) = thb f * g + f * thb g := Formalism.FourierDecayAlt.P.analytic_leibniz 0 τ _ f g
theorem ext_conj (f : Qp 0 τ → ℂ) : ext (fun q => conj (f q)) = fun x => Complex.conjCLE (ext f x) := by
  funext x; by_cases hx : x ∈ Qset 0 τ <;> simp [ext, hx]
def cj (f : S τ) : S τ := ⟨fun q => conj (f.1 q), by
  show ContDiffOn ℝ sm (ext fun q => conj (f.1 q)) (Qset 0 τ)
  rw [ext_conj]
  exact Complex.conjCLE.contDiff.comp_contDiffOn f.2⟩
@[simp] theorem ev_cj (f : S τ) (q) : ev (cj f) q = conj (ev f q) := rfl
instance haarE : (volume : Measure (E 0)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin 0 → ℂ)) (volume : Measure ℂ)
def L2 (f : S τ) : Prop := MemLp (ev f) 2 (mu0 0 τ)
theorem L2.add {f g : S τ} (hf : L2 f) (hg : L2 g) : L2 (f + g) := MemLp.add hf hg
theorem L2.sub {f g : S τ} (hf : L2 f) (hg : L2 g) : L2 (f - g) := MemLp.sub hf hg
end
end Formalism.FourierDecayAlt.P.MAx2.J0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
section Act
variable (P : M.Par)
def Phi : (DQ P).Pr →+* Module.End ℂ (SmQ P.r P.TT) :=
  RingHom.fst (Module.End ℂ (SmQ P.r P.TT)) (Module.End ℂ (SmQ P.r P.TT))ᵐᵒᵖ
end Act
section R0
variable {B : Type} [Ring B] [Algebra ℂ B] (L : LevelData B 0)
end R0
variable {τ : ℝ}
def opR (c : ℂ) (f : S τ) : S τ := -(gg * (zi * th f)) - c • (zb * f)
def opRs (c : ℂ) (g : S τ) : S τ := zbi * thb (gg * g) - conj c • (z * g)
def opV (c : ℂ) (f : S τ) : S τ := gg * (zbi * thb f) - c • (z * f)
def opVs (c : ℂ) (g : S τ) : S τ := -(zi * th (gg * g)) - conj c • (zb * g)
abbrev Pz (k : ℕ) (T T' : ℝ) (uu uu' : ℕ → ℝ) : M.Par := ⟨k, 0, T, T', uu, uu'⟩
variable {k : ℕ} {T T' : ℝ} {uu uu' : ℕ → ℝ}
local notation "PP" => Pz k T T' uu uu'
end
end Formalism.FourierDecayAlt.P.MAx2.J0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
def Bdd (δ : ℝ) (β : S τ) : Prop := ∃ C, 0 ≤ C ∧ ∀ q, δ < GR q → ‖ev β q‖ ≤ C
def Good (δ : ℝ) (β : S τ) : Prop := Bdd δ β ∧ Bdd δ (th β) ∧ Bdd δ (thb β)
def Van (δ : ℝ) (ψ : S τ) : Prop := ∃ C, ∀ q, (GR q ≤ δ → ev ψ q = 0) ∧ ‖ev ψ q‖ ≤ C
theorem Bdd.add {δ} {a b : S τ} (ha : Bdd δ a) (hb : Bdd δ b) : Bdd δ (a + b) := by
  obtain ⟨C, hC, h⟩ := ha; obtain ⟨C', hC', h'⟩ := hb
  exact ⟨C + C', by positivity, fun q hq => by rw [ev_add]; exact (norm_add_le _ _).trans (add_le_add (h q hq) (h' q hq))⟩
theorem Bdd.mul {δ} {a b : S τ} (ha : Bdd δ a) (hb : Bdd δ b) : Bdd δ (a * b) := by
  obtain ⟨C, hC, h⟩ := ha; obtain ⟨C', hC', h'⟩ := hb
  exact ⟨C * C', by positivity, fun q hq => by
    rw [ev_mul, norm_mul]; exact mul_le_mul (h q hq) (h' q hq) (norm_nonneg _) hC⟩
theorem Good.add (hτ : 0 ≤ τ) {δ} {a b : S τ} (ha : Good δ a) (hb : Good δ b) : Good δ (a + b) :=
  ⟨ha.1.add hb.1, by rw [map_add]; exact ha.2.1.add hb.2.1, by rw [map_add]; exact ha.2.2.add hb.2.2⟩
theorem Good.mul (hτ : 0 ≤ τ) {δ} {a b : S τ} (ha : Good δ a) (hb : Good δ b) : Good δ (a * b) :=
  ⟨ha.1.mul hb.1, by rw [th_mul]; exact (ha.2.1.mul hb.1).add (ha.1.mul hb.2.1),
    by rw [thb_mul]; exact (ha.2.2.mul hb.1).add (ha.1.mul hb.2.2)⟩
def Gf (τ : ℝ) (x : E 0) : ℝ := Complex.normSq x.2 - τ
theorem Gf_smooth : ContDiff ℝ sm (Gf τ) := by
  have : Gf τ = fun x : E 0 => x.2.re * x.2.re + x.2.im * x.2.im - τ := by
    funext x; simp [Gf, Complex.normSq_apply]
  rw [this]
  have h1 : ContDiff ℝ sm fun x : E 0 => x.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ sm fun x : E 0 => x.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact ((h1.mul h1).add (h2.mul h2)).sub contDiff_const
theorem Gf_pos (q : Qp 0 τ) : 0 < Gf τ q.1 := sub_pos.2 q.2.2
theorem phi_smooth {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ) :
    (fun q : Qp 0 τ => ((φ (Gf τ q.1) : ℝ) : ℂ)) ∈ smSub 0 τ := by
  have h1 : ContDiffOn ℝ sm (fun x => Real.log (Gf τ x)) (Qset 0 τ) :=
    Gf_smooth.contDiffOn.log fun x hx => (Gf_pos ⟨x, hx⟩).ne'
  have h2 : ContDiffOn ℝ sm (fun x => ((φ (Real.exp (Real.log (Gf τ x))) : ℝ) : ℂ)) (Qset 0 τ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiff.comp_contDiffOn (g := fun u => φ (Real.exp u)) hφ h1)
  exact h2.congr fun x hx => by rw [ext_of_mem _ hx, Real.exp_log (Gf_pos ⟨x, hx⟩)]
def phiS {φ : ℝ → ℝ} (hφ : LE.SmoothLog φ) : S τ := ⟨_, phi_smooth hφ⟩
end
end Formalism.FourierDecayAlt.P.MAx2.J0
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.J0
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {τ : ℝ}
variable {k : ℕ} {T T' : ℝ} {uu uu' : ℕ → ℝ}
local notation "PP" => Pz k T T' uu uu'
def MulMat (δ : ℝ) (a : A PP (DQ PP)) : Prop :=
  ∀ π π', ∃ β : S (PP).TT, Good δ β ∧ ∀ g, Phi PP (a π π') g = β * g
end
end Formalism.FourierDecayAlt.P.MAx2.J0
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.J0
end Formalism.FourierDecayAlt.P
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Formalism.FourierDecayAlt.P.MAx2.Adj
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
theorem ext_conj (f : Qp r TT → ℂ) : ext (fun q => conj (f q)) = fun x => conj (ext f x) := by
  funext x; by_cases hx : x ∈ Qset r TT <;> simp [ext, hx]
def cj (f : SmQ r TT) : SmQ r TT :=
  ⟨fun q => conj ((f : Qp r TT → ℂ) q), by
    show ContDiffOn ℝ sm (ext fun q => conj ((f : Qp r TT → ℂ) q)) (Qset r TT)
    rw [ext_conj]
    exact (Complex.conjCLE.contDiff.comp_contDiffOn
      (f.2 : ContDiffOn ℝ sm (ext (f : Qp r TT → ℂ)) (Qset r TT))).congr fun x _ => by simp⟩
instance haarE : (volume : Measure (E r)).IsAddHaarMeasure := by
  have h1 : (volume : Measure ℂ).IsAddHaarMeasure := by infer_instance
  have h2 : (volume : Measure (Fin r → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin r → ℂ)) (volume : Measure ℂ)
def dR (x : E r) : ℝ := ∏ l, (Complex.normSq (x.1 l))⁻¹
def evq (q : Qp r TT) : SmQ r TT →+* ℂ :=
  (Pi.evalRingHom (fun _ : Qp r TT => ℂ) q).comp (smSub r TT).val.toRingHom
def d0Q : SmQ r TT := ∏ l, Ring.inverse (coordQ (M.vc l)) * Ring.inverse (coordQ (M.vcb l))
def IE (Ψ : SmQ r TT) : ℂ := ∫ x, ext (Ψ : Qp r TT → ℂ) x
def Bar (v w : M.Var r) : Prop :=
  dirE v = dirE w ∧ ((if (ofLex v).2 = 0 then -Complex.I else Complex.I) =
    conj (if (ofLex w).2 = 0 then -Complex.I else Complex.I)) ∧ ∀ x : E r, coordE v x = conj (coordE w x)
end
end Formalism.FourierDecayAlt.P.MAx2.Adj
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Adj MeasureTheory
open scoped ComplexConjugate
end Formalism.FourierDecayAlt.P


