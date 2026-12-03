-- Prove2me | Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
-- name    : Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T05:32:56.066247+00:00
-- url     : https://prove2.me/theorems/185f5308-b747-5f81-a287-6972f0991066
-- title:
--   Gv Pair Of Orbit Deriv Cont
-- statement:
--   Definitions and structural lemmas for Gv Pair Of Orbit Deriv Cont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/GvPairOfOrbitDerivCont.lean

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Theorems.hex_f4.hex_f2.Thm_CCRuleCW_exp_mem_UH
import Theorems.hex_73.hex_78.Thm_CCRuleCW_lie_smul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_78.hex_1e.Thm_Formalism_IndefR_SchurOrthogonalityAlt_conj_lie
import Theorems.hex_99.hex_7f.Thm_Formalism_IndefR_SchurOrthogonalityAlt_dKer_contDiff
import Theorems.hex_d4.hex_12.Thm_Formalism_IndefR_SchurOrthogonalityAlt_dKer_hasCompactSupport
import Theorems.hex_fe.hex_86.Thm_Formalism_IndefR_SchurOrthogonalityAlt_expS_mem
import Theorems.hex_04.hex_c6.Thm_Formalism_IndefR_SchurOrthogonalityAlt_hasDerivAt_tau_gv
import Theorems.hex_8e.hex_21.Thm_Formalism_IndefR_SchurOrthogonalityAlt_rep_exp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d1.hex_df.Thm_PI_KFinSmoothW_dense_weak_vectors
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
namespace Formalism.IndefR.SchurOrthogonalityAlt
section GenAdd
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
open scoped InnerProductSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
theorem gp_lie_neg {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ * Jm ε + Jm ε * Z = 0) :
    (-Z)ᴴ * Jm ε + Jm ε * (-Z) = 0 := by
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, hZ, neg_zero]
theorem gp_inner_inv {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hτ : IsURepOn (UJset ε) τ)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ * Jm ε + Jm ε * Z = 0) (t : ℝ) (u v : H) :
    ⟪u, τ (NormedSpace.exp (t • Z)) v⟫_ℂ = ⟪τ (NormedSpace.exp (t • -Z)) u, v⟫_ℂ := by
  have hm := expS_mem (-Z) (gp_lie_neg hZ) t
  have hp := expS_mem Z hZ t
  let Li : H →ₗᵢ[ℂ] H := { toLinearMap := (τ (NormedSpace.exp (t • -Z))).toLinearMap, norm_map' := hτ.2.1 _ hm }
  have h1 := Li.inner_map_map u (τ (NormedSpace.exp (t • Z)) v)
  have h2 : τ (NormedSpace.exp (t • -Z)) (τ (NormedSpace.exp (t • Z)) v) = v := by
    have h3 := hτ.1.2 _ hm _ hp
    rw [expS_neg_mul, hτ.1.1] at h3
    exact (congrArg (fun T : H →L[ℂ] H => T v) h3).symm
  rw [← h1]
  show ⟪τ (NormedSpace.exp (t • -Z)) u, τ (NormedSpace.exp (t • -Z)) (τ (NormedSpace.exp (t • Z)) v)⟫_ℂ = _
  rw [h2]
theorem gp_pair_deriv {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hτ : IsURepOn (UJset ε) τ)
    {Ψ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ * Jm ε + Jm ε * Z = 0) (x v d : H)
    (hd : HasDerivAt (fun t : ℝ => τ (NormedSpace.exp (t • Z)) v) d 0) :
    ⟪gv ε τ Ψ x, d⟫_ℂ = ⟪gv ε τ (dKer (-Z) Ψ) x, v⟫_ℂ := by
  have h1 : HasDerivAt (fun t : ℝ => ⟪gv ε τ Ψ x, τ (NormedSpace.exp (t • Z)) v⟫_ℂ) ⟪gv ε τ Ψ x, d⟫_ℂ 0 :=
    ((innerSL ℂ (gv ε τ Ψ x)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hf := hasDerivAt_tau_gv hτ hΨ hΨc (gp_lie_neg hZ) x
  have h2' := (((innerSL ℂ v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hf).star
  have e2 : ∀ a : H, star ⟪v, a⟫_ℂ = ⟪a, v⟫_ℂ := fun a => by rw [← starRingEnd_apply, inner_conj_symm]
  have h2 : HasDerivAt (fun t : ℝ => ⟪τ (NormedSpace.exp (t • -Z)) (gv ε τ Ψ x), v⟫_ℂ)
      ⟪gv ε τ (dKer (-Z) Ψ) x, v⟫_ℂ 0 := by
    have h3 : HasDerivAt (fun t : ℝ => star ⟪v, τ (NormedSpace.exp (t • -Z)) (gv ε τ Ψ x)⟫_ℂ)
        (star ⟪v, gv ε τ (dKer (-Z) Ψ) x⟫_ℂ) 0 := h2'
    simpa only [e2] using h3
  have e : (fun t : ℝ => ⟪gv ε τ Ψ x, τ (NormedSpace.exp (t • Z)) v⟫_ℂ) =
      fun t : ℝ => ⟪τ (NormedSpace.exp (t • -Z)) (gv ε τ Ψ x), v⟫_ℂ :=
    funext fun t => gp_inner_inv hτ hZ t _ _
  rw [e] at h1
  exact h1.unique h2
theorem gp_gv_add {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hτ : IsURepOn (UJset ε) τ)
    {A B : Matrix (Fin n) (Fin n) ℂ → ℂ} (hA : Continuous A) (hAc : HasCompactSupport A)
    (hB : Continuous B) (hBc : HasCompactSupport B) (x : H) :
    gv ε τ (fun m => A m + B m) x = gv ε τ A x + gv ε τ B x := by
  unfold gv
  rw [← integral_add (gvS_integrable hτ hA hAc x) (gvS_integrable hτ hB hBc x)]
  congr 1
  funext h
  rw [add_smul]
theorem gp_deriv_add {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hτ : IsURepOn (UJset ε) τ)
    {Z₁ Z₂ : Matrix (Fin n) (Fin n) ℂ} (h₁ : Z₁ᴴ * Jm ε + Jm ε * Z₁ = 0) (h₂ : Z₂ᴴ * Jm ε + Jm ε * Z₂ = 0)
    {v d₁ d₂ d : H} (hd₁ : HasDerivAt (fun t : ℝ => τ (NormedSpace.exp (t • Z₁)) v) d₁ 0)
    (hd₂ : HasDerivAt (fun t : ℝ => τ (NormedSpace.exp (t • Z₂)) v) d₂ 0)
    (hd : HasDerivAt (fun t : ℝ => τ (NormedSpace.exp (t • (Z₁ + Z₂))) v) d 0) : d = d₁ + d₂ := by
  have h12 : (Z₁ + Z₂)ᴴ * Jm ε + Jm ε * (Z₁ + Z₂) = 0 := by
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, h₁, h₂, add_zero]
  have hker : ∀ {Ψ : Matrix (Fin n) (Fin n) ℂ → ℂ}, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ → ∀ x : H,
      ⟪gv ε τ Ψ x, d - (d₁ + d₂)⟫_ℂ = 0 := by
    intro Ψ hΨ hΨc x
    have e : dKer (-(Z₁ + Z₂)) Ψ = fun m => dKer (-Z₁) Ψ m + dKer (-Z₂) Ψ m := by
      funext m
      simp only [dKer, neg_neg, Matrix.add_mul, map_add]
    have hc1 := dKer_contDiff (Z := -Z₁) hΨ
    have hc2 := dKer_contDiff (Z := -Z₂) hΨ
    rw [inner_sub_right, inner_add_right, gp_pair_deriv hτ hΨ hΨc h12 x v d hd,
      gp_pair_deriv hτ hΨ hΨc h₁ x v d₁ hd₁, gp_pair_deriv hτ hΨ hΨc h₂ x v d₂ hd₂, e,
      gp_gv_add hτ hc1.continuous (dKer_hasCompactSupport hΨc) hc2.continuous (dKer_hasCompactSupport hΨc),
      inner_add_left, sub_self]
  set a := d - (d₁ + d₂) with ha
  obtain ⟨Φ, hΦ, hΦc, -, hle⟩ := PI.KFinSmoothW.dense_weak_vectors n ε H τ hτ (ℂ ∙ a) inferInstance
  have h0 := hker hΦ hΦc a
  have h1 := hle a (Submodule.mem_span_singleton_self a)
  have h2 : ‖gv ε τ Φ a - a‖ ^ 2 = ‖gv ε τ Φ a‖ ^ 2 + ‖a‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, h0]; simp
  have h3 : ‖a‖ ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg (gv ε τ Φ a - a), norm_nonneg a, sq_nonneg ‖gv ε τ Φ a‖]
  have h4 : a = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _)))
  rw [ha] at h4
  exact (sub_eq_zero.1 h4)
end GenAdd
section GvPairSec
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
theorem gp_exp_mem (τ : D.what₂.Tau) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := by
  have hl : (t • X)ᴴ * gramAt D V τ + gramAt D V τ * (t • X) = 0 := by
    have h := CCRuleCW.lie_smul (gramAt D V τ) X hX t
    simpa only [Complex.coe_smul] using h
  exact CCRuleCW.exp_mem_UH (gramAt D V τ) (t • X) hl
theorem gp_sv_contDiff1 {M : DSModel V S} {τ : D.what₂.Tau} {v : M.H τ}
    (hv : SmoothVec (lieAt V τ) (M.rep τ) v) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) :
    ContDiff ℝ ∞ (fun s : ℝ => M.rep τ (NormedSpace.exp (s • X)) v) := by
  have h := (hv 1 ![X] (fun i => by rw [Fin.fin_one_eq_zero i]; simpa using hX)).comp
    (contDiff_pi.2 fun _ : Fin 1 => contDiff_id : ContDiff ℝ ∞ fun s : ℝ => fun _ : Fin 1 => s)
  convert h using 1
  funext s
  simp
theorem rep_mul_of_mem_UH (M : DSModel V S) (τ : D.what₂.Tau) {a b : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (ha : a ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) (hb : b ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) (x : M.H τ) :
    M.rep τ (a * b) x = M.rep τ a (M.rep τ b x) := by
  have h := (M.ds τ).2.2.1.1.2 _ (conj_mem M τ ha) _ (conj_mem M τ hb)
  have e : M.fr τ * (a * b) * (M.fr τ)⁻¹ = (M.fr τ * a * (M.fr τ)⁻¹) * (M.fr τ * b * (M.fr τ)⁻¹) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (M.fr τ)⁻¹ (M.fr τ), fr_inv_mul, Matrix.one_mul]
  show M.σ τ (M.fr τ * (a * b) * (M.fr τ)⁻¹) x =
    M.σ τ (M.fr τ * a * (M.fr τ)⁻¹) (M.σ τ (M.fr τ * b * (M.fr τ)⁻¹) x)
  rw [e, h, ContinuousLinearMap.comp_apply]
theorem gp_sv_diffAt {M : DSModel V S} {τ : D.what₂.Tau} {v : M.H τ}
    (hv : SmoothVec (lieAt V τ) (M.rep τ) v) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) :
    DifferentiableAt ℝ (fun s : ℝ => M.rep τ (NormedSpace.exp (s • X)) v) 0 := (gp_sv_contDiff1 hv hX).differentiable (by simp) 0
theorem gp_sv_add {M : DSModel V S} {τ : D.what₂.Tau} {v w : M.H τ}
    (hv : SmoothVec (lieAt V τ) (M.rep τ) v) (hw : SmoothVec (lieAt V τ) (M.rep τ) w) :
    SmoothVec (lieAt V τ) (M.rep τ) (v + w) := by
  intro k Xs hXs
  simpa only [map_add] using (hv k Xs hXs).add (hw k Xs hXs)
theorem gp_sv_smul {M : DSModel V S} {τ : D.what₂.Tau} (c : ℂ) {v : M.H τ}
    (hv : SmoothVec (lieAt V τ) (M.rep τ) v) : SmoothVec (lieAt V τ) (M.rep τ) (c • v) := by
  intro k Xs hXs
  simpa only [map_smul] using (hv k Xs hXs).const_smul c
theorem gp_sv_zero {M : DSModel V S} {τ : D.what₂.Tau} : SmoothVec (lieAt V τ) (M.rep τ) (0 : M.H τ) := by
  intro k Xs hXs
  simp only [map_zero]
  exact contDiff_const
theorem gp_prod_snoc {n k : ℕ} (Xs : Fin k → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
    (t : Fin k → ℝ) (s : ℝ) :
    (List.ofFn fun i : Fin (k + 1) => NormedSpace.exp ((Fin.snoc t s : Fin (k + 1) → ℝ) i •
        (Fin.snoc Xs X : Fin (k + 1) → Matrix (Fin n) (Fin n) ℂ) i)).prod =
      (List.ofFn fun i : Fin k => NormedSpace.exp (t i • Xs i)).prod * NormedSpace.exp (s • X) := by
  rw [List.ofFn_succ', List.prod_concat]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
theorem gp_snoc_hasDerivAt {k : ℕ} (t : Fin k → ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => (Fin.snoc t u : Fin (k + 1) → ℝ)) (Pi.single (Fin.last k) 1) s := by
  rw [hasDerivAt_pi]
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last, Pi.single_eq_same]
    exact hasDerivAt_id' s
  | cast j =>
    simp only [Fin.snoc_castSucc]
    rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne]
    exact hasDerivAt_const s (t j)
theorem gp_snoc_contDiff {k : ℕ} : ContDiff ℝ ∞ (fun t : Fin k → ℝ => (Fin.snoc t 0 : Fin (k + 1) → ℝ)) := by
  refine contDiff_pi.2 fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact contDiff_const
  | cast j =>
    simp only [Fin.snoc_castSucc]
    exact contDiff_pi.1 contDiff_id j
theorem mul_mem_UH_indefinite_real {τ : D.what₂.Tau} {a b : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (ha : a ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) (hb : b ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) :
    a * b ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := by
  have ha' : aᴴ * gramAt D V τ * a = gramAt D V τ := ha
  have hb' : bᴴ * gramAt D V τ * b = gramAt D V τ := hb
  show (a * b)ᴴ * gramAt D V τ * (a * b) = gramAt D V τ
  calc (a * b)ᴴ * gramAt D V τ * (a * b) = bᴴ * (aᴴ * gramAt D V τ * a) * b := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = gramAt D V τ := by rw [ha', hb']
theorem list_prod_mem_UH {τ : D.what₂.Tau} :
    ∀ l : List (Matrix (Fin V.rank) (Fin V.rank) ℂ), (∀ a ∈ l, a ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) →
      l.prod ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := by
  intro l
  induction l with
  | nil =>
    intro _
    show (1 : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * gramAt D V τ * 1 = gramAt D V τ
    simp
  | cons a l ih =>
    intro h
    rw [List.prod_cons]
    exact mul_mem_UH_indefinite_real (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
theorem gp_sv_dRep {M : DSModel V S} {τ : D.what₂.Tau} {v : M.H τ}
    (hv : SmoothVec (lieAt V τ) (M.rep τ) v) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) :
    SmoothVec (lieAt V τ) (M.rep τ) (dRep (M.rep τ) X v) := by
  intro k Xs hXs
  have hXs' : ∀ i, (Fin.snoc Xs X : Fin (k + 1) → Matrix (Fin V.rank) (Fin V.rank) ℂ) i ∈ lieAt V τ := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hX
    | cast j => simpa only [Fin.snoc_castSucc] using hXs j
  have hF := hv (k + 1) (Fin.snoc Xs X) hXs'
  have hdF := (contDiff_infty_iff_fderiv.1 hF).2
  have key : ∀ t : Fin k → ℝ,
      M.rep τ ((List.ofFn fun i : Fin k => NormedSpace.exp (t i • Xs i)).prod) (dRep (M.rep τ) X v) =
        fderiv ℝ (fun u : Fin (k + 1) → ℝ => M.rep τ ((List.ofFn fun i : Fin (k + 1) =>
          NormedSpace.exp (u i • (Fin.snoc Xs X : Fin (k + 1) → Matrix (Fin V.rank) (Fin V.rank) ℂ) i)).prod) v)
          (Fin.snoc t 0) (Pi.single (Fin.last k) 1) := by
    intro t
    have hPm : (List.ofFn fun i : Fin k => NormedSpace.exp (t i • Xs i)).prod ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := by
      refine list_prod_mem_UH _ ?_
      intro a ha
      simp only [List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact gp_exp_mem τ (hXs i) (t i)
    have h1 := ((hF.differentiable (by simp)) (Fin.snoc t 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (gp_snoc_hasDerivAt t 0)
    have h3 := ((M.rep τ ((List.ofFn fun i : Fin k => NormedSpace.exp (t i • Xs i)).prod)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (gp_sv_diffAt hv hX).hasDerivAt
    have h2 := h3.congr_of_eventuallyEq (f₁ := fun s : ℝ => M.rep τ ((List.ofFn fun i : Fin (k + 1) =>
          NormedSpace.exp ((Fin.snoc t s : Fin (k + 1) → ℝ) i •
            (Fin.snoc Xs X : Fin (k + 1) → Matrix (Fin V.rank) (Fin V.rank) ℂ) i)).prod) v)
      (Filter.Eventually.of_forall fun s => by
        show _ = M.rep τ ((List.ofFn fun i : Fin k => NormedSpace.exp (t i • Xs i)).prod)
          (M.rep τ (NormedSpace.exp (s • X)) v)
        beta_reduce
        rw [gp_prod_snoc, ← rep_mul_of_mem_UH M τ hPm (gp_exp_mem τ hX s)])
    exact h2.unique h1
  convert (hdF.comp gp_snoc_contDiff).clm_apply (contDiff_const (c := (Pi.single (Fin.last k) 1 : Fin (k + 1) → ℝ))) using 1
  funext t
  exact key t
theorem gp_sv_foldr {M : DSModel V S} {τ : D.what₂.Tau} :
    ∀ (l : List (Matrix (Fin V.rank) (Fin V.rank) ℂ)), (∀ X ∈ l, X ∈ lieAt V τ) → ∀ {v : M.H τ},
      SmoothVec (lieAt V τ) (M.rep τ) v → SmoothVec (lieAt V τ) (M.rep τ) (l.foldr (dRep (M.rep τ)) v)
  | [], _, _, hv => hv
  | X :: l, hl, _, hv => by
    rw [List.foldr_cons]
    exact gp_sv_dRep (gp_sv_foldr l (fun Y hY => hl Y (List.mem_cons_of_mem _ hY)) hv) (hl X (by simp))
theorem gp_dRep_add {M : DSModel V S} {τ : D.what₂.Tau} {v w : M.H τ}
    (hv : SmoothVec (lieAt V τ) (M.rep τ) v) (hw : SmoothVec (lieAt V τ) (M.rep τ) w)
    {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) :
    dRep (M.rep τ) X (v + w) = dRep (M.rep τ) X v + dRep (M.rep τ) X w := by
  show deriv (fun t : ℝ => M.rep τ (NormedSpace.exp (t • X)) (v + w)) 0 = _
  simp only [map_add]
  exact deriv_add (gp_sv_diffAt hv hX) (gp_sv_diffAt hw hX)
theorem gp_dRep_smul {M : DSModel V S} {τ : D.what₂.Tau} (c : ℂ) {v : M.H τ}
    (hv : SmoothVec (lieAt V τ) (M.rep τ) v) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ) :
    dRep (M.rep τ) X (c • v) = c • dRep (M.rep τ) X v := by
  show deriv (fun t : ℝ => M.rep τ (NormedSpace.exp (t • X)) (c • v)) 0 = _
  simp only [map_smul]
  exact deriv_const_smul c (gp_sv_diffAt hv hX)
theorem gp_foldr_add {M : DSModel V S} {τ : D.what₂.Tau} :
    ∀ (l : List (Matrix (Fin V.rank) (Fin V.rank) ℂ)), (∀ X ∈ l, X ∈ lieAt V τ) → ∀ {v w : M.H τ},
      SmoothVec (lieAt V τ) (M.rep τ) v → SmoothVec (lieAt V τ) (M.rep τ) w →
        l.foldr (dRep (M.rep τ)) (v + w) = l.foldr (dRep (M.rep τ)) v + l.foldr (dRep (M.rep τ)) w
  | [], _, _, _, _, _ => rfl
  | X :: l, hl, _, _, hv, hw => by
    have hl' : ∀ Y ∈ l, Y ∈ lieAt V τ := fun Y hY => hl Y (List.mem_cons_of_mem _ hY)
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, gp_foldr_add l hl' hv hw]
    exact gp_dRep_add (gp_sv_foldr l hl' hv) (gp_sv_foldr l hl' hw) (hl X (by simp))
theorem gp_foldr_smul {M : DSModel V S} {τ : D.what₂.Tau} (c : ℂ) :
    ∀ (l : List (Matrix (Fin V.rank) (Fin V.rank) ℂ)), (∀ X ∈ l, X ∈ lieAt V τ) → ∀ {v : M.H τ},
      SmoothVec (lieAt V τ) (M.rep τ) v → l.foldr (dRep (M.rep τ)) (c • v) = c • l.foldr (dRep (M.rep τ)) v
  | [], _, _, _ => rfl
  | X :: l, hl, _, hv => by
    have hl' : ∀ Y ∈ l, Y ∈ lieAt V τ := fun Y hY => hl Y (List.mem_cons_of_mem _ hY)
    rw [List.foldr_cons, List.foldr_cons, gp_foldr_smul c l hl' hv]
    exact gp_dRep_smul c (gp_sv_foldr l hl' hv) (hl X (by simp))
def gpSv (M : DSModel V S) (τ : D.what₂.Tau) : Submodule ℂ (M.H τ) where
  carrier := {w | SmoothVec (lieAt V τ) (M.rep τ) w}
  add_mem' hv hw := gp_sv_add hv hw
  zero_mem' := gp_sv_zero
  smul_mem' c _ hv := gp_sv_smul c hv
def gpWords (M : DSModel V S) (τ : D.what₂.Tau) (L : List (List (Matrix (Fin V.rank) (Fin V.rank) ℂ)))
    (hL : ∀ l ∈ L, ∀ X ∈ l, X ∈ lieAt V τ) : gpSv M τ →ₗ[ℂ] (Fin L.length → M.H τ) where
  toFun v := fun i => (L.get i).foldr (dRep (M.rep τ)) (v : M.H τ)
  map_add' v w := funext fun i => gp_foldr_add (L.get i) (hL _ (List.get_mem L i)) v.2 w.2
  map_smul' c v := funext fun i => gp_foldr_smul c (L.get i) (hL _ (List.get_mem L i)) v.2
def OrbitDerivCont : Prop :=
  ∀ {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau) (w : M.H τ),
    SmoothVec (lieAt V τ) (M.rep τ) w → ∀ l : List (Matrix (Fin V.rank) (Fin V.rank) ℂ),
      (∀ X ∈ l, X ∈ lieAt V τ) →
        Continuous fun h : PI.UpqRep.UJ (M.ε τ) => l.foldr (dRep (M.rep τ)) (M.σ τ (PI.UpqRep.umat h) w)
def gpTan (V : HSp D) (τ : D.what₂.Tau) : Submodule ℝ (Matrix (Fin V.rank) (Fin V.rank) ℂ) where
  carrier := lieAt V τ
  add_mem' {X Y} hX hY := by
    have hX' : Xᴴ * gramAt D V τ + gramAt D V τ * X = 0 := hX
    have hY' : Yᴴ * gramAt D V τ + gramAt D V τ * Y = 0 := hY
    show (X + Y)ᴴ * gramAt D V τ + gramAt D V τ * (X + Y) = 0
    rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hX', hY', add_zero]
  zero_mem' := by
    show (0 : Matrix (Fin V.rank) (Fin V.rank) ℂ)ᴴ * gramAt D V τ + gramAt D V τ * 0 = 0
    simp
  smul_mem' c X hX := by
    have h := CCRuleCW.lie_smul (gramAt D V τ) X hX c
    show (c • X)ᴴ * gramAt D V τ + gramAt D V τ * (c • X) = 0
    simpa only [Complex.coe_smul] using h
theorem gp_dRep_addX {M : DSModel V S} {τ : D.what₂.Tau} {v : M.H τ}
    (hv : SmoothVec (lieAt V τ) (M.rep τ) v) {X Y : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hX : X ∈ lieAt V τ) (hY : Y ∈ lieAt V τ) :
    dRep (M.rep τ) (X + Y) v = dRep (M.rep τ) X v + dRep (M.rep τ) Y v := by
  have : CompleteSpace (M.H τ) := (M.ds τ).1
  have hXY : X + Y ∈ lieAt V τ := (gpTan V τ).add_mem hX hY
  have hd : ∀ W, W ∈ lieAt V τ → HasDerivAt
      (fun t : ℝ => M.σ τ (NormedSpace.exp (t • (M.fr τ * W * (M.fr τ)⁻¹))) v) (dRep (M.rep τ) W v) 0 := by
    intro W hW
    have e : (fun t : ℝ => M.σ τ (NormedSpace.exp (t • (M.fr τ * W * (M.fr τ)⁻¹))) v) =
        fun t : ℝ => M.rep τ (NormedSpace.exp (t • W)) v := funext fun t => by rw [rep_exp]
    rw [e]
    exact (gp_sv_diffAt hv hW).hasDerivAt
  have hsum : M.fr τ * (X + Y) * (M.fr τ)⁻¹ = M.fr τ * X * (M.fr τ)⁻¹ + M.fr τ * Y * (M.fr τ)⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul]
  have h3 := hd (X + Y) hXY
  rw [hsum] at h3
  exact gp_deriv_add (urep M τ) (conj_lie M τ hX) (conj_lie M τ hY) (hd X hX) (hd Y hY) h3
theorem gp_dRep_smulR {M : DSModel V S} {τ : D.what₂.Tau} {v : M.H τ}
    (hv : SmoothVec (lieAt V τ) (M.rep τ) v) (c : ℝ) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hX : X ∈ lieAt V τ) : dRep (M.rep τ) (c • X) v = c • dRep (M.rep τ) X v := by
  show deriv (fun t : ℝ => M.rep τ (NormedSpace.exp (t • (c • X))) v) 0 =
    c • deriv (fun t : ℝ => M.rep τ (NormedSpace.exp (t • X)) v) 0
  have e : (fun t : ℝ => M.rep τ (NormedSpace.exp (t • (c • X))) v) =
      fun t : ℝ => (fun s : ℝ => M.rep τ (NormedSpace.exp (s • X)) v) (c * t) := by
    funext t
    rw [smul_smul, mul_comm t c]
  rw [e]
  exact (deriv_comp_mul_left c (fun s : ℝ => M.rep τ (NormedSpace.exp (s • X)) v) 0).trans (by rw [mul_zero])
def gpA (M : DSModel V S) (τ : D.what₂.Tau) (u : M.H τ) (hu : SmoothVec (lieAt V τ) (M.rep τ) u) :
    gpTan V τ →ₗ[ℝ] M.H τ where
  toFun Y := dRep (M.rep τ) (Y : Matrix (Fin V.rank) (Fin V.rank) ℂ) u
  map_add' X Y := gp_dRep_addX hu X.2 Y.2
  map_smul' c X := gp_dRep_smulR hu c X.2
end GvPairSec
end Formalism.IndefR.SchurOrthogonalityAlt
end


