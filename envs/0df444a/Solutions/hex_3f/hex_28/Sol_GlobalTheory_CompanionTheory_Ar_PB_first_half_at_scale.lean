-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.first_half_at_scale
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:33:33.113106+00:00
-- url     : https://prove2.me/submissions/e0b9c2cf-07c9-4f7e-bf9a-cc1e04c631f3

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicSquareBaseIntersectionStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_0a.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PZeroSetNull
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_cf.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsHomogeneousGrL
import Definitions.hex_f2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SquareSystemPolarVanishing
import Theorems.hex_68.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_isSmoothHerm_combLine
import Theorems.hex_c8.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_metricLocal
import Theorems.hex_f7.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_resExists
import Theorems.hex_e6.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_fromBase_comb
import Theorems.hex_a3.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_polar_cons_sub
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_polar_div
import Theorems.hex_71.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_pts_eq_polar
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_pull_comb0
import Theorems.hex_8c.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_pull_comb1
import Theorems.hex_2b.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_word_map
import Theorems.hex_6d.hex_dc.Thm_GlobalTheory_T_algebraic_square_base_intersection
import Theorems.hex_78.hex_68.Thm_GlobalTheory_T_arithmetic_intersection_multilinear_polar
import Theorems.hex_02.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_mcPts_not_mem_mcPts_dd9f6b21ff26
import Theorems.hex_61.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_halfInvLine_h_of_pos_2cba2ddf9fad
import Theorems.hex_be.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_halfInvLine_52cbab56b65e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.SqAt
theorem solution : Inputs → ∀ (II : IntersectionSystem), IsFullIntersectionSystem II →
    ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (d : ℕ) (σ : Type) [Fintype σ]
    (SY : AnSys (d + 1) σ) (P : Ideal (MRing ι)) (Re : Realis SY P) (a₀ : σ) (ε : σ → ℤ)
    (Q : SqSys Re a₀ ε) (n : σ → ℤ), n a₀ = 0 → ∀ t, 0 < t → t ≤ Q.an.SW.t₀ →
    polar (d + 2) (Re.num II t) (fun _ a => (n a : ℝ)) = 0 ∧ ∀ k : ℕ, 1 ≤ k → 2 * k ≤ d + 2 →
      polar (d + 2) (Re.num II t) (mix (2 * k) (fun a => (ε a : ℝ)) fun a => (n a : ℝ)) =
        -∑ i ∈ Finset.range k, polar (d + 2)
          (fun w => mInt Q.an.SW.A (fun r => Q.an.SW.potT (w r) t) (Q.an.gT t))
          (Q.an.wcoef (fun a => (n a : ℝ)) k i) := by
  intro hI II hII K _ ι _ d σ _ SY P Re a₀ ε Q n hn t ht ht'
  classical
  have htY : t ≤ SY.t₀ := ht'.trans Q.an.t₀_le
  let LY : σ → HermLine ι := fun a => Re.line a t
  let LW : Option σ → HermLine Q.alg.ιW := fun o => Q.ReW.line o t
  have hsY : ∀ a, IsSmoothHerm (LY a) := fun a => Re.line_smooth a t ht htY
  have hsW : ∀ o, IsSmoothHerm (LW o) := fun o => Q.ReW.line_smooth o t ht ht'
  have hne : ∀ k, Nonempty (ι k) := by
    obtain ⟨z, hz, -⟩ := GroundTheory.Heights₂.Heights.HilbertSamuel.exists_mcPts_not_mem_mcPts Re.arith Re.R.nondeg
    intro k
    obtain ⟨i, -⟩ := hz.1 k
    exact ⟨i⟩
  have hdegpos : (Re.deg : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Re.deg_pos.ne'
  have hpol : ∀ c : Fin (d + 2) → σ → ℤ, polar (d + 2) (Re.num II t) (fun r a => (c r a : ℝ)) =
      II K ι P (d + 2) (fun r => combLine LY (c r)) / Re.deg := by
    intro c
    rw [(GlobalTheory.T.arithmetic_intersection_multilinear_polar hI.metricLocal II hII K ι σ P (d + 2) LY c Re.arith hsY).2]
    exact polar_div _ _ _ _
  let Xi : HermLine ι := combLine LY ε
  let A : HermLine ι := combLine LY n
  let X₀ : HermLine Q.alg.ιW := combLine LW (i0 ε)
  let X₁ : HermLine Q.alg.ιW := combLine LW (i1 a₀ ε)
  let A₀ : HermLine Q.alg.ιW := combLine LW (i0 n)
  have hXia : Xi.a = (combLine Re.ref ε).a := by
    funext k
    show ∑ x, ε x * (Re.line x t).a k = ∑ x, ε x * (Re.ref x).a k
    simp only [Re.line_deg]
  have hsXi : IsSmoothHerm Xi := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsY _
  have hsA : IsSmoothHerm A := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsY _
  have hs0 : IsSmoothHerm X₀ := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsW _
  have hs1 : IsSmoothHerm X₁ := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsW _
  have hp0 : IsPullHerm (Q.alg.κ 0) (Q.alg.v 0) Xi X₀ :=
    pull_comb0 (Q.alg.block 0).1 LY LW ε fun a => Q.pull0 a t
  have hp1 : IsPullHerm (Q.alg.κ 1) (Q.alg.v 1) Xi X₁ :=
    pull_comb1 Q.alg hne LY LW a₀ ε (fun a => Q.pull0 a t) (Q.pull1 t) fun a h => Q.base a h t
  have hpA : IsPullHerm (Q.alg.κ 0) (Q.alg.v 0) A A₀ :=
    pull_comb0 (Q.alg.block 0).1 LY LW n fun a => Q.pull0 a t
  have hbase : FromBase Q.k₀ A := fromBase_comb LY a₀ n hn fun a h => Q.base a h t
  have hF := GlobalTheory.T.algebraic_square_base_intersection hI II hII K ι P d Q.k₀ _ Q.alg Xi X₀ X₁ hXia hsXi hp0 hp1 A A₀ hsA hbase hpA
  refine ⟨?_, fun k hk hk2 => ?_⟩
  · have h := hpol fun _ => n
    rw [h, hF.1, zero_div]

  have hc : ∀ k', 2 * ((Q.alg.dg k' : ℤ) - Q.alg.dh k') = -(X₀.a k' + X₁.a k') := by
    intro k'
    rw [Q.alg.deg_eq k', hp0.1, hp1.1, hXia]
  let Am : HermLine Q.alg.ιW :=
    GroundTheory.Heights₂.Heights.Inter.DiagRAux.halfInvLine X₀ X₁ (fun k' => (Q.alg.dg k' : ℤ) - Q.alg.dh k') hc
  have hAmS : IsSmoothHerm Am := GroundTheory.Heights₂.Heights.Inter.DiagRAux.isSmoothHerm_halfInvLine hs0 hs1 _ hc
  have hRat : IsRatSectionOn Q.alg.PW Am Q.alg.g Q.alg.h :=
    ⟨Q.alg.dg, Q.alg.dh, Q.alg.g_deg, Q.alg.h_deg, Q.alg.g_nmem, Q.alg.h_nmem, fun _ => rfl⟩
  have hAm : ∀ z ∈ mcPts Q.alg.PW, eval z (map (Int.castRingHom ℂ) (Q.alg.g * Q.alg.h)) ≠ 0 →
      logNormRat Am Q.alg.g Q.alg.h z = Q.alg.logNormT Xi z := by
    intro z hz hne'
    rw [map_mul, eval_mul] at hne'
    have hgz : ‖eval z (map (Int.castRingHom ℂ) Q.alg.g)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (left_ne_zero_of_mul hne')
    have hhz : ‖eval z (map (Int.castRingHom ℂ) Q.alg.h)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (right_ne_zero_of_mul hne')
    have h0 := X₀.pos z hz.1
    have h1 := X₁.pos z hz.1
    have hAmz : Am.h z = (X₀.h z * X₁.h z) ^ (-(1 / 2 : ℝ)) :=
      GroundTheory.Heights₂.Heights.Inter.DiagRAux.halfInvLine_h_of_pos _ _ _ _ z hz.1
    unfold logNormRat AlgSq.logNormT
    rw [hAmz, Real.log_div (div_ne_zero hgz hhz) (Real.rpow_pos_of_pos (mul_pos h0 h1) _).ne',
      Real.log_rpow (mul_pos h0 h1), Real.log_mul h0.ne' h1.ne', hp0.2 z, hp1.2 z]
    ring
  have hkey := fun c => SqAt.pts_eq_polar hI.resExists Q ht ht' Am hAmS hRat hAm c

  let cst : (Option σ → ℤ) → Option σ → ℝ := fun f o => (f o : ℝ)
  have hc0 : ∀ c : σ → ℤ, cst (i0 c) = Q.an.pull0 fun a => (c a : ℝ) := by
    intro c
    funext o
    cases o <;> simp [cst, i0, AnSq.pull0]
  have hc1 : cst (i1 a₀ ε) = Q.an.pull1 fun a => (ε a : ℝ) := by
    funext o
    cases o with
    | none => simp [cst, i1, AnSq.pull1]
    | some a =>
      by_cases h : a = a₀ <;> simp [cst, i1, AnSq.pull1, h]
  let Wd : ℕ → Fin (d + 1) → Option σ → ℤ := fun i => word (d + 1) k i (i0 ε) (i1 a₀ ε) (i0 n)
  have hcons : ∀ (x : Option σ → ℤ) (i : ℕ),
      (Fin.cons (combLine LW x) (word (d + 1) k i X₀ X₁ A₀) : Fin (d + 2) → HermLine Q.alg.ιW) =
        fun j => combLine LW ((Fin.cons (α := fun _ => Option σ → ℤ) x (Wd i) : Fin (d + 2) → Option σ → ℤ) j) := by
    intro x i
    have e : word (d + 1) k i X₀ X₁ A₀ = fun j => combLine LW (Wd i j) :=
      word_map (combLine LW) (d + 1) k i (i0 ε) (i1 a₀ ε) (i0 n)
    rw [e]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have hcast : ∀ (x : Option σ → ℤ) (i : ℕ),
      (fun r o => (((Fin.cons (α := fun _ => Option σ → ℤ) x (Wd i) : Fin (d + 2) → Option σ → ℤ) r o : ℤ) : ℝ)) =
        Fin.cons (α := fun _ => Option σ → ℝ) (cst x)
          (word (d + 1) k i (Q.an.pull0 fun a => (ε a : ℝ)) (Q.an.pull1 fun a => (ε a : ℝ))
            (Q.an.pull0 fun a => (n a : ℝ))) := by
    intro x i
    rw [← hc0 ε, ← hc1, ← hc0 n, word_map cst]
    funext r
    refine Fin.cases ?_ (fun j => ?_) r
    · rfl
    · rfl
  have hs : ∀ i, ptsIntegral Q.alg.PW (pot (Fin.cons X₀ (word (d + 1) k i X₀ X₁ A₀) : Fin (d + 2) → HermLine Q.alg.ιW))
        (Q.alg.logNormT Xi) -
      ptsIntegral Q.alg.PW (pot (Fin.cons X₁ (word (d + 1) k i X₀ X₁ A₀) : Fin (d + 2) → HermLine Q.alg.ιW))
        (Q.alg.logNormT Xi) =
      (Re.deg : ℝ) * polar (d + 2) (fun w => mInt Q.an.SW.A (fun r => Q.an.SW.potT (w r) t) (Q.an.gT t))
        (Q.an.wcoef (fun a => (n a : ℝ)) k i) := by
    intro i
    rw [hcons (i0 ε) i, hcons (i1 a₀ ε) i, hkey, hkey, hcast, hcast, ← mul_sub, hc0 ε, hc1]
    unfold AnSq.wcoef
    rw [polar_cons_sub]
  have hmix : (mix (2 * k) (fun a => (ε a : ℝ)) fun a => (n a : ℝ) : Fin (d + 2) → σ → ℝ) =
      fun r a => ((mix (2 * k) ε n r : σ → ℤ) a : ℝ) := by
    funext r a
    simp only [mix]
    split_ifs <;> rfl
  have hmixL : (fun r => combLine LY ((mix (2 * k) ε n : Fin (d + 2) → σ → ℤ) r)) = mix (2 * k) Xi A := by
    funext r
    simp only [mix]
    split_ifs <;> rfl
  rw [hmix, hpol, hmixL, hF.2 k hk hk2, Finset.sum_congr rfl fun i _ => hs i, ← Finset.mul_sum]
  field_simp
