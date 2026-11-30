-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.tower_T2_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:31:30.463767+00:00
-- url     : https://prove2.me/submissions/3ef0bc93-5d53-46db-8fdf-c331dad1b055

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_51.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerIdentityAtCutoffStatement
import Definitions.hex_6c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerHeightIdentityExpansionStatement
import Definitions.hex_30.hex_85.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CutoffCoefficientsBoundStatement
import Definitions.hex_ed.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LinRootRemainderBoundStatement
import Definitions.hex_91.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HomogeneousPowerSumDecompositionStatement
import Definitions.hex_05.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagShiftTotalLinRootPowerStatement
import Definitions.hex_98.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DominantPartialSumBoundsStatement
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Definitions.hex_df.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerT2
import Theorems.hex_6f.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_Top_label_term_lower
import Theorems.hex_01.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Top_linRoot_isHomogeneous
import Theorems.hex_31.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Top_spread_nonneg
import Theorems.hex_7a.hex_81.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Top_RegDominant_dominant__bd766be85fc2
import Theorems.hex_3c.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_Top_flagDeg_eq_weyl
import Theorems.hex_52.hex_47.Thm_GlobalTheory_T_cutoff_coefficients_bound
import Theorems.hex_c8.hex_09.Thm_GlobalTheory_T_dominant_partial_sum_bounds
import Theorems.hex_37.hex_28.Thm_GlobalTheory_T_flag_shift_total_lin_root_power
import Theorems.hex_35.hex_07.Thm_GlobalTheory_T_homogeneous_power_sum_decomposition
import Theorems.hex_b9.hex_ba.Thm_GlobalTheory_T_lin_root_remainder_bound
import Theorems.hex_ca.hex_3c.Thm_GlobalTheory_T_tower_height_identity_expansion
import Theorems.hex_7c.hex_cf.Thm_GlobalTheory_T_tower_identity_at_cutoff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
namespace GlobalTheory.CompanionTheory.Ar.Top
theorem _root_.solution : ∀ II : IntersectionSystem, ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N)
    (hh : RP Ψ N →ₗ[ℝ] ℝ) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (K C' rd Lval : ℝ), 0 ≤ K → 0 ≤ C' → 1 ≤ rd →
    T.Proportional → FrobShape frob → I9 (Ψ := Ψ) (N := N) hh → T.Prop6 II frob → T.ThmBA II hh →
    T.PropF II C' rd Lval → T.LowerBoundAtBase II hh frob K rd Lval → T.T2 II (K + C' + 2) rd Lval := by
  intro II Ψ _ _ N T hh frob K C' rd Lval hK hC hrd hprop hshape hI9 hP6 hBA hF hA0 u g hW B hB128 hB0 hbad
  have hN2 : 2 ≤ N := by
    have := T.j_pos; have := T.j_lt; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rcases isEmpty_or_nonempty Ψ with hΨ | hΨ
  · have h0 : (linRoot u : RP Ψ N) = 0 := by simp [linRoot]
    have hPB : T.PB II B u = 0 := by
      simp [RootTower.PB, RootTower.PPt, RootTower.PPc, h0, toA]
    have hbr : T.bracket rd Lval B u = 0 := by
      simp [RootTower.bracket, l1, spread]
    rw [hPB, hbr]
    simp
  obtain ⟨hg, hreg, -, -⟩ := id hW
  have hdom : Dominant u := RegDominant.dominant' hreg

  have hfpos : 1 ≤ Fintype.card Ψ := Fintype.card_pos
  have hBig : 4 * Fintype.card Ψ * N ^ 2 ≤ B := by
    have h1 : (4 * (Fintype.card Ψ : ℝ) * (N : ℝ) ^ 2) ≤ bigB0 u g := by
      unfold bigB0
      have h2 : 0 ≤ ‖u‖ / g := div_nonneg (norm_nonneg _) hg.le
      have h3 : 0 ≤ 4 * (Fintype.card Ψ : ℝ) * (N : ℝ) ^ 2 := by positivity
      nlinarith
    have h4 : (4 * (Fintype.card Ψ : ℝ) * (N : ℝ) ^ 2) < (B : ℝ) + 1 := lt_of_le_of_lt h1 hB0
    have h5 : 4 * Fintype.card Ψ * N ^ 2 < B + 1 := by exact_mod_cast h4
    omega
  obtain ⟨A₀, b₀, hId⟩ := GlobalTheory.T.tower_identity_at_cutoff II Ψ N T hh frob hprop hshape hP6 hBA B (by omega)
  have hAl := hA0 B A₀ b₀ hB128 hBig hbad hId
  have hfl := GlobalTheory.T.cutoff_coefficients_bound II Ψ N T hh frob C' rd Lval B A₀ b₀ hprop hI9 hF hB128 hbad hId
  have hHom : (linRoot u ^ (dimFl Ψ N + 1) : RP Ψ N).IsHomogeneous (dimFl Ψ N + 1) := by
    simpa using (linRoot_isHomogeneous u).pow (dimFl Ψ N + 1)
  obtain ⟨Q, hQ1, hQ2⟩ := GlobalTheory.T.homogeneous_power_sum_decomposition Ψ N _ hN2 hHom
  have hDec : IsDecomp (linRoot u ^ (dimFl Ψ N + 1)) Q := ⟨hQ1, hQ2⟩
  have hEq := GlobalTheory.T.tower_height_identity_expansion II Ψ N T hh frob B A₀ b₀ _ Q hId hDec
  have hRest := GlobalTheory.T.lin_root_remainder_bound Ψ N T.j T.bad frob u g B Q T.j_pos T.j_lt hW hB0 hDec
  have hhF : 0 ≤ hh (linRoot u ^ (dimFl Ψ N + 1)) := hI9.2.1 u hdom
  have hdeg : 0 < flagDeg u := (GlobalTheory.CompanionTheory.Ar.Top.flagDeg_eq_weyl Ψ N u).2.1 hreg
  have hV : 0 < T.volT := Finset.sum_pos (fun c _ => hprop.1 c) Finset.univ_nonempty
  have hLam : 0 ≤ bigLam B rd Lval := by
    unfold bigLam
    have h1 : (1 : ℝ) ≤ (B : ℝ) * rd := by
      have : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
      nlinarith
    have := Real.log_nonneg h1
    have := abs_nonneg Lval
    linarith
  set E : ℝ := ((dimFl Ψ N : ℝ) + 1) * flagDeg u with hE
  have hEpos : 0 < E := by positivity
  set abelian₂ := bigLam B rd Lval with hLamDef
  have hsum : -((K + C') * abelian₂ * l1 u) ≤
      ∑ σ, (A₀ * (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < T.j), u σ i) + b₀ * ∑ i, u σ i) := by
    have : ∀ σ ∈ (Finset.univ : Finset Ψ), -((K + C') * abelian₂ * ∑ i, |u σ i|) ≤
        A₀ * (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < T.j), u σ i) + b₀ * ∑ i, u σ i := by
      intro σ _
      obtain ⟨l1', l2', l3'⟩ := GlobalTheory.T.dominant_partial_sum_bounds N T.j (u σ) T.j_lt.le (by omega) (fun a b h => hdom σ a b h)
      exact label_term_lower hNpos hK hC hLam hAl hfl l1' l2' l3'
    have h2 := Finset.sum_le_sum this
    have h3 : ∑ σ, -((K + C') * abelian₂ * ∑ i, |u σ i|) = -((K + C') * abelian₂ * l1 u) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rfl
    rwa [h3] at h2
  have hShTot : -(A₀ * ∑ σ, Sh T.j σ (linRoot u ^ (dimFl Ψ N + 1))) -
      b₀ * ∑ σ, Tot σ (linRoot u ^ (dimFl Ψ N + 1)) =
      E * ∑ σ, (A₀ * (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < T.j), u σ i) + b₀ * ∑ i, u σ i) := by
    simp only [fun σ => (GlobalTheory.T.flag_shift_total_lin_root_power Ψ N T.j σ u).1, fun σ => (GlobalTheory.T.flag_shift_total_lin_root_power Ψ N T.j σ u).2]
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  have hSpread : 0 ≤ ((min T.j (N - T.j) : ℕ) : ℝ) * spread u :=
    mul_nonneg (Nat.cast_nonneg _) (spread_nonneg (by omega) u)
  have hl1 : 0 ≤ l1 u := Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hLl : 0 ≤ abelian₂ * l1 u := mul_nonneg hLam hl1
  set R := ∑ τ, ∑ k ∈ Finset.Icc 1 N, restSum T.j T.bad frob B τ k (Q τ k) with hR
  set Sp := ((min T.j (N - T.j) : ℕ) : ℝ) * spread u with hSp
  have hRl : -(2 * E * Sp) ≤ R := (abs_le.mp hRest).1
  have hinner : -((K + C' + 2) * E * (abelian₂ * l1 u + Sp)) ≤
      hh (linRoot u ^ (dimFl Ψ N + 1)) - A₀ * ∑ σ, Sh T.j σ (linRoot u ^ (dimFl Ψ N + 1)) -
        b₀ * ∑ σ, Tot σ (linRoot u ^ (dimFl Ψ N + 1)) + R := by
    have e1 : E * -((K + C') * abelian₂ * l1 u) ≤ E * ∑ σ, (A₀ * (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < T.j), u σ i) + b₀ * ∑ i, u σ i) :=
      mul_le_mul_of_nonneg_left hsum hEpos.le
    rw [← hShTot] at e1
    have e2 : 0 ≤ E * (2 * (abelian₂ * l1 u)) := by positivity
    have e3 : 0 ≤ E * ((K + C') * Sp) := mul_nonneg hEpos.le (mul_nonneg (add_nonneg hK hC) hSpread)
    nlinarith [e1, e2, e3, hRl, hhF]
  have hfin : T.volT * -((K + C' + 2) * E * (abelian₂ * l1 u + Sp)) ≤ T.PB II B u := by
    have : T.PB II B u = T.PPt II B (linRoot u ^ (dimFl Ψ N + 1)) := rfl
    rw [this, hEq]
    exact mul_le_mul_of_nonneg_left hinner hV.le
  have hgoal : -((K + C' + 2) * ((dimFl Ψ N : ℝ) + 1) * (T.volT * flagDeg u) * T.bracket rd Lval B u) =
      T.volT * -((K + C' + 2) * E * (abelian₂ * l1 u + Sp)) := by
    simp only [RootTower.bracket, hE, hSp, hLamDef]
    ring
  rw [hgoal]
  exact hfin
end GlobalTheory.CompanionTheory.Ar.Top
