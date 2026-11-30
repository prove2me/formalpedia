-- Prove2me | solution 1 for CustomHedge.Exist.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:33.621391+00:00
-- url     : https://prove2.me/submissions/7bb59617-cebb-410d-b109-b925bfc1f360

import Mathlib
import Definitions.hex_2d.hex_32.Def_CustomHedge_Exist_Model
import Definitions.hex_69.hex_3f.Def_CustomHedge_Exist_Supplement_Densities

open CustomHedge
open CustomHedge.Exist
open CustomHedge.Exist.Supplement

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Theorem 2 (p. 12). Let `X, Y, I` be `ℝ^N`-valued with a joint `P`-density `f_XYI`, let
`f^Q_X, f^Q_I` be densities of the laws of `X` and `I` under `Q`, and let `r_XI < 1`. For every
optimal pair `(H*, G*)` of problem (4), with `H*₀ = H* - E[H*]`, `G*₀ = G* - E[G*]`, there are
Borel payoff functions `H*₀(x) ∈ L²_X`, `G*₀(i) ∈ L²_I` with `H*₀ = H*₀(X)`, `G*₀ = G*₀(I)`,
`H* = H*₀(X) - c*_H`, `G* = G*₀(I) - c*_G` (`c*_H = E_Q[H*₀(X)]`, `c*_G = E_Q[G*₀(I)]`), and
`H*₀(x) = Π^X_0(x) + ∫ k(x, ξ) H*₀(ξ) dξ` for `L_P(X)`-a.e. `x` (the Fredholm equation (8)). -/
theorem solution (M : Market Ω (Rn N) (Rn N) (Rn N)) (hS : M.Standing)
    (f : Rn N → Rn N → Rn N → ℝ) (hf : IsJointDensity M f)
    (fQX fQI : Rn N → ℝ) (hQX : IsLawDensity (Qmeas M) M.X fQX)
    (hQI : IsLawDensity (Qmeas M) M.I fQI)
    (hr : M.maxCorr < 1) (H G : Ω → ℝ) (hopt : M.IsOptimal H G) :
    ∃ h₀ g₀ : Rn N → ℝ, Measurable h₀ ∧ Measurable g₀ ∧
      MemLp h₀ 2 (M.P.map M.X) ∧ MemLp g₀ 2 (M.P.map M.I) ∧
      (fun ω => H ω - ∫ ω', H ω' ∂M.P) =ᵐ[M.P] (fun ω => h₀ (M.X ω)) ∧
      (fun ω => G ω - ∫ ω', G ω' ∂M.P) =ᵐ[M.P] (fun ω => g₀ (M.I ω)) ∧
      H =ᵐ[M.P] (fun ω => h₀ (M.X ω) - M.EQ (fun ω' => h₀ (M.X ω'))) ∧
      G =ᵐ[M.P] (fun ω => g₀ (M.I ω) - M.EQ (fun ω' => g₀ (M.I ω'))) ∧
      ∀ᵐ x ∂(M.P.map M.X),
        h₀ x = Pi0Xfun M f fQX fQI x + ∫ ξ, kernel f x ξ * h₀ ξ := by
          obtain ⟨hP, hX, hY, hI, hrev, hpos2, hDm, hDpos, hD1, hD2, hrho, ha⟩ := hS
          obtain ⟨hfm, hf0, hflaw⟩ := hf
          obtain ⟨⟨⟨hHm, hH2⟩, ⟨hGm, hG2⟩, hEQH, hEQG⟩, hmax⟩ := hopt
          obtain ⟨h', hh'm, hh'⟩ : ∃ h' : Rn N → ℝ, Measurable h' ∧ H = h' ∘ M.X := by
            obtain ⟨g, hg, hg'⟩ := hHm.exists_eq_measurable_comp
            exact ⟨g, hg.measurable, hg'⟩
          obtain ⟨g', hg'm, hg'⟩ : ∃ g' : Rn N → ℝ, Measurable g' ∧ G = g' ∘ M.I := by
            obtain ⟨g, hg, hg'⟩ := hGm.exists_eq_measurable_comp
            exact ⟨g, hg.measurable, hg'⟩
          have hDint : Integrable M.D M.P := hD2.integrable one_le_two
          have hHint : Integrable H M.P := hH2.integrable one_le_two
          have hGint : Integrable G M.P := hG2.integrable one_le_two
          have hposint : Integrable M.pos M.P := hpos2.integrable one_le_two
          set EH := ∫ ω', H ω' ∂M.P with hEH
          set EG := ∫ ω', G ω' ∂M.P with hEG
          set Ep := ∫ ω', M.pos ω' ∂M.P with hEp
          -- abstract the payoff functions
          obtain ⟨h, hhdef⟩ : ∃ h : Rn N → ℝ, h = fun x => h' x - EH := ⟨_, rfl⟩
          obtain ⟨g, hgdef⟩ : ∃ g : Rn N → ℝ, g = fun x => g' x - EG := ⟨_, rfl⟩
          have hhm : Measurable h := by rw [hhdef]; exact hh'm.sub_const _
          have hgm : Measurable g := by rw [hgdef]; exact hg'm.sub_const _
          have hhX : ∀ ω, h (M.X ω) = H ω - EH := by intro ω; rw [hhdef, hh']; rfl
          have hgI : ∀ ω, g (M.I ω) = G ω - EG := by intro ω; rw [hgdef, hg']; rfl
          have hhXint : Integrable (fun ω => h (M.X ω)) M.P := by
            simp_rw [hhX]; exact hHint.sub (integrable_const _)
          have hgIint : Integrable (fun ω => g (M.I ω)) M.P := by
            simp_rw [hgI]; exact hGint.sub (integrable_const _)
          -- stationarity
          have hV2 : MemLp (M.pos + H + G) 2 M.P := (hpos2.add hH2).add hG2
          have hind2 : ∀ S : Set Ω, MeasurableSet S →
              MemLp (S.indicator (fun _ => (1:ℝ))) 2 M.P := fun S hS =>
            memLp_indicator_const 2 hS 1 (Or.inr (measure_ne_top _ _))
          have hstat : ∀ S : Set Ω, MeasurableSet S →
              (∀ ε : ℝ, M.U (M.pos + H + G + fun ω => ε * (S.indicator (fun _ => (1:ℝ)) ω
                  - ∫ ω in S, M.D ω ∂M.P)) ≤ M.U (M.pos + H + G)) →
              ∫ ω in S, ((M.pos ω - Ep + h (M.X ω) + g (M.I ω) - M.rho / M.a) + M.rho / M.a * M.D ω) ∂M.P
                = 0 := by
            intro S hS hε
            set c := ∫ ω in S, M.D ω ∂M.P with hc
            set V := M.pos + H + G with hV
            set J := S.indicator (fun _ => (1:ℝ)) with hJdef
            have hJ2 : MemLp J 2 M.P := hind2 S hS
            have hJi : Integrable J M.P := hJ2.integrable one_le_two
            have hZ2 : MemLp (fun ω => J ω - c) 2 M.P := hJ2.sub (memLp_const c)
            have hVi : Integrable V M.P := hV2.integrable one_le_two
            have hEZ : ∫ ω, (J ω - c) ∂M.P = M.P.real S - c := by
              rw [integral_sub hJi (integrable_const _)]
              simp [hJdef, integral_indicator hS]
            have hcov : covariance V (fun ω => J ω - c) M.P
                = (∫ ω in S, V ω ∂M.P) - (∫ ω, V ω ∂M.P) * M.P.real S := by
              rw [covariance_sub_const_right hJi, covariance_eq_sub hV2 hJ2]
              congr 1
              · rw [← integral_indicator hS]
                congr 1; funext ω
                by_cases hω : ω ∈ S <;> simp [hJdef, hω]
              · congr 1
                simp [hJdef, integral_indicator hS]
            have hB : M.rho * (M.P.real S - c) - M.a * ((∫ ω in S, V ω ∂M.P)
                - (∫ ω, V ω ∂M.P) * M.P.real S) = 0 := by
              have hq : ∀ ε : ℝ, ε * (M.rho * (M.P.real S - c) - M.a * ((∫ ω in S, V ω ∂M.P)
                  - (∫ ω, V ω ∂M.P) * M.P.real S)) ≤
                  ε ^ 2 * (M.a / 2 * variance (fun ω => J ω - c) M.P) := by
                intro ε
                have h1 := hε ε
                have hεZ2 : MemLp (fun ω => ε * (J ω - c)) 2 M.P := hZ2.const_mul ε
                rw [Market.U, Market.U, variance_add hV2 hεZ2, covariance_const_mul_right, hcov,
                  variance_const_mul] at h1
                have h2 : ∫ ω, (V + fun ω => ε * (J ω - c)) ω ∂M.P
                    = (∫ ω, V ω ∂M.P) + ε * (M.P.real S - c) := by
                  rw [← hEZ, ← integral_const_mul]
                  exact integral_add hVi (hεZ2.integrable one_le_two)
                rw [h2] at h1
                linarith
              have hC : 0 ≤ M.a / 2 * variance (fun ω => J ω - c) M.P :=
                mul_nonneg (by linarith) (variance_nonneg _ _)
              generalize M.a / 2 * variance (fun ω => J ω - c) M.P = C at hq hC
              generalize M.rho * (M.P.real S - c) - M.a * ((∫ ω in S, V ω ∂M.P)
                  - (∫ ω, V ω ∂M.P) * M.P.real S) = B at hq ⊢
              have h1 := hq (B / (C + 1))
              have hC1 : 0 < C + 1 := by linarith
              rw [div_mul_eq_mul_div, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ hC1 (by positivity)] at h1
              have h2 : B * B * (C + 1) ≤ B ^ 2 * C := by
                have : (B * B * (C + 1)) * (C + 1) ≤ (B ^ 2 * C) * (C + 1) := by nlinarith
                exact le_of_mul_le_mul_right this hC1
              have h3 : B ^ 2 ≤ 0 := by nlinarith
              exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 (sq_nonneg B))
            have hEV : ∫ ω, V ω ∂M.P = Ep + EH + EG := by
              rw [hV, hEp, hEH, hEG, ← integral_add hposint hHint]
              exact integral_add (hposint.add hHint) hGint
            have hgoal : ∀ ω, ((M.pos ω - Ep + h (M.X ω) + g (M.I ω) - M.rho / M.a)
                + M.rho / M.a * M.D ω) = (V ω - ((∫ ω, V ω ∂M.P) + M.rho / M.a)) + M.rho / M.a * M.D ω := by
              intro ω
              rw [hEV, hhX, hgI, hV]
              simp only [Pi.add_apply]; ring
            simp_rw [hgoal]
            have i1 : Integrable (fun ω => V ω - ((∫ ω, V ω ∂M.P) + M.rho / M.a)) M.P :=
              hVi.sub (integrable_const _)
            rw [integral_add i1.integrableOn
              (hDint.const_mul _).integrableOn, integral_sub hVi.integrableOn (integrable_const _),
              integral_const_mul, ← hc]
            simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
            have ha' : M.a ≠ 0 := ha.ne'
            field_simp
            linear_combination -hB
          have hsm : ∀ (S : Set Ω) (c ε : ℝ) (m : MeasurableSpace Ω), MeasurableSet[m] S →
              StronglyMeasurable[m] (fun ω => ε * (S.indicator (fun _ => (1:ℝ)) ω - c)) := by
            intro S c ε m hSm
            exact ((stronglyMeasurable_const.indicator hSm).sub stronglyMeasurable_const).const_mul ε
          have hfeas : ∀ (K : Ω → ℝ) (S : Set Ω) (ε : ℝ), MeasurableSet S →
              MemLp K 2 M.P → M.EQ K = 0 →
              MemLp (K + fun ω => ε * (S.indicator (fun _ => (1:ℝ)) ω
                  - ∫ ω in S, M.D ω ∂M.P)) 2 M.P ∧
              M.EQ (K + fun ω => ε * (S.indicator (fun _ => (1:ℝ)) ω
                  - ∫ ω in S, M.D ω ∂M.P)) = 0 := by
            intro K S ε hS hK hK0
            set c := ∫ ω in S, M.D ω ∂M.P with hc
            have hJ2 := hind2 S hS
            have hZ2 : MemLp (fun ω => ε * (S.indicator (fun _ => (1:ℝ)) ω - c)) 2 M.P :=
              (hJ2.sub (memLp_const c)).const_mul ε
            refine ⟨hK.add hZ2, ?_⟩
            · rw [Market.EQ] at hK0 ⊢
              have e1 : ∀ ω, (K + fun ω => ε * (S.indicator (fun _ => (1:ℝ)) ω - c)) ω * M.D ω =
                  K ω * M.D ω + ε * (S.indicator M.D ω - c * M.D ω) := by
                intro ω
                by_cases hω : ω ∈ S <;> simp [hω] <;> ring
              simp_rw [e1]
              have i1 : Integrable (fun ω => K ω * M.D ω) M.P := hK.integrable_mul hD2
              have i2 : Integrable (S.indicator M.D) M.P := hDint.indicator hS
              have i3 : Integrable (fun ω => c * M.D ω) M.P := hDint.const_mul c
              have i4 : Integrable (fun ω => ε * (S.indicator M.D ω - c * M.D ω)) M.P :=
                (i2.sub i3).const_mul ε
              rw [integral_add i1 i4, hK0, integral_const_mul, integral_sub i2 i3, integral_const_mul, hD1,
                integral_indicator hS, ← hc]
              ring
          have hstatX : ∀ A : Set (Rn N), MeasurableSet A →
              ∫ ω in M.X ⁻¹' A, ((M.pos ω - Ep + h (M.X ω) + g (M.I ω) - M.rho / M.a)
                + M.rho / M.a * M.D ω) ∂M.P = 0 := by
            intro A hA
            refine hstat _ (hX hA) fun ε => ?_
            obtain ⟨f1, f2⟩ := hfeas H (M.X ⁻¹' A) ε (hX hA) hH2 hEQH
            have := hmax _ G ⟨⟨hHm.add (hsm (M.X ⁻¹' A) _ ε M.FX ⟨A, hA, rfl⟩), f1⟩, ⟨hGm, hG2⟩, f2, hEQG⟩
            convert this using 2
            abel
          have hstatI : ∀ A : Set (Rn N), MeasurableSet A →
              ∫ ω in M.I ⁻¹' A, ((M.pos ω - Ep + h (M.X ω) + g (M.I ω) - M.rho / M.a)
                + M.rho / M.a * M.D ω) ∂M.P = 0 := by
            intro A hA
            refine hstat _ (hI hA) fun ε => ?_
            obtain ⟨f1, f2⟩ := hfeas G (M.I ⁻¹' A) ε (hI hA) hG2 hEQG
            have := hmax H _ ⟨⟨hHm, hH2⟩, ⟨hGm.add (hsm (M.I ⁻¹' A) _ ε M.FI ⟨A, hA, rfl⟩), f1⟩, hEQH, f2⟩
            convert this using 2
            abel
          -- transfer to densities
          have hJ : ∀ u : Rn N × Rn N × Rn N → ℝ, Measurable u →
              Integrable (fun ω => u (M.X ω, M.Y ω, M.I ω)) M.P →
              Integrable (fun z => u z * f z.1 z.2.1 z.2.2) ∧
              ∀ S : Set (Rn N × Rn N × Rn N), MeasurableSet S →
                ∫ ω in (fun ω => (M.X ω, M.Y ω, M.I ω)) ⁻¹' S, u (M.X ω, M.Y ω, M.I ω) ∂M.P =
                  ∫ z in S, u z * f z.1 z.2.1 z.2.2 := by
            intro u hu hui
            have hΦ : Measurable (fun ω => (M.X ω, M.Y ω, M.I ω)) := hX.prodMk (hY.prodMk hI)
            have hfe : Measurable (fun z : Rn N × Rn N × Rn N => ENNReal.ofReal (f z.1 z.2.1 z.2.2)) :=
              hfm.ennreal_ofReal
            constructor
            · have h1 : Integrable u (M.P.map (fun ω => (M.X ω, M.Y ω, M.I ω))) :=
                (integrable_map_measure hu.aestronglyMeasurable hΦ.aemeasurable).2 hui
              rw [hflaw, integrable_withDensity_iff hfe (by simp)] at h1
              refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
              simp [ENNReal.toReal_ofReal (hf0 _ _ _)]
            · intro S hS
              rw [← setIntegral_map hS hu.aestronglyMeasurable hΦ.aemeasurable, hflaw,
                setIntegral_withDensity_eq_setIntegral_toReal_smul hfe (by simp) _ hS]
              refine setIntegral_congr_fun hS fun z _ => ?_
              simp [ENNReal.toReal_ofReal (hf0 _ _ _), mul_comm]
          have hQ : ∀ (Z : Ω → Rn N) (q : Rn N → ℝ), Measurable Z → IsLawDensity (Qmeas M) Z q →
              Integrable q ∧ ∀ A : Set (Rn N), MeasurableSet A →
                ∫ ω in Z ⁻¹' A, M.D ω ∂M.P = ∫ x in A, q x := by
            rintro Z q hZ ⟨hqm, hq0, hqlaw⟩
            have hA : ∀ A : Set (Rn N), MeasurableSet A →
                ∫⁻ ω in Z ⁻¹' A, ENNReal.ofReal (M.D ω) ∂M.P = ∫⁻ x in A, ENNReal.ofReal (q x) := by
              intro A hA
              rw [← withDensity_apply _ hA, ← hqlaw, Measure.map_apply hZ hA, Qmeas,
                withDensity_apply _ (hZ hA)]
            have hD0 : 0 ≤ᵐ[M.P] M.D := hDpos.mono fun _ h => h.le
            constructor
            · refine ⟨hqm.aestronglyMeasurable, ?_⟩
              rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hq0)]
              have := hA Set.univ MeasurableSet.univ
              simp only [Set.preimage_univ, Measure.restrict_univ] at this
              rw [← this, ← hasFiniteIntegral_iff_ofReal hD0]
              exact hDint.2
            · intro A hAm
              rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hD0)
                hDm.aestronglyMeasurable, hA A hAm,
                integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hq0)
                hqm.aestronglyMeasurable]
          obtain ⟨hQXi, hQXA⟩ := hQ M.X fQX hX hQX
          obtain ⟨hQIi, hQIA⟩ := hQ M.I fQI hI hQI
          -- Fubini, X on the left
          have hL : ∀ w : Rn N × Rn N × Rn N → ℝ, Integrable w →
              (∀ᵐ x, Integrable (fun p : Rn N × Rn N => w (x, p))) ∧
              Integrable (fun x => ∫ p : Rn N × Rn N, w (x, p)) ∧
              ∀ A : Set (Rn N), MeasurableSet A →
                ∫ x in A, ∫ p : Rn N × Rn N, w (x, p) = ∫ z in {z : Rn N × Rn N × Rn N | z.1 ∈ A}, w z := by
            intro w hw
            rw [Measure.volume_eq_prod] at hw
            refine ⟨hw.prod_right_ae, hw.integral_prod_left, fun A hA => ?_⟩
            have : {z : Rn N × Rn N × Rn N | z.1 ∈ A} = A ×ˢ Set.univ := by ext z; simp
            rw [this, Measure.volume_eq_prod (Rn N) (Rn N × Rn N), setIntegral_prod _ hw.integrableOn]
            simp
          have hR : ∀ w : Rn N × Rn N × Rn N → ℝ, Integrable w →
              (∀ᵐ i, Integrable (fun p : Rn N × Rn N => w (p.1, p.2, i))) ∧
              Integrable (fun i => ∫ p : Rn N × Rn N, w (p.1, p.2, i)) ∧
              ∀ A : Set (Rn N), MeasurableSet A →
                ∫ i in A, ∫ p : Rn N × Rn N, w (p.1, p.2, i) =
                  ∫ z in {z : Rn N × Rn N × Rn N | z.2.2 ∈ A}, w z := by
            intro w hw
            let e : Rn N × (Rn N × Rn N) ≃ᵐ Rn N × Rn N × Rn N :=
              MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
            have he : MeasurePreserving e volume volume :=
              (measurePreserving_prodAssoc volume volume volume).comp Measure.measurePreserving_swap
            have hwe : Integrable (fun z => w (e z)) :=
              (he.integrable_comp_emb e.measurableEmbedding).2 hw
            obtain ⟨h1, h2, h3⟩ := hL _ hwe
            refine ⟨h1, h2, fun A hA => ?_⟩
            refine (h3 A hA).trans ?_
            exact he.setIntegral_preimage_emb e.measurableEmbedding w {z | z.2.2 ∈ A}
          -- integrability of the pieces
          obtain ⟨hfint, hfS⟩ : Integrable (fun z : Rn N × Rn N × Rn N => f z.1 z.2.1 z.2.2) ∧
              ∀ S : Set (Rn N × Rn N × Rn N), MeasurableSet S →
                M.P.real ((fun ω => (M.X ω, M.Y ω, M.I ω)) ⁻¹' S) = ∫ z in S, f z.1 z.2.1 z.2.2 := by
            obtain ⟨h1, h2⟩ := hJ (fun _ => 1) measurable_const (integrable_const _)
            simp only [one_mul] at h1 h2
            refine ⟨h1, fun S hS => ?_⟩
            rw [← h2 S hS]; simp
          have hrev' : Measurable (fun z : Rn N × Rn N × Rn N => M.revenue z.1 z.2.1) :=
            hrev.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
          have hpi := (hJ (fun z => M.revenue z.1 z.2.1) hrev' hposint).1
          have hhi := (hJ (fun z => h z.1) (hhm.comp measurable_fst) hhXint).1
          have hgi := (hJ (fun z => g z.2.2) (hgm.comp (measurable_snd.comp measurable_snd)) hgIint).1
          have hΨm : Measurable (fun z : Rn N × Rn N × Rn N =>
              M.revenue z.1 z.2.1 - Ep + h z.1 + g z.2.2 - M.rho / M.a) :=
            (((hrev'.sub_const _).add (hhm.comp measurable_fst)).add
              (hgm.comp (measurable_snd.comp measurable_snd))).sub_const _
          have hΨi : Integrable (fun ω => M.pos ω - Ep + h (M.X ω) + g (M.I ω) - M.rho / M.a) M.P :=
            (((hposint.sub (integrable_const _)).add hhXint).add hgIint).sub (integrable_const _)
          obtain ⟨hΨfi, hΨfS⟩ := hJ _ hΨm hΨi
          simp only at hΨfi hΨfS
          -- the projected first order conditions in density form
          have hXeq : ∀ᵐ x, (h x - Ep - M.rho / M.a) * fX f x
              + (∫ p : Rn N × Rn N, M.revenue x p.1 * f x p.1 p.2)
              + (∫ p : Rn N × Rn N, g p.2 * f x p.1 p.2) + M.rho / M.a * fQX x = 0 := by
            obtain ⟨l1, l2, l3⟩ := hL _ hΨfi
            have h0 : (fun x => (∫ p : Rn N × Rn N, (M.revenue x p.1 - Ep + h x + g p.2 - M.rho / M.a)
                * f x p.1 p.2) + M.rho / M.a * fQX x) =ᵐ[volume] 0 := by
              refine (l2.add (hQXi.const_mul _)).ae_eq_zero_of_forall_setIntegral_eq_zero ?_
              intro A hA _
              have hS1 : MeasurableSet {z : Rn N × Rn N × Rn N | z.1 ∈ A} := measurable_fst hA
              have hs := hstatX A hA
              rw [integral_add hΨi.integrableOn (hDint.const_mul _).integrableOn, integral_const_mul,
                hQXA A hA] at hs
              have hs2 := hΨfS _ hS1
              simp only [Pi.add_apply]
              rw [integral_add l2.integrableOn (hQXi.const_mul _).integrableOn, integral_const_mul, l3 A hA,
                ← hs2]
              exact hs
            filter_upwards [h0, (hL _ hfint).1, (hL _ hpi).1, (hL _ hgi).1] with x hx i1 i2 i3
            simp only [Pi.zero_apply] at hx
            rw [← hx, fX, ← integral_const_mul]
            congr 1
            refine ((integral_add (f := fun p : Rn N × Rn N => (h x - Ep - M.rho / M.a) * f x p.1 p.2
              + M.revenue x p.1 * f x p.1 p.2) ((i1.const_mul _).add i2) i3).trans
              (congrArg₂ (· + ·) (integral_add (i1.const_mul _) i2) rfl)).symm.trans ?_
            refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
            simp only; ring
          have hIeq : ∀ᵐ i, (g i - Ep - M.rho / M.a) * fI f i
              + (∫ p : Rn N × Rn N, M.revenue p.1 p.2 * f p.1 p.2 i)
              + (∫ p : Rn N × Rn N, h p.1 * f p.1 p.2 i) + M.rho / M.a * fQI i = 0 := by
            obtain ⟨l1, l2, l3⟩ := hR _ hΨfi
            have h0 : (fun i => (∫ p : Rn N × Rn N, (M.revenue p.1 p.2 - Ep + h p.1 + g i - M.rho / M.a)
                * f p.1 p.2 i) + M.rho / M.a * fQI i) =ᵐ[volume] 0 := by
              refine (l2.add (hQIi.const_mul _)).ae_eq_zero_of_forall_setIntegral_eq_zero ?_
              intro A hA _
              have hS1 : MeasurableSet {z : Rn N × Rn N × Rn N | z.2.2 ∈ A} :=
                (measurable_snd.comp measurable_snd) hA
              have hs := hstatI A hA
              rw [integral_add hΨi.integrableOn (hDint.const_mul _).integrableOn, integral_const_mul,
                hQIA A hA] at hs
              have hs2 := hΨfS _ hS1
              simp only [Pi.add_apply]
              rw [integral_add l2.integrableOn (hQIi.const_mul _).integrableOn, integral_const_mul, l3 A hA,
                ← hs2]
              exact hs
            filter_upwards [h0, (hR _ hfint).1, (hR _ hpi).1, (hR _ hhi).1] with i hx i1 i2 i3
            simp only [Pi.zero_apply] at hx
            rw [← hx, fI, ← integral_const_mul]
            congr 1
            refine ((integral_add (f := fun p : Rn N × Rn N => (g i - Ep - M.rho / M.a) * f p.1 p.2 i
              + M.revenue p.1 p.2 * f p.1 p.2 i) ((i1.const_mul _).add i2) i3).trans
              (congrArg₂ (· + ·) (integral_add (i1.const_mul _) i2) rfl)).symm.trans ?_
            refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
            simp only; ring
          -- marginals
          have hfXIm : Measurable (fun p : Rn N × Rn N => fXI f p.1 p.2) := by
            have : StronglyMeasurable (Function.uncurry
                (fun (p : Rn N × Rn N) (y : Rn N) => f p.1 y p.2)) :=
              (hfm.comp ((measurable_fst.comp measurable_fst).prodMk
                (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).stronglyMeasurable
            exact this.integral_prod_right.measurable
          have hfIm : Measurable (fI f) := by
            have : StronglyMeasurable (Function.uncurry
                (fun (i : Rn N) (p : Rn N × Rn N) => f p.1 p.2 i)) :=
              (hfm.comp ((measurable_fst.comp measurable_snd).prodMk
                ((measurable_snd.comp measurable_snd).prodMk measurable_fst))).stronglyMeasurable
            exact this.integral_prod_right.measurable
          have hfXm : Measurable (fX f) := by
            have : StronglyMeasurable (Function.uncurry
                (fun (x : Rn N) (p : Rn N × Rn N) => f x p.1 p.2)) := hfm.stronglyMeasurable
            exact this.integral_prod_right.measurable
          have hfXI0 : ∀ x i, 0 ≤ fXI f x i := fun x i => integral_nonneg fun y => hf0 _ _ _
          have hfI0 : ∀ i, 0 ≤ fI f i := fun i => integral_nonneg fun y => hf0 _ _ _
          have hC0 : ∀ i, Integrable (fun x => fXI f x i / fI f i) ∧ ∫ x, fXI f x i / fI f i ≤ 1 := by
            intro i
            by_cases hi : Integrable (fun p : Rn N × Rn N => f p.1 p.2 i)
            · rw [Measure.volume_eq_prod] at hi
              refine ⟨hi.integral_prod_left.div_const _, ?_⟩
              rw [integral_div]
              have : ∫ x, fXI f x i = fI f i := by
                rw [fI, Measure.volume_eq_prod, integral_prod _ hi]; rfl
              rw [this]; exact div_self_le_one _
            · have : fI f i = 0 := integral_undef hi
              simp [this]
          have hC2 : ∀ {β : Type} [MeasurableSpace β] (ν : Measure β) [SFinite ν] (t : β → Rn N),
              Measurable t → ∀ v : β → ℝ, Integrable v ν →
              ∀ᵐ x, Integrable (fun b => fXI f x (t b) / fI f (t b) * v b) ν := by
            intro β _ ν _ t ht v hv
            have hm : Measurable (fun p : Rn N × β => fXI f p.1 (t p.2) / fI f (t p.2)) :=
              (hfXIm.comp (measurable_fst.prodMk (ht.comp measurable_snd))).div
                (hfIm.comp (ht.comp measurable_snd))
            have hmeas : AEStronglyMeasurable (fun p : Rn N × β => fXI f p.1 (t p.2) / fI f (t p.2) * v p.2)
                ((volume : Measure (Rn N)).prod ν) :=
              hm.aestronglyMeasurable.mul hv.aestronglyMeasurable.comp_snd
            refine Integrable.prod_right_ae ((integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩)
            · exact Filter.Eventually.of_forall fun b => (hC0 (t b)).1.mul_const (v b)
            · refine Integrable.mono hv ?_ (Filter.Eventually.of_forall fun b => ?_)
              · exact hmeas.norm.prod_swap.integral_prod_right'
              · have : ∀ x, ‖fXI f x (t b) / fI f (t b) * v b‖ = fXI f x (t b) / fI f (t b) * |v b| := by
                  intro x
                  rw [norm_mul, Real.norm_of_nonneg (div_nonneg (hfXI0 _ _) (hfI0 _)), Real.norm_eq_abs]
                simp_rw [this, integral_mul_const]
                rw [norm_mul, Real.norm_of_nonneg
                  (integral_nonneg fun x => div_nonneg (hfXI0 _ _) (hfI0 _)), Real.norm_eq_abs, abs_abs]
                exact mul_le_of_le_one_left (abs_nonneg _) (hC0 (t b)).2
          -- f vanishes where f_I does
          have hvan : ∀ᵐ x, ∀ᵐ i, fI f i = 0 → fXI f x i = 0 := by
            have hAm : MeasurableSet {i | fI f i = 0} := hfIm (measurableSet_singleton 0)
            have hSm : MeasurableSet {z : Rn N × Rn N × Rn N | z.2.2 ∈ {i | fI f i = 0}} :=
              (measurable_snd.comp measurable_snd) hAm
            have h1 : ∫ z in {z : Rn N × Rn N × Rn N | z.2.2 ∈ {i | fI f i = 0}},
                f z.1 z.2.1 z.2.2 = 0 := by
              rw [← (hR _ hfint).2.2 _ hAm]
              exact setIntegral_eq_zero_of_forall_eq_zero fun i hi => hi
            rw [setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun z => hf0 _ _ _)
              hfint.integrableOn, Filter.EventuallyEq, ae_restrict_iff' hSm,
              Measure.volume_eq_prod] at h1
            filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
            rw [Measure.volume_eq_prod] at hx
            have hx2 := (Measure.measurePreserving_swap (μ := (volume : Measure (Rn N)))
              (ν := (volume : Measure (Rn N)))).quasiMeasurePreserving.ae hx
            filter_upwards [Measure.ae_ae_of_ae_prod hx2] with i hi h0
            refine integral_eq_zero_of_ae ?_
            filter_upwards [hi] with y hy
            exact hy h0
          -- law of X
          have hlawX : ∀ p : Rn N → Prop, (∀ᵐ x, p x) → ∀ᵐ x ∂(M.P.map M.X), p x := by
            have hac : M.P.map M.X ≪ volume := by
              refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
              rw [Measure.map_apply hX hs]
              have hS1 : MeasurableSet {z : Rn N × Rn N × Rn N | z.1 ∈ s} := measurable_fst hs
              have h2 : (volume : Measure (Rn N × Rn N × Rn N)) {z | z.1 ∈ s} = 0 :=
                (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Rn N)))
                  (ν := (volume : Measure (Rn N × Rn N)))).preimage_null h0
              have h3 := hfS _ hS1
              rw [setIntegral_measure_zero _ h2, measureReal_eq_zero_iff] at h3
              exact h3
            exact fun p hp => hac.ae_le hp
          have hfXne : ∀ᵐ x ∂(M.P.map M.X), fX f x ≠ 0 := by
            have hAm : MeasurableSet {x | fX f x = 0} := hfXm (measurableSet_singleton 0)
            have hS1 : MeasurableSet {z : Rn N × Rn N × Rn N | z.1 ∈ {x | fX f x = 0}} :=
              measurable_fst hAm
            have h3 := hfS _ hS1
            have h4 : ∫ x in {x | fX f x = 0}, ∫ p : Rn N × Rn N, f x p.1 p.2 = 0 :=
              setIntegral_eq_zero_of_forall_eq_zero fun x hx => hx
            rw [← (hL _ hfint).2.2 _ hAm, h4, measureReal_eq_zero_iff] at h3
            have hAm' : MeasurableSet {x | fX f x ≠ 0} := hAm.compl
            rw [ae_map_iff hX.aemeasurable hAm', ae_iff]
            simpa using h3
          -- collapse
          have hcol1 : ∀ᵐ x, ∫ p : Rn N × Rn N, M.revenue x p.1 * f x p.1 p.2
              = ∫ y, M.revenue x y * fXY f x y := by
            filter_upwards [(hL _ hpi).1] with x hx
            rw [Measure.volume_eq_prod] at hx ⊢
            rw [integral_prod _ hx]
            simp only [integral_const_mul]
            rfl
          have hcol2 : ∀ᵐ x, Integrable (fun i => g i * fXI f x i) ∧
              ∫ p : Rn N × Rn N, g p.2 * f x p.1 p.2 = ∫ i, g i * fXI f x i := by
            filter_upwards [(hL _ hgi).1] with x hx
            rw [Measure.volume_eq_prod] at hx ⊢
            rw [integral_prod_symm _ hx]
            have := hx.integral_prod_right
            simp only [integral_const_mul] at this ⊢
            exact ⟨this, rfl⟩
          have hcol3 : ∀ᵐ x, Integrable (fun i => fXI f x i) ∧ fX f x = ∫ i, fXI f x i := by
            filter_upwards [(hL _ hfint).1] with x hx
            rw [Measure.volume_eq_prod] at hx
            refine ⟨hx.integral_prod_right, ?_⟩
            rw [fX, Measure.volume_eq_prod, integral_prod_symm _ hx]
            rfl
          -- main fubini terms
          have hB := hC2 (volume : Measure (Rn N × Rn N × Rn N)) (fun z => z.2.2)
            (measurable_snd.comp measurable_snd) _ hpi
          have hC := hC2 (volume : Measure (Rn N × Rn N × Rn N)) (fun z => z.2.2)
            (measurable_snd.comp measurable_snd) _ hhi
          have hD := hC2 (volume : Measure (Rn N)) (fun z => z) measurable_id _ hQIi
          have hker : ∀ᵐ x, ∫ z : Rn N × Rn N × Rn N,
              fXI f x z.2.2 / fI f z.2.2 * (h z.1 * f z.1 z.2.1 z.2.2) =
              ∫ ξ, h ξ * ∫ i, fXI f x i / fI f i * fXI f ξ i := by
            filter_upwards [hC] with x hx
            have hx1 := (hL _ hx).1
            have := (hL _ hx).2.2 Set.univ MeasurableSet.univ
            simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ] at this
            rw [← this]
            refine integral_congr_ae ?_
            filter_upwards [hx1] with ξ hξ
            rw [Measure.volume_eq_prod] at hξ ⊢
            rw [integral_prod_symm _ hξ, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun i => ?_)
            simp only [integral_const_mul]
            have : fXI f ξ i = ∫ y, f ξ y i := rfl
            rw [this]; ring
          have hfinal : ∀ᵐ x, fX f x ≠ 0 →
                h x = Pi0Xfun M f fQX fQI x + ∫ ξ, kernel f x ξ * h ξ := by
            filter_upwards [hXeq, hvan, hcol1, hcol2, hcol3, hB, hC, hD, hker] with
              x e1 e2 e3 e4 e5 iB iC iD e6 hne
            obtain ⟨i4, e4⟩ := e4
            obtain ⟨i5, e5⟩ := e5
            obtain ⟨-, rB, eB⟩ := hR _ iB
            obtain ⟨-, rC, eC⟩ := hR _ iC
            have eB := eB Set.univ MeasurableSet.univ
            have eC := eC Set.univ MeasurableSet.univ
            simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, integral_const_mul]
              at eB eC rB rC
            have key : ∫ i, g i * fXI f x i = (Ep + M.rho / M.a) * (∫ i, fXI f x i)
                - (∫ i, fXI f x i / fI f i * ∫ p : Rn N × Rn N, M.revenue p.1 p.2 * f p.1 p.2 i)
                - (∫ i, fXI f x i / fI f i * ∫ p : Rn N × Rn N, h p.1 * f p.1 p.2 i)
                - M.rho / M.a * ∫ i, fXI f x i / fI f i * fQI i := by
              rw [← integral_const_mul, ← integral_const_mul]
              have i5' := i5.const_mul (Ep + M.rho / M.a)
              have iD' := iD.const_mul (M.rho / M.a)
              rw [← integral_sub i5' rB]
              have s1 := i5'.sub rB
              rw [← integral_sub (f := fun i => (Ep + M.rho / M.a) * fXI f x i - fXI f x i / fI f i *
                ∫ p : Rn N × Rn N, M.revenue p.1 p.2 * f p.1 p.2 i) s1 rC]
              have s2 := s1.sub rC
              rw [← integral_sub (f := fun i => (Ep + M.rho / M.a) * fXI f x i - (fXI f x i / fI f i *
                ∫ p : Rn N × Rn N, M.revenue p.1 p.2 * f p.1 p.2 i) - fXI f x i / fI f i *
                ∫ p : Rn N × Rn N, h p.1 * f p.1 p.2 i) s2 iD']
              refine integral_congr_ae ?_
              filter_upwards [e2, hIeq] with i v1 v2
              by_cases h0 : fI f i = 0
              · simp [v1 h0]
              · have : fXI f x i = fXI f x i / fI f i * fI f i := by field_simp
                generalize fXI f x i / fI f i = r at *
                rw [this]
                linear_combination r * v2
            rw [eB, eC, e6, ← e5] at key
            rw [e3, e4, key] at e1
            have k1 : ∫ ξ, kernel f x ξ * h ξ = (∫ ξ, h ξ * ∫ i, fXI f x i / fI f i * fXI f ξ i) / fX f x := by
              rw [← integral_div]
              congr 1; funext ξ
              rw [kernel, mul_comm, mul_div_assoc, ← integral_div]
              congr 2; funext i
              rw [div_mul_eq_div_div_swap]; ring
            have k2 : ∫ y, M.revenue x y * fXY f x y / fX f x = (∫ y, M.revenue x y * fXY f x y) / fX f x :=
              integral_div _ _
            have k3 : ∫ z : Rn N × Rn N × Rn N,
                M.revenue z.1 z.2.1 * (f z.1 z.2.1 z.2.2 * fXI f x z.2.2) / (fX f x * fI f z.2.2) =
                (∫ z : Rn N × Rn N × Rn N,
                  fXI f x z.2.2 / fI f z.2.2 * (M.revenue z.1 z.2.1 * f z.1 z.2.1 z.2.2)) / fX f x := by
              rw [← integral_div]
              congr 1; funext z
              rw [div_mul_eq_div_div_swap]; ring
            have k4 : ∫ i, fQI i * fXI f x i / (fX f x * fI f i) =
                (∫ i, fXI f x i / fI f i * fQI i) / fX f x := by
              rw [← integral_div]
              congr 1; funext i
              rw [div_mul_eq_div_div_swap]; ring
            rw [Pi0Xfun, k1, k2, k3, k4]
            have : h x = (h x * fX f x) / fX f x := by field_simp
            rw [this]
            rw [← sub_eq_zero]
            have e1' := congrArg (fun t => t / fX f x) e1
            simp only [zero_div] at e1'
            rw [← e1']
            have hone : fX f x / fX f x = 1 := div_self hne
            ring_nf
          refine ⟨h, g, hhm, hgm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [memLp_map_measure_iff hhm.aestronglyMeasurable hX.aemeasurable]
            exact (hH2.sub (memLp_const EH)).ae_eq (Filter.Eventually.of_forall fun ω => (hhX ω).symm)
          · rw [memLp_map_measure_iff hgm.aestronglyMeasurable hI.aemeasurable]
            exact (hG2.sub (memLp_const EG)).ae_eq (Filter.Eventually.of_forall fun ω => (hgI ω).symm)
          · exact Filter.Eventually.of_forall fun ω => (hhX ω).symm
          · exact Filter.Eventually.of_forall fun ω => (hgI ω).symm
          · have : M.EQ (fun ω' => h (M.X ω')) = -EH := by
              rw [Market.EQ] at hEQH ⊢
              simp_rw [hhX, sub_mul]
              have i1 : Integrable (fun ω => H ω * M.D ω) M.P := hH2.integrable_mul hD2
              rw [integral_sub i1 (hDint.const_mul _), integral_const_mul, hD1]
              rw [hEQH]; ring
            refine Filter.Eventually.of_forall fun ω => ?_
            rw [this]; beta_reduce; rw [hhX]; ring
          · have : M.EQ (fun ω' => g (M.I ω')) = -EG := by
              rw [Market.EQ] at hEQG ⊢
              simp_rw [hgI, sub_mul]
              have i1 : Integrable (fun ω => G ω * M.D ω) M.P := hG2.integrable_mul hD2
              rw [integral_sub i1 (hDint.const_mul _), integral_const_mul, hD1]
              rw [hEQG]; ring
            refine Filter.Eventually.of_forall fun ω => ?_
            rw [this]; beta_reduce; rw [hgI]; ring
          · filter_upwards [hlawX _ hfinal, hfXne] with x h1 h2
            exact h1 h2
