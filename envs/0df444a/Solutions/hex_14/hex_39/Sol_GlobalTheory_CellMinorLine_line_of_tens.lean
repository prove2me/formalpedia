-- Prove2me | solution 1 for GlobalTheory.CellMinorLine.line_of_tens
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:48:21.011693+00:00
-- url     : https://prove2.me/submissions/e7cbae35-c85b-486a-9c7d-b9a76a56f6c8

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_c5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimate
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupBesselGrowth
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsCoordLeOfLOneNormLe
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_0d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionInjectiveParameters
import Definitions.hex_7f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PieriTensorDecomposition
import Definitions.hex_f1.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepExteriorPowerStandardRep
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LenEqOfUnitriangular
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_9c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureAeMemAndMeasurableBesselModel
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPeriodPositivityStatement
import Definitions.hex_aa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBessel
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockProjectionBesselStatement
import Definitions.hex_15.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRepStatement
import Definitions.hex_5c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMapPairingBoundStatement
import Definitions.hex_5a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacter
import Definitions.hex_40.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusCommutesWithUnipotentStatement
import Definitions.hex_4b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHypsStatement
import Definitions.hex_2a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeProportional
import Definitions.hex_10.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DegreeNearParameterBoundStatement
import Definitions.hex_7d.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeSizeConsequencesOfWordIndependentHyps
import Definitions.hex_51.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassBoundLowTypesAltBis
import Definitions.hex_bc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairingEqLeadingMinor
import Definitions.hex_54.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagWedgeFixedAndLengthEqProdDistancesStatement
import Definitions.hex_68.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstNormAddSubsetIndicatorLe
import Theorems.hex_05.hex_ef.Thm_GlobalTheory_CellMinorLine_amp_eq
import Theorems.hex_e8.hex_c4.Thm_GlobalTheory_CellMinorLine_deg_eq
import Theorems.hex_2f.hex_cf.Thm_GlobalTheory_CellMinorLine_ne_zero_of_low
import Theorems.hex_aa.hex_8c.Thm_GlobalTheory_CellMinorLine_rpow_ratio
import Theorems.hex_1c.hex_b0.Thm_GlobalTheory_DegreeTie_deg_eq_mul_fdegH
import Theorems.hex_7d.hex_78.Thm_GlobalTheory_PrincipalMinorExterior_pairing_eq_leading_minor
import Theorems.hex_d8.hex_79.Thm_GlobalTheory_T_amplitudes_relevant_cell_monomial_rep
import Theorems.hex_7a.hex_2c.Thm_GlobalTheory_T_block_projection_bessel
import Theorems.hex_2a.hex_1f.Thm_GlobalTheory_T_flagWedge_fixed_and_length_eq_prod_distances
import Theorems.hex_63.hex_09.Thm_GlobalTheory_WedgeFRep_isFRep_cmp
import Theorems.hex_74.hex_d8.Thm_GlobalTheory_exists_isLowUnitH_of_isDSHpk
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellMinorLine
open GlobalTheory.BesselMove
variable {k r q0 : ℕ}
set_option maxHeartbeats 1000000
theorem solution (hH : Hyps) (hKF : AmpKF) (hCC : CellConv) (D : D7) {τ w w' θ} {W : LocW D.R.k D.R.rS}
    [CompleteSpace W.Wp] [CompleteSpace W.Wq] (hcd : cdScaleTie D)
    (hθ : 0 < θ) (hka : 0 < D.host.ka / gg D) (hT : 0 < Tr D w) (hT' : 0 < Tr D w') (hW : GoodW D τ w w' θ W)
    {lam : Fin (2 * D.R.rS + D.R.k + 1) → ℝ} {A₀ : LocS W} (hA₀ : GoodS D lam A₀) {l : ℕ} (hl : l ≤ D.R.rS + 1)
    {lamI : Sub (2 * D.R.rS + D.R.k + 1) l → Fin (2 * D.R.rS + D.R.k + 1) → ℝ}
    {AI : Sub (2 * D.R.rS + D.R.k + 1) l → LocS W} {gd : Sub (2 * D.R.rS + D.R.k + 1) l → Prop}
    (hAI : ∀ I, gd I → GoodS D (lamI I) (AI I)) {h : ℝ} {R : Rep D.R.k D.R.rS} (hR : R = ⟨A₀.H, A₀.σ⟩)
    {RI : Sub (2 * D.R.rS + D.R.k + 1) l → Rep D.R.k D.R.rS} (hRI : ∀ I, gd I → RI I = ⟨(AI I).H, (AI I).σ⟩)
    (hDS : R.IsDS (epsSH D.R) lam) (hg : GapAtLeast (epsSH D.R) lam h)
    (hDI : ∀ I, (RI I).IsDS (epsSH D.R) (lamI I) ∧ GapAtLeast (epsSH D.R) (lamI I) h)
    (hok : Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS h) (hgc : GapCell D.R.k D.R.rS h) {io pr ep}
    (hTH : TensH (cmp l) (cmp l (Hpk D.R.k D.R.rS)) R RI io pr ep)
    {B : R.H → W.Wp} {B' : R.H → W.Wq} {BI : ∀ I, (RI I).H → W.Wp} {BI' : ∀ I, (RI I).H → W.Wq}
    (b1 : PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) W.z (psiS D W.z) R.σ W.π B)
    (b2 : PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) W.z' (psiS D W.z') R.σ W.π' B')
    (e1 : ∀ x ∈ R.sm, ∀ v ∈ R.TK, Formalism.FourierDecayAlt.ThreeDimData.be W.z
      ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) W.π R.σ W.μW W.μN x v =
        (innerSL ℂ (B v)).smulRight (B x))
    (e2 : ∀ x ∈ R.sm, ∀ v ∈ R.TK, Formalism.FourierDecayAlt.ThreeDimData.be W.z'
      ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) W.π' R.σ W.μW' W.μN x v =
        (innerSL ℂ (B' v)).smulRight (B' x))
    (bI1 : ∀ I, PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) W.z (psiS D W.z) (RI I).σ W.π (BI I))
    (bI2 : ∀ I, PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) W.z' (psiS D W.z') (RI I).σ W.π' (BI' I))
    (eI1 : ∀ I, ∀ x ∈ (RI I).sm, ∀ v ∈ (RI I).TK, Formalism.FourierDecayAlt.ThreeDimData.be W.z
      ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) W.π (RI I).σ W.μW W.μN x v =
        (innerSL ℂ (BI I v)).smulRight (BI I x))
    (eI2 : ∀ I, ∀ x ∈ (RI I).sm, ∀ v ∈ (RI I).TK, Formalism.FourierDecayAlt.ThreeDimData.be W.z'
      ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) W.π' (RI I).σ W.μW' W.μN x v =
        (innerSL ℂ (BI' I v)).smulRight (BI' I x))
    {κ₀ κ₁ : Sub (2 * D.R.rS + D.R.k + 1) l → ℂ}
    (hκ : ∀ I, ∀ v ∈ R.sm,
      BI I (∑ c, pr I c (tm R (wedge fun a : Fin l => fvec D.R.k D.R.rS W.z (Fin.castLE hl a)) v c)) = κ₀ I • B v ∧
      BI' I (∑ c, pr I c (tm R (wedge fun a : Fin l => fvec D.R.k D.R.rS W.z' (Fin.castLE hl a)) v c)) = κ₁ I • B' v)
    (hz : ∀ I, ¬ gd I → κ₀ I = 0 ∨ κ₁ I = 0) {d : ℝ} {dI : Sub (2 * D.R.rS + D.R.k + 1) l → ℝ} (hd0 : 0 < d)
    (hdI0 : ∀ I, 0 < dI I) (hd : ∀ v : R.H, v ≠ 0 → PI.BesselPeriodGGP.fdegH W.μG R.σ v = d)
    (hdI : ∀ I, ∀ v : (RI I).H, v ≠ 0 → PI.BesselPeriodGGP.fdegH W.μG (RI I).σ v = dI I) :
    ∃ a : Sub (2 * D.R.rS + D.R.k + 1) l → ℂ, (∀ I, ¬ gd I → a I = 0) ∧
      (∀ I, ‖a I‖ ≤ Real.sqrt (d / dI I) * (‖κ₀ I‖ * ‖κ₁ I‖)) ∧
      ∀ μsec (K : ℝ), 0 < K → MMv D w w' A₀ μsec = ENNReal.ofReal (K / A₀.deg) →
        (∀ I, gd I → MMv D w w' (AI I) μsec = ENNReal.ofReal (K / (AI I).deg)) →
        ∀ γ p, RelPt D W.z W.z' γ p → ∀ θ' : ℝ, 0 < θ' → ∀ νR, RMeas D W γ θ' νR →
          DminN W.z W.z' γ l • jhUnit D w w' A₀ μsec νR γ = ∑ I, a I • jhUnit D w w' (AI I) μsec νR γ := by
  classical
  obtain ⟨n1, n2, w0, η, hw0, hη, hJ⟩ := amp_eq hH D hR hθ hka hT hT' hW hA₀ hg hok b1 b2 e1 e2
  have hN : 0 < Real.sqrt ((Module.finrank ℂ W.Wp : ℝ) * (Module.finrank ℂ W.Wq : ℝ)) := by
    obtain ⟨v, -, hv⟩ := n1
    obtain ⟨v', -, hv'⟩ := n2
    haveI := nontrivial_of_ne _ _ hv
    haveI := nontrivial_of_ne _ _ hv'
    have a1 : 0 < Module.finrank ℂ W.Wp := Module.finrank_pos
    have a2 : 0 < Module.finrank ℂ W.Wq := Module.finrank_pos
    positivity
  have hI : ∀ I, ∃ (wI : (RI I).H) (ηI : ℂ), PI.UpqRep.IsLowUnitH D.R.k D.R.rS (epsSH D.R) (lamI I) (RI I).σ wI ∧
      (gd I → ‖ηI‖ = dI I * Real.sqrt ((Module.finrank ℂ W.Wp : ℝ) * (Module.finrank ℂ W.Wq : ℝ)) ∧
      ∀ (ν : Measure (Mt D.R.k D.R.rS)) (γ : MatKR D.R.k D.R.rS), γ ∈ UH (Hpk D.R.k D.R.rS) →
        ν {x | Matrix.of x ∉ UH (Hpk D.R.k D.R.rS)} = 0 →
          (AI I).J ν γ = ηI • amp (RI I) (BI I) (BI' I) wI ν γ) := by
    intro I
    by_cases hI : gd I
    · obtain ⟨-, -, wI, ηI, h1, h2, h3⟩ :=
        amp_eq hH D (hRI I hI) hθ hka hT hT' hW (hAI I hI) (hDI I).2 hok (bI1 I) (bI2 I) (eI1 I) (eI2 I)
      exact ⟨wI, ηI, h1, fun _ => ⟨by rw [h2, hdI I _ (ne_zero_of_low h1)], h3⟩⟩
    · obtain ⟨wI, -, h1⟩ := GlobalTheory.exists_isLowUnitH_of_isDSHpk (hDI I).1.2
      exact ⟨wI, 0, h1, fun h' => absurd h' hI⟩
  choose wI ηI hwI hηI using hI
  rw [hd _ (ne_zero_of_low hw0)] at hη
  obtain ⟨c, hc, hdeg⟩ := GlobalTheory.DegreeTie.deg_eq_mul_fdegH hH D τ w w' θ W hcd hW
  have hη0 : ∀ I, gd I → ηI I ≠ 0 := fun I hI => by
    rw [← norm_pos_iff, (hηI I hI).1]
    exact mul_pos (hdI0 I) hN
  refine ⟨fun I => if gd I then (Real.sqrt (d / dI I) : ℂ) * (η / d * ((ep I : ℂ) * κ₁ I * star (κ₀ I) * dI I) / ηI I)
    else 0, fun I hI => if_neg hI, fun I => ?_, ?_⟩
  · by_cases hI : gd I
    · have he : ‖(ep I : ℂ)‖ = 1 := by rcases hTH.ep_sq I with h | h <;> simp [h]
      have := hdI0 I
      simp only [if_pos hI, norm_mul, norm_div, he, norm_star, hη, (hηI I hI).1, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hd0, abs_of_pos this, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine le_of_eq ?_
      field_simp
    · simp only [if_neg hI, norm_zero]
      positivity
  intro μsec K hK hM hMI γ p hγ θ' hθ' νR hν
  obtain ⟨g₀, μR, ν₀, ν, s, hcell, hν₀, hD, hs⟩ :=
    GlobalTheory.T.amplitudes_relevant_cell_monomial_rep D τ w w' θ W hW lam A₀ hA₀ hT hT' hθ hka γ p hγ θ' hθ' νR hν
  have hμ : W.μN = (toBessel D τ w w' θ W lam A₀ hW hA₀ hT hT').μN := hW.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hμ] at e1 e2 eI1 eI2
  have hc0 : ((2 * D.host.ka / ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, mul_div_assoc]
    exact (mul_pos two_pos hka).ne'
  have key := GlobalTheory.T.block_projection_bessel hH hKF hCC D.R.k D.R.rS _ _ (cmp l) (cmp l (Hpk D.R.k D.R.rS)) l
    (toBessel D τ w w' θ W lam A₀ hW hA₀ hT hT') R RI io pr ep lam lamI h W.μG _ _ B B' BI BI' w0 wI κ₀ κ₁
    hDS hg hDI hok hgc hc0 ENNReal.ofReal_ne_top hW.2.2.2.2.2.2.1 (GlobalTheory.WedgeFRep.isFRep_cmp _ _ l) hTH
    (GlobalTheory.T.flagWedge_fixed_and_length_eq_prod_distances _ _ l hl W.z hW.2.2.1).1 (GlobalTheory.T.flagWedge_fixed_and_length_eq_prod_distances _ _ l hl W.z' hW.2.2.2.1).1 e1 e2
    (fun I => ⟨eI1 I, eI2 I⟩) n1 n2 hw0 hwI hκ g₀ μR ν₀ ν hcell
  rw [GlobalTheory.PrincipalMinorExterior.pairing_eq_leading_minor, hd _ (ne_zero_of_low hw0)] at key
  have hDm : DminN W.z W.z' g₀ l =
      ((Zhat D.R.k D.R.rS W.z W.z' g₀).submatrix (Fin.castLE hl) (Fin.castLE hl)).det := by
    rw [DminN, dif_pos (by omega)]; rfl
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd0.ne'
  rw [hD, jhUnit, hs _ _ hA₀, hJ _ _ hcell.1 hν₀, hM, deg_eq hR (hdeg _ _ hA₀) hd (ne_zero_of_low hw0)]
  set M : ℂ := (((ENNReal.ofReal (K / (c * d))).toReal ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) with hMd
  have e : DminN W.z W.z' g₀ l • M • s • η • amp R B B' w0 ν₀ g₀ =
      (M * s * η / d) • (DminN W.z W.z' g₀ l * (d : ℂ)) • amp R B B' w0 ν₀ g₀ := by
    simp only [smul_smul]
    congr 1
    field_simp
  have key' : (DminN W.z W.z' g₀ l * (d : ℂ)) • amp R B B' w0 ν₀ g₀ =
      ∑ I, ((ep I : ℂ) * κ₁ I * star (κ₀ I) * (PI.BesselPeriodGGP.fdegH W.μG (RI I).σ (wI I) : ℂ)) •
        amp (RI I) (BI I) (BI' I) (wI I) ν₀ g₀ := by
    rw [hDm]; exact key
  rw [e, key', Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hdI I _ (ne_zero_of_low (hwI I))]
  beta_reduce
  by_cases hI : gd I
  · rw [if_pos hI, jhUnit, hs _ _ (hAI I hI), (hηI I hI).2 _ _ hcell.1 hν₀, hMI I hI,
      deg_eq (hRI I hI) (hdeg _ _ (hAI I hI)) (hdI I) (ne_zero_of_low (hwI I)), hMd,
      rpow_ratio hK hc hd0 (hdI0 I)]
    simp only [smul_smul]
    congr 1
    have := hη0 I hI
    push_cast
    field_simp
  · rw [if_neg hI]
    rcases hz I hI with h0 | h0 <;> simp only [h0, mul_zero, zero_mul, star_zero, zero_smul, smul_zero]
