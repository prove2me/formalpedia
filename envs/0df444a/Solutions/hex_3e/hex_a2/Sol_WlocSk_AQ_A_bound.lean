-- Prove2me | solution 1 for WlocSk.AQ.A_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:30:05.626477+00:00
-- url     : https://prove2.me/submissions/4707db2a-9703-4d11-8476-43cd9aeef5a1

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_aa.hex_ae.Thm_WlocSk_AQ_ae_fst
import Theorems.hex_b8.hex_ef.Thm_WlocSk_AQ_ae_snd
import Theorems.hex_2b.hex_11.Thm_WlocSk_AQ_bInt_enorm
import Theorems.hex_eb.hex_8c.Thm_WlocSk_AQ_facts
import Theorems.hex_7a.hex_6b.Thm_Formalism_FourierDecayAlt_P_B2x2_ae_fst
import Theorems.hex_c1.hex_22.Thm_Formalism_FourierDecayAlt_P_B2x2_ae_snd
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_24.hex_71.Thm_WlocSk_AE_ae_fst
import Theorems.hex_b6.hex_d6.Thm_WlocSk_AE_ae_snd
import Theorems.hex_ef.hex_df.Thm_WlocSk_Grp_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
open WlocSk
open WlocSk.AQ
variable {k r : ℕ}
attribute [local instance] WlocSk.AQ.instAlgCLM
attribute [local instance] WlocSk.AQ.instModCLM
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
  {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
  {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}
namespace WlocSk.AQ
theorem _root_.solution (hSG : SGrp) (hPU : PiUnit) (hSig : SigmaG) (hyp : Hyp k r z c u v b σ π w μG μS ν μW μN)
    (x₀ : Mat k r) (ξ : Vp) (x : Formalism.QuantumDeterminants.Mt k r) (hx : Matrix.of x ∈ Gr k r) (e q : ℝ)
    (hqle : ∀ s ∈ Formalism.QuantumDeterminants.Sset k r z, q ≤ opn (s * Matrix.of x) ^ e) :
    ‖Af z c σ π μW μN w x₀ ξ (Matrix.of x)‖ₑ * ENNReal.ofReal q ≤
      ‖ξ‖ₑ * ∫⁻ p, wcoef σ (σ x₀ w) w e (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j) ∂(μW.prod μN) := by
  obtain ⟨hσ, hWG, hNG, hWinv, hψ, hπ⟩ := facts hSG hPU hSig hyp
  obtain ⟨-, -, -, -, -, -, -, hW, hN, -⟩ := hyp
  have := hN.1
  have hWc := ae_fst (μN := μN) hW.2.2.1
  have hNc := ae_snd (μW := μW) hN.2.2.1
  show ‖∫ p, bInt z c σ π (σ x₀ w) ξ (σ (Matrix.of x) w) p ∂(μW.prod μN)‖ₑ * ENNReal.ofReal q ≤ _
  calc ‖∫ p, bInt z c σ π (σ x₀ w) ξ (σ (Matrix.of x) w) p ∂(μW.prod μN)‖ₑ * ENNReal.ofReal q
      ≤ (∫⁻ p, ‖bInt z c σ π (σ x₀ w) ξ (σ (Matrix.of x) w) p‖ₑ ∂(μW.prod μN)) * ENNReal.ofReal q := by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ p, ‖bInt z c σ π (σ x₀ w) ξ (σ (Matrix.of x) w) p‖ₑ * ENNReal.ofReal q ∂(μW.prod μN) :=
        (lintegral_mul_const' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ p, ‖ξ‖ₑ * wcoef σ (σ x₀ w) w e (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j)
        ∂(μW.prod μN) := by
        apply lintegral_mono_ae
        filter_upwards [hWc, hNc] with p h1 h2
        have hpG : Matrix.of p.1 * Matrix.of p.2 ∈ Gr k r := Grp.mul_mem (hWG h1) (hNG h2)
        rw [bInt_enorm hσ hx (σ x₀ w) w ξ p hpG (hψ _ h2) (hπ _ (hWinv _ h1) ξ)]
        have hyG : Matrix.of (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j) ∈ Gr k r :=
          Grp.mul_mem hpG hx
        unfold wcoef
        rw [Set.indicator_of_mem (show (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j) ∈
          {y : Formalism.QuantumDeterminants.Mt k r | Matrix.of y ∈ Gr k r} from hyG),
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_assoc]
        gcongr
        · exact le_rfl
        · exact hqle _ ⟨_, h1, _, h2, rfl⟩
    _ = ‖ξ‖ₑ * ∫⁻ p, wcoef σ (σ x₀ w) w e (fun i j => (Matrix.of (mulP p) * Matrix.of x) i j)
        ∂(μW.prod μN) := lintegral_const_mul' _ _ enorm_ne_top
end WlocSk.AQ
