-- Prove2me | solution 1 for PPSLattice.pps_construction46_security_of_hybrid_reductions
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:03:32.556835+00:00
-- url     : https://prove2.me/submissions/ae0ee2ed-5632-4c4d-afdc-c1d6c15e7c26

import Definitions.hex_99.hex_a1.Def_PPSLattice_ComputationalHybridEndpoints
import Definitions.hex_85.hex_b3.Def_PPSLattice_PPS_ModeInd
import Definitions.hex_b7.hex_31.Def_PPSLattice_PPS_PayloadHiding
import Theorems.hex_f1.hex_f9.Thm_PPSLattice_construction46_nonce_abort_negligible
import Theorems.hex_d1.hex_e4.Thm_PPSLattice_pps_key_challenge_endpoint_laws
import Theorems.hex_20.hex_e0.Thm_PPSLattice_pps_hybrid2_eq_hybrid3_of_valid
import Theorems.hex_a3.hex_ff.Thm_PPSLattice_pps_hybrid34_endpoint_laws
import Theorems.hex_83.hex_26.Thm_PPSLattice_pps_hybrid4_hybrid5_negligible
import Theorems.hex_ac.hex_23.Thm_PPSLattice_ppsHybrid56_lwe_coupling
import Theorems.hex_c3.hex_bc.Thm_PPSLattice_pps_hybrid6_hybrid7_negligible
import Theorems.hex_75.hex_86.Thm_PPSLattice_pps_hybrid7_hybrid8
import Theorems.hex_07.hex_df.Thm_PPSLattice_pps_hybrid8_hybrid9_negligible
import Theorems.hex_9e.hex_c3.Thm_PPSLattice_pps_hybrid9_eq_hybrid10_of_valid
import Theorems.hex_a6.hex_9f.Thm_PPSLattice_ppsGame_advantage_eq_half

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace PPSLattice

theorem negligible_of_three_bounds {f e₁ e₂ e₃ : ℕ → ℝ}
    (hf : ∀ lam, 0 ≤ f lam)
    (h₁ : NoisyOWMPC.Negligible e₁) (h₂ : NoisyOWMPC.Negligible e₂) (h₃ : NoisyOWMPC.Negligible e₃)
    (h : ∀ lam ≥ 1, f lam ≤ e₁ lam + e₂ lam + e₃ lam) : NoisyOWMPC.Negligible f := by
  refine ⟨hf,?_⟩
  intro c hc
  obtain ⟨s₁,hs₁⟩ := h₁.2 (c+1) (by linarith)
  obtain ⟨s₂,hs₂⟩ := h₂.2 (c+1) (by linarith)
  obtain ⟨s₃,hs₃⟩ := h₃.2 (c+1) (by linarith)
  refine ⟨max 3 (max (max s₁ s₂) s₃),?_⟩
  intro lam hLam
  have hlam : 3 ≤ lam := (le_max_left _ _).trans hLam
  have hl : (3 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hlp : (0 : ℝ) < lam := by linarith
  have hts := (le_max_right 3 _).trans hLam
  have hts12 := (le_max_left (max s₁ s₂) s₃).trans hts
  have a := hs₁ lam ((le_max_left _ _).trans hts12)
  have b := hs₂ lam ((le_max_right _ _).trans hts12)
  have d := hs₃ lam ((le_max_right _ _).trans hts)
  calc
    f lam ≤ e₁ lam + e₂ lam + e₃ lam := h lam (by omega)
    _ ≤ 3 * (lam : ℝ)^(-(c+1)) := by linarith
    _ ≤ (lam : ℝ) * (lam : ℝ)^(-(c+1)) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = (lam : ℝ)^(-c) := by
      conv_lhs => lhs; rw [← Real.rpow_one (lam : ℝ)]
      rw [← Real.rpow_add hlp]
      congr 1
      ring

private theorem ppsGame_negligible_of_guessGap (payload : Bool) (E : PPS)
    (A : RestrictedDec.Adversary)
    (h : NoisyOWMPC.Negligible fun lam =>
      |((ppsGuess payload E A lam true) true).toReal -
        ((ppsGuess payload E A lam false) true).toReal|) :
    NoisyOWMPC.Negligible fun lam => |((ppsGame payload E A lam) true).toReal - 1/2| := by
  refine ⟨fun _ => abs_nonneg _, ?_⟩
  intro c hc
  obtain ⟨threshold, hbound⟩ := h.2 c hc
  refine ⟨threshold, ?_⟩
  intro lam hlam
  change |((ppsGame payload E A lam) true).toReal - 1/2| ≤ (lam : ℝ) ^ (-c)
  rw [ppsGame_advantage_eq_half]
  exact (div_le_self (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans (hbound lam hlam)

/-- It suffices to compare fixed-challenge worlds to establish mode indistinguishability. -/
theorem modeInd_of_guessGap (E : PPS)
    (h : ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam =>
        |((ppsGuess false E A lam true) true).toReal -
          ((ppsGuess false E A lam false) true).toReal|) :
    E.ModeInd := by
  intro A hA
  exact ppsGame_negligible_of_guessGap false E A (h A hA)

/-- It suffices to compare fixed-challenge worlds to establish payload hiding. -/
theorem payloadHiding_of_guessGap (E : PPS)
    (h : ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam =>
        |((ppsGuess true E A lam true) true).toReal -
          ((ppsGuess true E A lam false) true).toReal|) :
    E.PayloadHiding := by
  intro A hA
  exact ppsGame_negligible_of_guessGap true E A (h A hA)

namespace HybridGap

theorem of_eq {f g : ℕ → PMF Bool} (h : ∀ lam ≥ 1, f lam = g lam) : HybridGap f g := by
  refine ⟨fun _ => abs_nonneg _,fun _ _ => ⟨1,?_⟩⟩
  intro lam hlam
  dsimp only
  rw [h lam hlam,sub_self,abs_zero]
  positivity

theorem symm {f g : ℕ → PMF Bool} (h : HybridGap f g) : HybridGap g f := by
  unfold HybridGap at *
  simpa only [abs_sub_comm ((g _) true).toReal] using h

theorem trans {f g h : ℕ → PMF Bool} (hf : HybridGap f g) (hh : HybridGap g h) : HybridGap f h := by
  have zeroNeg : NoisyOWMPC.Negligible (fun _ => 0) := ⟨fun _ => le_rfl,fun _ _ => ⟨0,fun _ _ => by positivity⟩⟩
  apply negligible_of_three_bounds (fun _ => abs_nonneg _) hf hh zeroNeg
  intro lam _
  rw [add_zero]
  exact abs_sub_le _ _ _

end HybridGap

/-- Complete composition of the published adaptive PPS hybrids. Only the
uniform reductions at the SEPRF, blind-garbling, and LWE transitions enter as
separate hypotheses. The statistical and exact transitions are proved here. -/
private theorem compositionProof
    (P : Params) (c : ℕ) (hP : P.Valid c) (hStrong : P.StrongSmudge c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Valid c) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (hSEPRF : ∀ (payload secret : Bool) (A : RestrictedDec.Adversary), A.Valid →
      HybridGap (fun lam => ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam true))
        (fun lam => ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam false)))
    (hGarb : ∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
      HybridGap (ppsHybrid34 P K sC H F G payload false A) (ppsHybrid34 P K sC H F G payload true A))
    (hLWE : ∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
      HybridGap (fun lam => ppsHybrid56LWE P K sC H F G payload A lam true)
        (fun lam => ppsHybrid56LWE P K sC H F G payload A lam false)) :
    (construction46 P K sC H F G).ModeInd ∧ (construction46 P K sC H F G).PayloadHiding := by
  have bound (payload : Bool) (A : RestrictedDec.Adversary) (hA : A.Valid) :
      HybridGap (fun lam => ppsGuess payload (construction46 P K sC H F G) A lam true)
        (fun lam => ppsGuess payload (construction46 P K sC H F G) A lam false) := by
    let E := construction46 P K sC H F G
    let g0 (lam : ℕ) := ppsGuess payload E A lam true
    let g1 (lam : ℕ) := ppsGuessAbortNonce payload E A lam true
    let g2 (lam : ℕ) := ppsHybrid23 P K sC H F G payload false A lam
    let g3 (lam : ℕ) := ppsHybrid23 P K sC H F G payload true A lam
    let g4 (lam : ℕ) := ppsHybrid45 P K sC H F G payload false A lam
    let g5 (lam : ℕ) := ppsHybrid45 P K sC H F G payload true A lam
    let g6 (lam : ℕ) := ppsHybridUniformVector P K sC H F G payload A lam
      (fun N => iidVec (tgLaw (P.q lam N) (P.B lam N)) lam)
    let g7 (lam : ℕ) := ppsHybridUniformVector P K sC H F G payload A lam
      (fun N => iidVec (uniformZq (P.q lam N)) lam)
    let g8 (lam : ℕ) := ppsMiddleHybrid P K sC H F G payload A lam (fun N _ _ _ _ => ppsUniformFourBlocks P lam N)
    let g9 (lam : ℕ) := ppsHybrid910 P K sC H F G payload false A lam
    let g10 (lam : ℕ) := ppsHybrid910 P K sC H F G payload true A lam
    let g11 (lam : ℕ) := ppsGuessAbortNonce payload E A lam false
    let g12 (lam : ℕ) := ppsGuess payload E A lam false
    have h01 : HybridGap g0 g1 := construction46_nonce_abort_negligible P K sC H F G payload A true
    have h1 (lam : ℕ) : g1 lam = ppsKeyChallengeGame P K sC H F G payload true A lam (replayKeys F lam false) :=
      ((pps_key_challenge_endpoint_laws P K sC H F G payload A lam).1 true).symm
    have h2 (lam : ℕ) : ppsKeyChallengeGame P K sC H F G payload true A lam (replayKeys F lam true) = g2 lam :=
      (pps_key_challenge_endpoint_laws P K sC H F G payload A lam).2.1
    have h12 : HybridGap g1 g2 := (HybridGap.of_eq fun lam _ => h1 lam).trans
      ((hSEPRF payload true A hA).symm.trans (HybridGap.of_eq fun lam _ => h2 lam))
    have h23 : HybridGap g2 g3 := HybridGap.of_eq
      (fun lam hlam => pps_hybrid2_eq_hybrid3_of_valid P c hP K sC hK H F hF G hG payload A lam hlam)
    have h34 : HybridGap g3 g4 := (HybridGap.of_eq fun lam _ =>
      (pps_hybrid34_endpoint_laws P c hP K sC hK H F G payload A lam).1.symm).trans
      ((hGarb payload A hA).trans (HybridGap.of_eq fun lam _ =>
        (pps_hybrid34_endpoint_laws P c hP K sC hK H F G payload A lam).2))
    have h45 : HybridGap g4 g5 := pps_hybrid4_hybrid5_negligible P c hP hStrong K sC H hH F G payload A
    have h56 : HybridGap g5 g6 := (HybridGap.of_eq fun lam _ =>
      (ppsHybrid56_lwe_coupling P K sC H F G payload A lam true (fun N hN => (hP.1 lam N hN).1.pos)).symm).trans
      ((hLWE payload A hA).trans (HybridGap.of_eq fun lam _ =>
        ppsHybrid56_lwe_coupling P K sC H F G payload A lam false (fun N hN => (hP.1 lam N hN).1.pos)))
    have h67 : HybridGap g6 g7 := pps_hybrid6_hybrid7_negligible P c hP K sC H F G payload A
    have h78 : HybridGap g7 g8 := by
      obtain ⟨hM,hP'⟩ := pps_hybrid7_hybrid8 P c hP K sC H F G A
      cases payload
      · exact HybridGap.of_eq (fun lam _ => hM lam)
      · exact hP'
    have h89 : HybridGap g8 g9 := pps_hybrid8_hybrid9_negligible P c hP K sC hK H F G hG payload A
    have h910 : HybridGap g9 g10 := HybridGap.of_eq
      (fun lam hlam => pps_hybrid9_eq_hybrid10_of_valid P c hP K sC hK H F hF G hG payload A lam hlam)
    have h10 (lam : ℕ) : g10 lam = ppsKeyChallengeGame P K sC H F G payload false A lam (replayKeys F lam true) :=
      ((pps_key_challenge_endpoint_laws P K sC H F G payload A lam).2.2).symm
    have h11 (lam : ℕ) : ppsKeyChallengeGame P K sC H F G payload false A lam (replayKeys F lam false) = g11 lam :=
      (pps_key_challenge_endpoint_laws P K sC H F G payload A lam).1 false
    have h1011 : HybridGap g10 g11 := (HybridGap.of_eq fun lam _ => h10 lam).trans
      ((hSEPRF payload false A hA).trans (HybridGap.of_eq fun lam _ => h11 lam))
    have h1112 : HybridGap g11 g12 := (show HybridGap g12 g11 from
      construction46_nonce_abort_negligible P K sC H F G payload A false).symm
    exact h01.trans (h12.trans (h23.trans (h34.trans (h45.trans (h56.trans
      (h67.trans (h78.trans (h89.trans (h910.trans (h1011.trans h1112))))))))))
  exact ⟨modeInd_of_guessGap _ (bound false), payloadHiding_of_guessGap _ (bound true)⟩

end PPSLattice

open PPSLattice

theorem solution
    (P : Params) (c : ℕ) (hP : P.Valid c) (hStrong : P.StrongSmudge c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Valid c) (F : SEPRF) (hF : F.IsSEPRF) (G : Garb) (hG : G.IsBlindGarb)
    (hSEPRF : ∀ (payload secret : Bool) (A : RestrictedDec.Adversary), A.Valid →
      HybridGap (fun lam => ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam true))
        (fun lam => ppsKeyChallengeGame P K sC H F G payload secret A lam (replayKeys F lam false)))
    (hGarb : ∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
      HybridGap (ppsHybrid34 P K sC H F G payload false A) (ppsHybrid34 P K sC H F G payload true A))
    (hLWE : ∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
      HybridGap (fun lam => ppsHybrid56LWE P K sC H F G payload A lam true)
        (fun lam => ppsHybrid56LWE P K sC H F G payload A lam false)) :
    (construction46 P K sC H F G).ModeInd ∧ (construction46 P K sC H F G).PayloadHiding :=
  PPSLattice.compositionProof P c hP hStrong K sC hK H hH F hF G hG hSEPRF hGarb hLWE

#print axioms solution
