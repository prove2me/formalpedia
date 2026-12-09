-- Prove2me | solution 1 for PPSLattice.construction46_finite_coin_realization_with_positive_smudging
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:11:29.22743+00:00
-- url     : https://prove2.me/submissions/b712475a-5ac4-4eb0-b00b-bf1f959a893c

import Theorems.hex_a9.hex_35.Thm_PPSLattice_lweRegime_exists_valid_finite_params_with_positive_smudging
import Theorems.hex_b7.hex_1b.Thm_PPSLattice_FiniteCoins_totalFiniteConstruction46_properties
import Theorems.hex_97.hex_f2.Thm_PPSLattice_FiniteCoins_rawActualFiniteGames_negligible_gap
import Theorems.hex_a4.hex_c1.Thm_PPSLattice_FiniteCoins_rawCipherRecode_game_simulation
open QAlgorithms.Complexity
open PPSLattice PPSLattice.FiniteCoins
set_option autoImplicit false

theorem solution
    (ε : ℝ) (q χ : ℕ → ℕ) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hreg : LWERegime ε q χ) (hLWE : LWEHard q χ)
    (H : HomEval) (c : ℕ) (hHe : H.Efficient) (hH : H.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hK : FigCompilerValid K sC)
    (F : SEPRF) (hFe : F.Efficient) (hF : F.IsSEPRF)
    (G : Garb) (hGe : G.Efficient) (hG : G.IsBlindGarb) :
    ∃ (P : Params) (E : PPS), P.Valid c ∧ LWEHardFor P ∧
      (∀ k : ℕ, ∃ lam0 : ℕ, ∀ lam ≥ lam0, ∀ N ≥ 1,
        (lam : ℝ)^k * P.chi lam N * (max 1 (Nat.clog 2 N) : ℕ) * Real.sqrt (P.m lam N) *
          (P.m lam N : ℝ)^(c*(dmax N+1)) ≤ P.chit lam N) ∧
      E.Efficient ∧ E.Correct ∧ E.FullyCompact ∧ E.PkUniform ∧
      ∀ (payload : Bool) (A : RestrictedDec.Adversary), A.Valid →
        ∃ B : RestrictedDec.Adversary, B.Valid ∧
          NoisyOWMPC.Negligible (fun lam ↦
            |((ppsGame payload E A lam) true).toReal -
              ((ppsGame payload (construction46 P K sC H F G) B lam) true).toReal|) := by
  obtain ⟨P,hP,hPLWE,hSmudge,hMargin⟩ :=
    lweRegime_exists_valid_finite_params_with_positive_smudging ε q χ hε hreg hLWE c
  have hGuard (lam N : ℕ) (_ : 1 ≤ lam) (hN : 1 ≤ N) :
      4*P.B lam N+3 < P.q lam N := (hMargin lam N hN).2
  have hBudget (lam N : ℕ) (_ : 1 ≤ lam) (hN : 1 ≤ N) :
      smudgeRadius (P.m lam N) (P.chit lam N) +
        (Nat.clog 2 N*P.m lam N)*P.m lam N*(2*(P.chi lam N)^2+lam) *
          (P.m lam N)^(c*(dmax N+1)) ≤ P.B lam N := (hMargin lam N hN).1
  let E := rawCipherRecode (totalFiniteConstruction46 P K sC H F G)
  obtain ⟨hEff,hCorr,hCompact,hUniform⟩ :=
    totalFiniteConstruction46_properties P c hP K sC hK H hHe hH F hFe hF G hGe hG hGuard hBudget
  refine ⟨P,E,hP,hPLWE,hSmudge,hEff,hCorr,hCompact,hUniform,?_⟩
  intro payload A hA
  obtain ⟨B,hB,hSim⟩ := rawCipherRecode_game_simulation (construction46 P K sC H F G) A hA
  refine ⟨B,hB,?_⟩
  have hGap := rawActualFiniteGames_negligible_gap P c hP K sC H F G A hGuard payload
  simpa only [E, hSim payload] using hGap
