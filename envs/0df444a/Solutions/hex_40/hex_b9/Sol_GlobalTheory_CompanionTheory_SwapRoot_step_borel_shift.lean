-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapRoot.step_borel_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:25:02.332853+00:00
-- url     : https://prove2.me/submissions/a2fbb074-409b-4346-9047-d834cacca291

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_94.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryBorelSplitting
import Definitions.hex_9e.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdmissibleLinearFunctionalStatement
import Definitions.hex_fb.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnitaryRootMapStatement
import Definitions.hex_7f.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionRootBorelDecompStatement
import Definitions.hex_f1.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionMemMaximalCompactStatement
import Definitions.hex_14.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootMapMemCompactOfIntegralStatement
import Definitions.hex_6c.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootUnipotentShiftStatement
import Definitions.hex_0d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootDiagonalConjStatement
import Definitions.hex_09.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitarySwapReduction
import Theorems.hex_14.hex_07.Thm_GlobalTheory_CompanionTheory_SwapRoot_step_unip_shift
import Theorems.hex_a6.hex_98.Thm_GlobalTheory_CompanionTheory_SwapRoot_step_torus_shift
import Theorems.hex_85.hex_b9.Thm_GlobalTheory_CompanionTheory_BorelSplit_borelSplitU
import Theorems.hex_fb.hex_be.Thm_GlobalTheory_CompanionTheory_SwapRoot_borel_mul
import Theorems.hex_c0.hex_58.Thm_GlobalTheory_CompanionTheory_SwapRoot_chi_borel_mul
import Theorems.hex_1c.hex_aa.Thm_GlobalTheory_CompanionTheory_SwapRoot_chi_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ} {ϖ : L} {σ : L →+* L} {q : ℕ}
namespace GlobalTheory.CompanionTheory.SwapRoot
theorem _root_.solution (hU : IsUnramInv ϖ σ q) (a : ℕ) (h : 2 * (a + 2) ≤ n) (χ : Fin (n / 2) → ℂˣ) (i j : Fin (n / 2))
    (hi : i.val = a) (hj : j.val = a + 1) (b : GU σ n) (hb : IsBorelU b) :
    ∃ (c y : L) (C : ℂ), c ≠ 0 ∧
      (∀ x : L, ∃ b' : GU σ n, IsBorelU b' ∧ chiDeltaU q (fun k => (χ k : ℂ)) b' = C ∧
        sR σ hU.1 a h * uR σ hU.1 a h x * b = b' * (sR σ hU.1 a h * uR σ hU.1 a h (c * x + y))) ∧
      C * (q : ℂ) ^ (2 * ordL c) = chiDeltaU q (fun k => ((χ ∘ Equiv.swap i j) k : ℂ)) b := by
  have hq : (q : ℂ) ≠ 0 := by
    have := hU.2.2.2.2.2.1
    exact_mod_cast (show q ≠ 0 by omega)
  obtain ⟨t, v, ht, hv, rfl⟩ := GlobalTheory.CompanionTheory.BorelSplit.borelSplitU L σ n hU.1 b hb
  have hv' : IsUnipU v := ⟨fun p r hpr => hv.1 p r hpr, hv.2⟩
  obtain ⟨y, hy⟩ := step_unip_shift hU.1 a h v hv'
  obtain ⟨c, hc, t', ht', h1, h2⟩ := step_torus_shift hU a h χ i j hi hj t ht
  have ht2 : IsBorelU t := fun p r hpr => ht p r (ne_of_gt hpr)
  refine ⟨c, y, chiDeltaU q (fun k => (χ k : ℂ)) t', hc, fun x => ?_, ?_⟩
  · obtain ⟨b0, hb0, e⟩ := hy (c * x)
    refine ⟨t' * b0, borel_mul _ _ ht' hb0.1, ?_, ?_⟩
    · rw [chi_borel_mul hq χ _ _ ht' hb0.1, chi_unip _ _ hb0, mul_one]
    · rw [← mul_assoc, h1 x, mul_assoc, mul_assoc, ← mul_assoc _ _ v, e, mul_assoc]
  · rw [h2, chi_borel_mul hq (χ ∘ Equiv.swap i j) t v ht2 hv'.1, chi_unip _ v hv', mul_one]
end GlobalTheory.CompanionTheory.SwapRoot
