-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SpinBound.key_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:32:12.351133+00:00
-- url     : https://prove2.me/submissions/646e9c90-5f67-476f-a0a4-2bcf29a550c0

import Mathlib
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
import Definitions.hex_5a.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignAntisymmetric
import Definitions.hex_50.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestTermLemmaReal
import Theorems.hex_d2.hex_72.Thm_GlobalTheory_CompanionTheory_SpinBound_step_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SpinBound
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (dot)
open GlobalTheory.CompanionTheory.RealMult.Short
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SpinBound
theorem _root_.solution (p : Fin n → ℕ) (hinj : Function.Injective p)
    (hs : ∀ a b : Fin n, (b : ℕ) = a + 1 → p a ≤ p b + 1) :
    ∀ (d : ℕ) (a c : Fin n), (c : ℕ) = a + d + 1 → p c < p a → (a : ℕ) + p a = c + p c := by
  intro d
  induction d with
  | zero =>
    intro a c h hlt
    have := hs a c (by omega)
    omega
  | succ d ih =>
    intro a c h hlt
    have hc := c.2
    have ha1 : (a : ℕ) + 1 < n := by omega
    have hc1 : (a : ℕ) + d + 1 < n := by omega
    set a' : Fin n := ⟨a + 1, ha1⟩ with ha'
    set c' : Fin n := ⟨a + d + 1, hc1⟩ with hc'
    have v1 : (a' : ℕ) = a + 1 := rfl
    have v2 : (c' : ℕ) = a + d + 1 := rfl
    have n1 : p a' ≠ p c := fun e => by
      have := congrArg Fin.val (hinj e)
      omega
    have n2 : p c' ≠ p a := fun e => by
      have := congrArg Fin.val (hinj e)
      omega
    have s1 := hs a a' v1
    have s2 := hs c' c (by omega)
    have i1 := ih a' c (by omega) (by omega)
    have i2 := ih a c' v2 (by omega)
    have m1 := step_mono p hs d a' c' (by omega)
    have m2 := step_mono p hs (d + 2) a c (by omega)
    omega
end GlobalTheory.CompanionTheory.SpinBound
