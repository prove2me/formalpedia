-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_DegPairingProof_arith__a18bff539abe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:03.162226+00:00
-- url     : https://prove2.me/submissions/3dfc0149-7ce1-440a-b3e7-5bd76857cb82

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_3b.hex_01.Thm_GlobalTheory_CompanionTheory_DegPairingProof_arith_big

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DegPairingProof
theorem _root_.solution (n K S₁ S₂ t T : ℝ) (hn : 0 ≤ n) (hK : 0 ≤ K) (h₁ : 0 ≤ S₁) (h₂ : 0 ≤ S₂) (e : T = 2 * t)
    (u₁ : T ≤ n * (K + S₁)) (u₂ : -T ≤ n * (K + S₂)) : |-t| ≤ n * (K + 1) * (1 + (S₁ + S₂)) := by
  have a := arith_big n K (S₁ + S₂) hn hK (add_nonneg h₁ h₂)
  have c₁ : n * (K + S₁) ≤ n * (K + (S₁ + S₂)) := mul_le_mul_of_nonneg_left (by linarith) hn
  have c₂ : n * (K + S₂) ≤ n * (K + (S₁ + S₂)) := mul_le_mul_of_nonneg_left (by linarith) hn
  have p : 0 ≤ n * (K + (S₁ + S₂)) := mul_nonneg hn (by linarith)
  rw [abs_neg, abs_le]
  constructor <;> linarith
end GlobalTheory.CompanionTheory.DegPairingProof
