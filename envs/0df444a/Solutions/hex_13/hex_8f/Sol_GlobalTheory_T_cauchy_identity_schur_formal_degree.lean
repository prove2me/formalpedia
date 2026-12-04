-- Prove2me | solution 1 for GlobalTheory.T.cauchy_identity_schur_formal_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:38:08.638897+00:00
-- url     : https://prove2.me/submissions/5a35f307-d675-463e-af2c-c338f9916fe6

import Mathlib
import Definitions.hex_ba.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CauchyIdentitySchurFormalDegree
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_d4.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CauchyIdentitySchurFormalDegreeStatement
import Theorems.hex_2d.hex_9e.Thm_GlobalTheory_JSW_CauchyGlue_cauchy_formal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {m n : ℕ} (hmn : m ≤ n) (α : Fin n → ℂ) (β : Fin m → ℂ) (d : ℕ),
    ∑ l ∈ GlobalTheory.JSW.antiParts m d, GlobalTheory.JSW.schurAt (GlobalTheory.JSW.padTo hmn l) α * GlobalTheory.JSW.schurAt l β =
      ∑ k ∈ Finset.Nat.antidiagonalTuple m d,
        ∏ j, MvPolynomial.eval₂ (Int.castRingHom ℂ) α (MvPolynomial.hsymm (Fin n) ℤ (k j)) * β j ^ (k j) := by
  first | exact @GlobalTheory.JSW.CauchyGlue.cauchy_formal | exact GlobalTheory.JSW.CauchyGlue.cauchy_formal | (intros; apply GlobalTheory.JSW.CauchyGlue.cauchy_formal <;> assumption)
end _root_.GlobalTheory.T
