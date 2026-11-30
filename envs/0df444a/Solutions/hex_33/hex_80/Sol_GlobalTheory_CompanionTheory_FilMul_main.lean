-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FilMul.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:09:32.580487+00:00
-- url     : https://prove2.me/submissions/b77a5442-3481-4490-b77d-3b761261402a

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_f8.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicative
import Theorems.hex_78.hex_08.Thm_GlobalTheory_CompanionTheory_FilMul_factorial_mul_divided_power_xi
import Theorems.hex_65.hex_92.Thm_GlobalTheory_CompanionTheory_FilMul_divided_power_xi_mul
import Theorems.hex_4a.hex_9e.Thm_GlobalTheory_CompanionTheory_FilMul_Fil0_zero
import Theorems.hex_4d.hex_23.Thm_GlobalTheory_CompanionTheory_FilMul_Fil0_mul_le
import Theorems.hex_7c.hex_ae.Thm_GlobalTheory_CompanionTheory_FilMul_Fil_eq_map
import Theorems.hex_c7.hex_bd.Thm_GlobalTheory_CompanionTheory_FilMul_PFil_eq_map
import Theorems.hex_79.hex_9d.Thm_GlobalTheory_CompanionTheory_FilMul_Fil_zero
import Theorems.hex_fa.hex_4e.Thm_GlobalTheory_CompanionTheory_FilMul_Fil_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FilMul
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
namespace GlobalTheory.CompanionTheory.FilMul
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l), A.Fil0 0 = ⊤ ∧
    (∀ i j, A.dxi0 i * A.dxi0 j = ((i + j).choose i : A.Acr0) * A.dxi0 (i + j)) ∧
    (∀ k, (k.factorial : A.Acr0) * A.dxi0 k = algebraMap A.W A.Acr0 A.xi ^ k) ∧
    (∀ r s, A.Fil0 r * A.Fil0 s ≤ A.Fil0 (r + s)) ∧
    (∀ n r, A.Fil n r = (A.Fil0 r).map (A.mkAcr n)) ∧
    (∀ n, A.PFil n = A.PFil0.map (A.mkAcr n)) ∧
    (∀ n, A.Fil n 0 = ⊤) ∧ ∀ n r s, A.Fil n r * A.Fil n s ≤ A.Fil n (r + s) :=
  fun A => ⟨Fil0_zero A, divided_power_xi_mul A, factorial_mul_divided_power_xi A, Fil0_mul_le A, Fil_eq_map A,
    PFil_eq_map A, Fil_zero A, Fil_mul_le A⟩
end GlobalTheory.CompanionTheory.FilMul
