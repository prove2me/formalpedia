-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibPhi.main_twisted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:13:16.918911+00:00
-- url     : https://prove2.me/submissions/2f4af4c4-5d8f-429b-b871-424e8a9cf439

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_08.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapIntertwinesRestrictionStatement
import Definitions.hex_19.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetKernelSpanTwistedCharacterStatement
import Definitions.hex_c3.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapInducedSurjectiveIntertwinerStatement
import Definitions.hex_b0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentLeParabolicStatement
import Definitions.hex_df.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjUnipotentCharacterCompatStatement
import Definitions.hex_5c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipotentLiftParabolicProjStatement
import Definitions.hex_5e.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemParabolicIffMemEmbeddedStatement
import Definitions.hex_b7.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjEmbeddingCompatStatement
import Definitions.hex_84.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDichotomyStatement
import Definitions.hex_d4.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedParabolicMulEmbeddedMirabolicStatement
import Definitions.hex_8d.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddedSmallNeighbourhoodFactorStatement
import Definitions.hex_a5.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousParabolicProjStatement
import Definitions.hex_72.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirabolicEmbeddingStatement
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentNormalStatement
import Definitions.hex_36.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistEquivStatement
import Definitions.hex_ce.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionCongrEquivStatement
import Definitions.hex_28.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeFunctorTwistEquivStatement
import Definitions.hex_d3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusParabolicProjFactorStatement
import Definitions.hex_d9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiGpCommutationHolds
import Theorems.hex_c4.hex_32.Thm_GlobalTheory_CompanionTheory_LeibPhi_phiMinus_prodGP
import Theorems.hex_b4.hex_b6.Thm_GlobalTheory_CompanionTheory_LeibPhi_isOpen_ker_dpowM
import Theorems.hex_45.hex_41.Thm_GlobalTheory_CompanionTheory_LeibPhi_prodGP_congr
import Theorems.hex_ad.hex_8e.Thm_GlobalTheory_CompanionTheory_LeibPhi_twist_prodGP
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_58.hex_9a.Thm_GlobalTheory_CompanionTheory_LeibPhi_dpow_add
import Theorems.hex_62.hex_0d.Thm_GlobalTheory_CompanionTheory_LeibPhi_isOpen_ker_dpow
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_36.hex_58.Thm_GlobalTheory_SmGL_twist_twist
import Theorems.hex_4f.hex_f0.Thm_GlobalTheory_T_derivative_functor_twist_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibPhi
theorem _root_.solution (ψ : AddChar k Circle) (hψ1 : ψ ≠ 1) {m j : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL (Fin m) k) V)
    (τ : Representation ℂ (Mir k (j + 1)) W) (hρ : IsSmooth ρ) (hτ : IsSmooth τ) (s₀ s₁ t r : ℝ) (hs : r + s₀ = s₁) :
    Nonempty ((twist (phiMinus k ψ (n := m + j) (prodGP (twist ρ (dpow m s₀)) (twist τ (dpowM (j + 1) t))))
      (dpowM (m + j) r)).Equiv
      (prodGP (twist ρ (dpow m s₁)) (twist (twist (phiMinus k ψ τ) (dpowM j r)) (dpowM j t)))) := by
  have ha : IsSmooth (twist ρ (dpow (k := k) m s₀)) := isSmooth_twist hρ (isOpen_ker_dpow k m s₀)
  have hb : IsSmooth (twist τ (dpowM (k := k) (j + 1) t)) := isSmooth_twist hτ (isOpen_ker_dpowM _ _)
  have E0 := phiMinus_prodGP ψ hψ1 (twist ρ (dpow (k := k) m s₀)) (twist τ (dpowM (k := k) (j + 1) t)) ha hb
  have A2 := twist_prodGP (twist ρ (dpow (k := k) m s₀)) (phiMinus k ψ (twist τ (dpowM (k := k) (j + 1) t))) r
  obtain ⟨E0⟩ := E0
  obtain ⟨A2⟩ := A2
  have A4 : twist (twist ρ (dpow (k := k) m s₀)) (dpow m r) = twist ρ (dpow m s₁) := by
    rw [twist_twist, ← dpow_add, hs]
  have E3 := GlobalTheory.T.derivative_functor_twist_equiv k ψ j W τ t
  obtain ⟨E3⟩ := E3
  have A5 : (twist (twist (phiMinus k ψ τ) (dpowM j t)) (dpowM j r)) =
      twist (twist (phiMinus k ψ τ) (dpowM j r)) (dpowM j t) := by
    rw [twist_twist, twist_twist, mul_comm]
  have E5 := (twistEquiv E3 (dpowM j r)).trans (eqvOfEq A5)
  have E7 := prodGP_congr (eqvOfEq A4) E5
  obtain ⟨E7⟩ := E7
  exact ⟨(twistEquiv E0 _).trans (A2.trans E7)⟩
end GlobalTheory.CompanionTheory.LeibPhi
