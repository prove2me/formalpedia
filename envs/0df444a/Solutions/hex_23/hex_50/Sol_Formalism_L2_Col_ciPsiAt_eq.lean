-- Prove2me | solution 1 for Formalism.L2.Col.ciPsiAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:20:53.246624+00:00
-- url     : https://prove2.me/submissions/dd49e090-1c32-4047-891a-93448ac0a908

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_5d.hex_3d.Thm_Formalism_L2_Col_ciOm_one
import Theorems.hex_85.hex_4e.Thm_Formalism_L2_Col_ciMemG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ)
  {mq : ℕ → rowSG Pr sel (mu0 X.F X.E X.K S) → X.K}
namespace Formalism.L2.Col
theorem _root_.solution (P : rowSG Pr sel (mu0 X.F X.E X.K S)) : ∃ cK : X.K, ∀ (x₀ : HomE X.E (Examples₂.R0.N 0) (Examples₂.R0.N (0 + 1)))
    (y' : Sp X.E (Examples₂.R0.N (0 + 1))),
    PsiAt Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 P 1 x₀ y' =
      cK * LocE.PhiG (P := P.1) (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) false Examples₂.R0.k Examples₂.R0.r Examples₂.R0.t (0 + 1) (cOf Examples₂.R0 0)
        (Examples₂.R0.N 0) (cOf Examples₂.R0 (0 + 1)) (Examples₂.R0.N (0 + 1)) (joinCol x₀ y') := by
  refine ⟨muAt Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 P 1 *
    (muAt Ch sel (mu0 X.F X.E X.K S) (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq) 0 P 1)⁻¹ *
    (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq).sq P ^ (-(LocE.vP P.1 (qOf P.1) 1) * ((Examples₂.R0.N (0 + 1) + cOf Examples₂.R0 (0 + 1) : ℕ) : ℤ)) *
    (ciCst Ch (rowSG Pr sel (mu0 X.F X.E X.K S)) mq).sq P ^ (LocE.vP P.1 (qOf P.1) 1 * ((Examples₂.R0.N 0 + cOf Examples₂.R0 0 : ℕ) : ℤ)),
    fun x₀ y' => ?_⟩
  unfold PsiAt omPhi
  rw [ciOm_one]
  congr 1
  unfold PhiAt
  rw [if_pos (ciMemG sel S P)]
  rfl
end Formalism.L2.Col
