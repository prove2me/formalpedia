-- Prove2me | Definitions.hex_17.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_NsqEqRnSq
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_NsqEqRnSq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:59.33296+00:00
-- url     : https://prove2.me/theorems/17e6f7b1-a7e8-5ce0-8e56-903c63a23fdd
-- title:
--   Nsq Eq Rn Sq
-- statement:
--   Definitions and structural lemmas for Nsq Eq Rn Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/NsqEqRnSq.lean

import Mathlib
import Definitions.hex_f9.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_SobTEqSobTM
import Definitions.hex_94.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CasScalar
import Definitions.hex_03.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyZero
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
namespace Formalism.L2.S.S7.CasimirNormBounds
open Formalism.MainNotions.S Formalism.REAL Formalism.L2.SG.Pf.admitted
variable {n : ℕ}
def rn (u : Fin n → ℝ) : ℝ := Real.sqrt (nsq u)
def cK (ε : Fin n → Bool) (μ : Fin n → ℝ) : ℝ := nsq (μ + rhoC ε) - nsq (rhoC ε)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def OmKg (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (a : H) : H :=
  -∑ p : Fin n × Fin n, if ε p.1 = ε p.2 then
    ((wt p : ℝ) : ℂ) • dS σ (gen ε p) (dS σ (gen ε p) a) else 0
def WK (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (Λ : Fin n → ℝ) (r : ℝ) : Submodule ℂ H :=
  sSup {S | ∃ μ, IsKTypeOf ε σ μ S ∧ rn (μ - Λ) ≤ r}
end Formalism.L2.S.S7.CasimirNormBounds
namespace Formalism.L2.S.S7.CasimirNormBounds
open Formalism.MainNotions.S Formalism.REAL Formalism.L2.SG.Pf.admitted
def KCasValue : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UJset ε) σ →
    ∀ (μ : Fin n → ℝ) (S : Submodule ℂ H), IsKTypeOf ε σ μ S →
      (∀ p : Fin n × Fin n, ε p.1 = ε p.2 → ∀ a ∈ S,
        HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • gen ε p)) a) (dS σ (gen ε p) a) 0 ∧
          dS σ (gen ε p) a ∈ S) ∧
      ∀ a ∈ S, OmKg ε σ a = ((cK ε μ : ℝ) : ℂ) • a
def KTypeShift : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsHCParam lam → IsDS ε lam σ →
    ∀ (μ : Fin n → ℝ) (S : Submodule ℂ H), IsKTypeOf ε σ μ S → ∀ a ∈ S, ∀ E : Matrix (Fin n) (Fin n) ℂ, inG ε E →
      ∃ a' : H, HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • E)) a) a' 0 ∧
        a' ∈ sSup {S' : Submodule ℂ H | ∃ μ', IsKTypeOf ε σ μ' S' ∧ nsq (μ' - μ) ≤ 2}
end Formalism.L2.S.S7.CasimirNormBounds


