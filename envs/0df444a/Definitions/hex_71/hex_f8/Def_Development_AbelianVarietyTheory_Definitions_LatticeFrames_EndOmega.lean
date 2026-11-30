-- Prove2me | Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T07:57:46.113626+00:00
-- url     : https://prove2.me/theorems/71f81cf5-defe-57d6-bdac-ee7f6c36bb04
-- title:
--   End Omega
-- statement:
--   Definitions and structural lemmas for End Omega, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/EndOmega.lean

import Mathlib
import Definitions.hex_f8.hex_ff.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CM4
import Definitions.hex_77.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementK
import Definitions.hex_4d.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_IsotropicVanish
import Definitions.hex_ca.hex_8f.Def_Formalism_FormalGroupLog_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Honda
open PowerSeries
variable {K : Type} [NormedField K]
def Unr (K : Type) [NormedField K] (l : ℕ) (σ : K →+* K) : Prop :=
  l.Prime ∧ 2 < l ∧ ‖(l : K)‖ < 1 ∧ (∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(l : K)‖) ∧ (∀ x : K, ‖σ x‖ = ‖x‖) ∧
    ∀ x : K, ‖x‖ ≤ 1 → ‖σ x - x ^ l‖ < 1
def ResAlg (K : Type) [NormedField K] : Prop :=
  ∀ f : Polynomial K, f.Monic → 0 < f.natDegree → (∀ n, ‖f.coeff n‖ ≤ 1) → ∃ x : K, ‖x‖ ≤ 1 ∧ ‖f.eval x‖ < 1
def CoefLe (r : ℝ) (f : K⟦X⟧) : Prop := ∀ n, ‖coeff n f‖ ≤ r
def frobOp (τ : K →+* K) (q i : ℕ) (f : K⟦X⟧) : K⟦X⟧ :=
  (PowerSeries.map (τ ^ i) f).subst ((X : K⟦X⟧) ^ (q ^ i))
def hondaSum (τ : K →+* K) (q : ℕ) (c : ℕ → K) (f : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range n, c j * coeff n (frobOp τ q (j + 1) f)
def IntLog [IsUltrametricDist K] (f e : K⟦X⟧) : Prop :=
  Formalism.L2.Th1.C.IsLogPair f e ∧ CoefLe 1 (derivative K f) ∧ Formalism.L2.Th1.C.FGInt (Formalism.G.unitBall K) f e
open Formalism.L2.Th1.CM in

def EndOmega : Prop :=
  ∀ (d : ℕ) (L : PeriodPair), d % 4 = 3 → HasCMBy d L →
    ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → ¬ l ∣ d → (¬ ∃ a : ZMod l, a ^ 2 = -(d : ZMod l)) →
    ∀ (ι : ℂ ≃+* ℂ_[l]) (g2 g3 : ℂ_[l]), IsGoodModel l L ι g2 g3 →
      ∀ n : ℕ, ‖coeff n ((uSer g2 g3).subst
        (C (ι (omegaK d)) * Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.A.shortW g2 g3)))‖ ≤ 1
end GlobalTheory.Honda


