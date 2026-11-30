-- Prove2me | Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:21:40.377194+00:00
-- url     : https://prove2.me/theorems/2d4cabf8-e715-5c3d-913c-53fb36074b69
-- title:
--   Delta Pf
-- statement:
--   Definitions and structural lemmas for Delta Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/DeltaPf.lean

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
namespace Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
def PmEq {R : Type*} [Ring R] (f g : R) : Prop := f = g ∨ f = -g
section Spec
variable {D : D7} {m n : ℕ}
def iotaP (τ : D.what₂.Tau) {P : ℕ} (hm : P ≤ m) (hn : P ≤ n) (v : Fin P × Fin P) : FVar D m n :=
  (τ, Fin.castLE hm v.2, Fin.castLE hn v.1)
def embedding₂ (τ : D.what₂.Tau) (P : ℕ) {Q : ℕ} (hm : P + Q ≤ m) (hn : Q ≤ n) (v : Fin Q × Fin Q) : FVar D m n :=
  (τ, ⟨P + v.2, by have := v.2.isLt; omega⟩, ⟨n - 1 - v.1, by have := v.1.isLt; omega⟩)
def psiP (τ : D.what₂.Tau) {P : ℕ} (hm : P ≤ m) (hn : P ≤ n) :
    MvPolynomial (Fin P × Fin P) ℚ →+* MvPolynomial (FVar D m n) ℂ :=
  (rename (iotaP τ hm hn)).toRingHom.comp (map (algebraMap ℚ ℂ))
def psiM (τ : D.what₂.Tau) (P : ℕ) {Q : ℕ} (hm : P + Q ≤ m) (hn : Q ≤ n) :
    MvPolynomial (Fin Q × Fin Q) ℚ →+* MvPolynomial (FVar D m n) ℂ :=
  (rename (embedding₂ τ P hm hn)).toRingHom.comp (map (algebraMap ℚ ℂ))
end Spec
section Asm
variable {D : D7} {m n : ℕ}
end Asm
end Formalism.IndefR.Fock.DeltaPf
end


