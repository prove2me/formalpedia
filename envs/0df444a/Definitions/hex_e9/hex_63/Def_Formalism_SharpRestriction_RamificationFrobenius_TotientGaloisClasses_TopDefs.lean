-- Prove2me | Definitions.hex_e9.hex_63.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopDefs
-- name    : Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopDefs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:29:58.170798+00:00
-- url     : https://prove2.me/theorems/e963600a-c715-5c8a-802c-703551cfdb0c
-- title:
--   Top Defs
-- statement:
--   Definitions and structural lemmas for Top Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/TopDefs.lean

import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_a7.hex_10.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FiltrationCocycleLiftCriterion
import Definitions.hex_a6.hex_33.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Landau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.HC
def EAt (Λ : Level) (D : D7) (x eps C : ℝ) : Prop := EAtH Λ D.host.toHostRaw D.host.TT x eps C
def EFamC (Λ : Level) {eps : ℝ} (Fm : FamCore eps) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, EAt Λ (Fm.D x i) x eps C
section
variable {Fam : ℝ → Type 1} (core : ∀ {eps : ℝ}, Fam eps → FamCore eps)
  (Tied : ∀ {eps : ℝ}, Fam eps → (eD eL K cHH eK CL x : ℝ) → Prop)
def ChebyshevInequalityForFamily (Λ : Level) : Prop :=
  ∀ (eD eL eps : ℝ), 0 < eps → ∀ Fm : Fam eps, EFamC Λ (core Fm) →
    (∃ K cHH eK CL x0 : ℝ, ∀ x ≥ x0, Tied Fm eD eL K cHH eK CL x) →
    ∃ x1 : ℝ, ∀ x ≥ x1, Λ.Gm x ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 7) * eps)
def ChebyshevInequalityEventual (Λ : Level) : Prop :=
  ∃ eD eL ε₁ : ℝ, 0 < ε₁ ∧ ∀ eps : ℝ, 0 < eps → eps < ε₁ → ∃ Fm : Fam eps, EFamC Λ (core Fm) ∧
    ∃ K cHH eK CL x0 : ℝ, ∀ x ≥ x0, Tied Fm eD eL K cHH eK CL x
variable {core Tied}
end
end Formalism.HC
end


