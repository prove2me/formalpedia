-- Prove2me | Definitions.hex_f8.hex_5f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSc
-- name    : Formalism_SharpRestriction_AdmissibleParameterJoins_GandSc
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:35:30.747384+00:00
-- url     : https://prove2.me/theorems/f85fbe90-7862-4667-8542-8ba2bfc47208
-- title:
--   Gand Sc
-- statement:
--   Definitions and structural lemmas for Gand Sc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSc.lean

import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.J
section MatTransport
open Matrix
variable {p q n : ℕ} (e : (Fin p ⊕ Fin q) ≃ Fin n) (ε : Fin n → Bool)
def trIx (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.reindex e e M
end MatTransport
open Formalism.BasicNotions.TH Formalism.MainNotions.S
open scoped Matrix
def DSTieAt (X : ProvA) (p q : ℕ) (lam : Ix p q → ℚ) (e : Ix p q ≃ Fin (p + q)) (ε : Fin (p + q) → Bool)
    (lamS : Fin (p + q) → ℝ) (c : ℝ)
    (σ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ → ((X.ds p q lam).U.H →L[ℂ] (X.ds p q lam).U.H))
    (χ : (X.grp p q).G → ℂ) (E : (X.ds p q lam).U.H →L[ℂ] (X.ds p q lam).U.H) : Prop :=
    (∀ a, ε (e a) = a.isLeft) ∧ (∀ a, lamS (e a) = (lam a : ℝ) + c) ∧ Formalism.QuantumDeterminants.IsHCParam lamS ∧
    IsDS ε lamS σ ∧ (∀ g, ‖χ g‖ = 1) ∧ (∀ Y ∈ pR p q, χ ((X.grp p q).expt Y) = 1) ∧
    (∀ g, (X.ds p q lam).U.π g = χ g • σ (trIx e (((X.grp p q).cov g : GL (Ix p q) ℂ) : Mat p q))) ∧
    Formalism.MainNotions.SchurIrreducible.isoVec (X.ds p q lam) (blattner lam) ⊆ (lowKSub ε lamS σ : Set (X.ds p q lam).U.H) ∧
    IsOrthProjOnto E (lowKSub ε lamS σ)
def DSTie (X : ProvA) (p q : ℕ) (lam : Ix p q → ℚ) : Prop :=
  ∃ e ε lamS c σ χ E, DSTieAt X p q lam e ε lamS c σ χ E
def DSTies (X : ProvA) : Prop := ∀ (p q : ℕ) (lam : Ix p q → ℚ), IsParam lam → DSTie X p q lam
section Transport
variable {p q : ℕ} (e : Ix p q ≃ Fin (p + q)) (ε : Fin (p + q) → Bool) (hε : ∀ a, ε (e a) = a.isLeft)
include hε
end Transport
end Formalism.MainNotions.J
end


