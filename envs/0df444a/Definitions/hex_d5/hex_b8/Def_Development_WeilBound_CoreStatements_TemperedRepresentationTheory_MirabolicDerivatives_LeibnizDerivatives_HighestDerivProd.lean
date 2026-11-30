-- Prove2me | Definitions.hex_d5.hex_b8.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_HighestDerivProd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T06:33:00.141623+00:00
-- url     : https://prove2.me/theorems/d5b8f1ad-2a1b-525f-8870-d271a0db59f9
-- title:
--   Highest Deriv Prod
-- statement:
--   Definitions and structural lemmas for Highest Deriv Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/LeibnizDerivatives/HighestDerivProd.lean

import Mathlib
import Definitions.hex_c5.hex_68.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_EPGFalseEqLastIff
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL
open scoped TensorProduct
namespace GlobalTheory.BZMir.Leib
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
structure GRep (n : ℕ) where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module ℂ V]
  ρ : Representation ℂ (GL (Fin n) k) V
attribute [instance] GRep.acg GRep.mod
variable {k}
def GRep.cast {a b : ℕ} (h : a = b) (π : GRep k a) : GRep k b := h ▸ π
def dpow (n : ℕ) (s : ℝ) : GL (Fin n) k →* ℂˣ := detChar (Fin n) (absPow k (s : ℂ))
def GRep.tw {n : ℕ} (π : GRep k n) (s : ℝ) : GRep k n := ⟨π.V, twist π.ρ (dpow n s)⟩
def GRep.prod {r t : ℕ} (π₁ : GRep k r) (π₂ : GRep k t) : GRep k (r + t) := ⟨_, prod2 rfl π₁.ρ π₂.ρ⟩
def derivB (ψ : AddChar k Circle) : (j : ℕ) → {n : ℕ} → GRep k (n + j) → GRep k n
  | 0, _, π => π
  | j + 1, _, π => ⟨_, GlobalTheory.BZMir.deriv k ψ j π.ρ⟩
variable (k)
def LeibnizRule : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 →
    ∀ (r t ℓ n : ℕ) (hn : r + t = n + ℓ) (π₁ : GRep k r) (π₂ : GRep k t), IsSmooth π₁.ρ → IsSmooth π₂.ρ →
      ∃ (F : Fin (ℓ + 2) → Subrepresentation (derivB ψ ℓ ((π₁.prod π₂).cast hn)).ρ) (e : Fin (ℓ + 1) ≃ Fin (ℓ + 1)),
        F 0 = ⊥ ∧ F (Fin.last (ℓ + 1)) = ⊤ ∧ Monotone F ∧
        ∀ a : Fin (ℓ + 1),
          if h : (e a : ℕ) ≤ r ∧ ℓ - e a ≤ t then
            ∃ (s₁ s₂ : ℝ) (hsz : (r - e a) + (t - (ℓ - e a)) = n),
              Nonempty ((subQuot (F a.succ) (F a.castSucc)).Equiv
                ((((derivB ψ (e a) (π₁.cast (Nat.sub_add_cancel h.1).symm)).tw s₁).prod
                  ((derivB ψ (ℓ - e a) (π₂.cast (Nat.sub_add_cancel h.2).symm)).tw s₂)).cast hsz).ρ)
          else F a.succ ≤ F a.castSucc
def HighestDerivProd : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 →
    ∀ (r t : ℕ) (π₁ : GRep k r) (π₂ : GRep k t), IsSmooth π₁.ρ → IsSmooth π₂.ρ →
      Nonempty ((derivB ψ (r + t) ((π₁.prod π₂).cast (zero_add (r + t)).symm)).V ≃ₗ[ℂ]
        (derivB ψ r (π₁.cast (zero_add r).symm)).V ⊗[ℂ] (derivB ψ t (π₂.cast (zero_add t).symm)).V)
end GlobalTheory.BZMir.Leib
end


