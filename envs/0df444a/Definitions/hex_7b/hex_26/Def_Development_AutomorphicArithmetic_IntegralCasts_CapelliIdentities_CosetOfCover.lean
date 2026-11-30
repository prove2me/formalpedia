-- Prove2me | Definitions.hex_7b.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CosetOfCover
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CosetOfCover
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:32.019783+00:00
-- url     : https://prove2.me/theorems/7b267a44-3e00-4747-ab80-358bd375c3fb
-- title:
--   Coset Of Cover
-- statement:
--   Definitions and structural lemmas for Coset Of Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CosetOfCover.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qn18.Mat :
    Type → ℕ → Type :=
    fun (C : Type) (N : ℕ) ↦ Matrix (Fin N) (Fin N) C
@[reducible] noncomputable def UpperTheory.Reformulated.B.Qn18.MP :
    (C : Type) → [Field C] → ℕ → Type :=
    fun (C : Type) [Field C] (N : ℕ) ↦ MvPolynomial (Fin N × Fin N) C
noncomputable def UpperTheory.Reformulated.B.Qn18.ev :
    {C : Type} → [inst : Field C] → {N : ℕ} → UpperTheory.Reformulated.B.Qn18.Mat C N → UpperTheory.Reformulated.B.Qn18.MP C N → C :=
    fun {C : Type} [Field C] {N : ℕ} (x : UpperTheory.Reformulated.B.Qn18.Mat C N) (f : UpperTheory.Reformulated.B.Qn18.MP C N) ↦
      (MvPolynomial.eval fun (p : Fin N × Fin N) ↦ x p.1 p.2 : MvPolynomial (Fin N × Fin N) C → C) f
noncomputable def UpperTheory.Reformulated.B.Qn18.dAt :
    {C : Type} →
      [inst : Field C] → {N : ℕ} → UpperTheory.Reformulated.B.Qn18.MP C N → UpperTheory.Reformulated.B.Qn18.Mat C N → UpperTheory.Reformulated.B.Qn18.Mat C N → C :=
    fun {C : Type} [Field C] {N : ℕ} (f : UpperTheory.Reformulated.B.Qn18.MP C N) (x Y : UpperTheory.Reformulated.B.Qn18.Mat C N) ↦
      ∑ p : Fin N × Fin N,
        UpperTheory.Reformulated.B.Qn18.ev x
            ((MvPolynomial.pderiv p : MvPolynomial (Fin N × Fin N) C → MvPolynomial (Fin N × Fin N) C) f) *
          Y p.1 p.2
noncomputable def UpperTheory.Reformulated.B.Qn18.Chain :
    Prop :=
    ∀ (C : Type) [inst : Field C] (N M : ℕ) (φ : UpperTheory.Reformulated.B.Qn18.Mat C N →ₗ[C] UpperTheory.Reformulated.B.Qn18.Mat C M)
      (f : UpperTheory.Reformulated.B.Qn18.MP C M),
      ∃ (f' : UpperTheory.Reformulated.B.Qn18.MP C N),
        (∀ (x : UpperTheory.Reformulated.B.Qn18.Mat C N),
            UpperTheory.Reformulated.B.Qn18.ev x f' =
              UpperTheory.Reformulated.B.Qn18.ev ((φ : UpperTheory.Reformulated.B.Qn18.Mat C N → UpperTheory.Reformulated.B.Qn18.Mat C M) x) f) ∧
          ∀ (x Y : UpperTheory.Reformulated.B.Qn18.Mat C N),
            UpperTheory.Reformulated.B.Qn18.dAt f' x Y =
              UpperTheory.Reformulated.B.Qn18.dAt f ((φ : UpperTheory.Reformulated.B.Qn18.Mat C N → UpperTheory.Reformulated.B.Qn18.Mat C M) x)
                ((φ : UpperTheory.Reformulated.B.Qn18.Mat C N → UpperTheory.Reformulated.B.Qn18.Mat C M) Y)
noncomputable def UpperTheory.Reformulated.B.Qn18.OpenCoset :
    Prop :=
    ∀ (Γ C : Type) [inst : Group Γ] [inst_1 : TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [inst_4 : Field C]
      (n : ℕ) (r : Γ →* GL (Fin n) C) (f : UpperTheory.Reformulated.B.Qn18.MP C n) (O : Set Γ),
      IsOpen O →
        O.Nonempty →
          (∀ g ∈ O, UpperTheory.Reformulated.B.Qn18.ev (↑((r : Γ → GL (Fin n) C) g) : Matrix (Fin n) (Fin n) C) f = (0 : C)) →
            ∃ (U : Subgroup Γ),
              U.Normal ∧
                U.FiniteIndex ∧
                  ∃ (g : Γ),
                    ∀ u ∈ U, UpperTheory.Reformulated.B.Qn18.ev (↑((r : Γ → GL (Fin n) C) (g * u)) : Matrix (Fin n) (Fin n) C) f = (0 : C)


