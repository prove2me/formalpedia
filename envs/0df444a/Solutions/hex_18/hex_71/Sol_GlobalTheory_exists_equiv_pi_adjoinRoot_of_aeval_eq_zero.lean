-- Prove2me | solution 1 for GlobalTheory.exists_equiv_pi_adjoinRoot_of_aeval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T22:41:29.606967+00:00
-- url     : https://prove2.me/submissions/b0c03436-c1f2-468d-a752-6c3262eb1467

import Mathlib
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjectivePiAdjoinRootKerEqRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (F : Type) [Field F] (Q : Type) [AddCommGroup Q]
    [Module F Q] [FiniteDimensional F Q] (g : Module.End F Q) (f : F[X]) [Fact (Irreducible f)]
    (h : aeval g f = 0) :
    ∃ (t : ℕ) (e : Q ≃ₗ[F] (Fin t → AdjoinRoot f)),
      (∀ v, e (g v) = AdjoinRoot.root f • e v) ∧ Module.finrank F Q = f.natDegree * t := by
  have hf : f ≠ 0 := (Fact.out : Irreducible f).ne_zero
  let φ : AdjoinRoot f →+* Module.End F Q :=
    Ideal.Quotient.lift (Ideal.span {f}) (aeval g : F[X] →ₐ[F] Module.End F Q).toRingHom (by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp [h])
  have hφ : ∀ p : F[X], φ (AdjoinRoot.mk f p) = aeval g p := fun p => rfl
  letI : Module (AdjoinRoot f) Q := Module.compHom Q φ
  have hs : ∀ (a : AdjoinRoot f) (v : Q), a • v = φ a v := fun _ _ => rfl
  haveI : IsScalarTower F (AdjoinRoot f) Q := ⟨fun c a v => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [hs, hs, AdjoinRoot.smul_mk, hφ, hφ]
    simp⟩
  haveI : Module.Finite (AdjoinRoot f) Q := Module.Finite.of_restrictScalars_finite F _ _
  refine ⟨Module.finrank (AdjoinRoot f) Q,
    (Module.finBasis (AdjoinRoot f) Q).equivFun.restrictScalars F, fun v => ?_, ?_⟩
  · have : g v = AdjoinRoot.root f • v := by
      rw [hs, ← AdjoinRoot.mk_X, hφ]; simp
    rw [this]
    exact map_smul (Module.finBasis (AdjoinRoot f) Q).equivFun _ _
  · rw [← Module.finrank_mul_finrank F (AdjoinRoot f) Q, (AdjoinRoot.powerBasis hf).finrank,
      AdjoinRoot.powerBasis_dim]
end GlobalTheory
