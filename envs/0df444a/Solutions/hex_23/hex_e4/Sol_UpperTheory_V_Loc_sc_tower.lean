-- Prove2me | solution 1 for UpperTheory.V.Loc.sc_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:35:33.576778+00:00
-- url     : https://prove2.me/submissions/074b484f-30ec-4f32-a4eb-c2cf3c3fe597

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_f8.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SmoothComplA
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open IsLocalRing
namespace UpperTheory.V.Loc
private theorem sc_seq {T : ℕ → Type} (r : ∀ N, T (N + 1) → T N → Prop) (t0 : T 0)
    (hs : ∀ N (a : T N), ∃ b : T (N + 1), r N b a) : ∃ F : ∀ N, T N, F 0 = t0 ∧ ∀ N, r N (F (N + 1)) (F N) := by
  choose s hs using hs
  exact ⟨fun N => Nat.rec t0 s N, rfl, fun N => hs N _⟩
private theorem sc_lim {O R A : Type} [CommRing O] [CommRing R] [CommRing A] [Algebra O R] [Algebra O A]
    (m : Ideal A) [IsAdicComplete m A] (F : ∀ N : ℕ, R →ₐ[O] A ⧸ m ^ (N + 2))
    (hs : ∀ N a, Ideal.Quotient.factorPow m (by omega : N + 2 ≤ N + 1 + 2) (F (N + 1) a) = F N a) :
    ∃ φ : R →ₐ[O] A, ∀ N a, Ideal.Quotient.mk (m ^ (N + 2)) (φ a) = F N a := by
  have ha : StrictMono (fun n : ℕ => n + 2) := fun _ _ h => by simpa using h
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R →+* A, ∀ n a, Ideal.Quotient.mk (m ^ (n + 2)) (ψ a) = F n a :=
    ⟨IsAdicComplete.StrictMono.liftRingHom m ha (fun n => (F n).toRingHom) (fun {k} => RingHom.ext (hs k)),
      fun n a => IsAdicComplete.StrictMono.mk_liftRingHom m ha _ _ a⟩
  refine ⟨{ ψ with commutes' := fun c => ?_ }, hψ⟩
  refine sub_eq_zero.1 (IsHausdorff.haus (I := m) inferInstance _ fun n => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  refine Ideal.pow_le_pow_right (by omega : n ≤ n + 2) (Ideal.Quotient.eq.1 ?_)
  exact (hψ n _).trans ((F n).commutes c)
private theorem sc_chain {O R A : Type} [CommRing O] [CommRing R] [CommRing A] [Algebra O R] [Algebra O A]
    (J : ℕ → Ideal A) (hJ : ∀ N, J (N + 1) ≤ J N) (hJ0 : ∀ N, J N ≤ J 0)
    (I : Ideal R) (f₀ : R →ₐ[O] A ⧸ J 0) (h₀ : I ≤ RingHom.ker f₀)
    (step : ∀ (N : ℕ) (f' : R →ₐ[O] A ⧸ J N), I ≤ RingHom.ker f' →
      (∀ a, Ideal.Quotient.factor (hJ0 N) (f' a) = f₀ a) →
      ∃ f : R →ₐ[O] A ⧸ J (N + 1), I ≤ RingHom.ker f ∧ ∀ a, Ideal.Quotient.factor (hJ N) (f a) = f' a) :
    ∃ F : ∀ N, R →ₐ[O] A ⧸ J N, F 0 = f₀ ∧ (∀ N, I ≤ RingHom.ker (F N)) ∧
      ∀ N a, Ideal.Quotient.factor (hJ N) (F (N + 1) a) = F N a := by
  obtain ⟨F, hF0, hF⟩ := sc_seq (T := fun N => {f : R →ₐ[O] A ⧸ J N // I ≤ RingHom.ker f ∧
      ∀ a, Ideal.Quotient.factor (hJ0 N) (f a) = f₀ a})
    (fun N f f' => ∀ a, Ideal.Quotient.factor (hJ N) (f.1 a) = f'.1 a)
    ⟨f₀, h₀, fun a => by
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f₀ a)
      rw [← hb, Ideal.Quotient.factor_mk]⟩
    (fun N f' => by
      obtain ⟨f, h1, h2⟩ := step N f'.1 f'.2.1 f'.2.2
      refine ⟨⟨f, h1, fun a => ?_⟩, h2⟩
      rw [← f'.2.2 a, ← h2 a]
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f a)
      rw [← hb, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk])
  exact ⟨fun N => (F N).1, congrArg Subtype.val hF0, fun N => (F N).2.1, hF⟩
end UpperTheory.V.Loc
end

set_option autoImplicit false
open IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.Loc
namespace UpperTheory.V.Loc
theorem _root_.solution {O R A : Type} [CommRing O] [CommRing R] [CommRing A] [Algebra O R] [Algebra O A]
    (m : Ideal A) [IsAdicComplete m A] (I : Ideal R) (f₀ : R →ₐ[O] A ⧸ m ^ (0 + 2)) (h₀ : I ≤ RingHom.ker f₀)
    (step : ∀ (N : ℕ) (f' : R →ₐ[O] A ⧸ m ^ (N + 2)), I ≤ RingHom.ker f' →
      (∀ a, Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega : 0 + 2 ≤ N + 2)) (f' a) = f₀ a) →
      ∃ f : R →ₐ[O] A ⧸ m ^ (N + 1 + 2), I ≤ RingHom.ker f ∧
        ∀ a, Ideal.Quotient.factor (Ideal.pow_le_pow_right (by omega : N + 2 ≤ N + 1 + 2)) (f a) = f' a) :
    ∃ φ : R →ₐ[O] A, I ≤ RingHom.ker φ ∧ ∀ a, Ideal.Quotient.mk (m ^ (0 + 2)) (φ a) = f₀ a := by
  obtain ⟨F, hF0, hI, hF⟩ := sc_chain (fun N => m ^ (N + 2)) (fun N => Ideal.pow_le_pow_right (by omega))
    (fun N => Ideal.pow_le_pow_right (by omega)) I f₀ h₀ step
  obtain ⟨φ, hφ⟩ := sc_lim m F hF
  refine ⟨φ, fun a haI => ?_, fun a => (hφ 0 a).trans (AlgHom.congr_fun hF0 a)⟩
  refine IsHausdorff.haus (I := m) inferInstance (φ a) fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  refine Ideal.pow_le_pow_right (by omega : n ≤ n + 2) (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  exact (hφ n a).trans (hI n haI)
end UpperTheory.V.Loc
