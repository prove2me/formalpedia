-- Prove2me | Definitions.hex_ee.hex_f1.Def_ALCS_Background_InvariantHahnBanach
-- name    : ALCS_Background_InvariantHahnBanach
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T19:54:03.297955+00:00
-- url     : https://prove2.me/theorems/eef1130f-8c97-570d-9da3-17673795eabc
-- title:
--   Invariant Hahn Banach
-- statement:
--   Definitions and structural lemmas for Invariant Hahn Banach, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/InvariantHahnBanach.lean

module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ExoticMean.HahnBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
structure Action (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  T : ℝ → E →ₗ[ℝ] E
  zero_apply : ∀ x, T 0 x = x
  add_apply : ∀ a b x, T (a + b) x = T a (T b x)
  bound : ∀ a x, ‖T a x‖ ≤ ‖x‖
namespace Action
variable (R : Action E)
lemma commute (a b : ℝ) (x : E) : R.T a (R.T b x) = R.T b (R.T a x) := by
  rw [← R.add_apply, ← R.add_apply, add_comm a b]
end Action
structure Averager (R : Action E) (e : E) (V : Submodule ℝ E) where
  op : E →ₗ[ℝ] E
  fixes : op e = e
  preserves : ∀ x ∈ V, op x ∈ V
  bound : ∀ x, ‖op x‖ ≤ ‖x‖
  bicommutes : ∀ L : E →ₗ[ℝ] E,
    (∀ a x, L (R.T a x) = R.T a (L x)) → ∀ x, op (L x) = L (op x)
namespace Averager
variable {R : Action E} {e : E} {V : Submodule ℝ E}
def identity (R : Action E) (e : E) (V : Submodule ℝ E) : Averager R e V where
  op := LinearMap.id
  fixes := rfl
  preserves := fun _ hx => hx
  bound := fun _ => le_rfl
  bicommutes := by intros; rfl
lemma commute_translation (Q : Averager R e V) (a : ℝ) (x : E) :
    Q.op (R.T a x) = R.T a (Q.op x) :=
  Q.bicommutes (R.T a) (fun b y => R.commute a b y) x
lemma commute (Q P : Averager R e V) (x : E) : Q.op (P.op x) = P.op (Q.op x) :=
  Q.bicommutes P.op (fun a y => P.commute_translation a y) x
def comp (Q P : Averager R e V) : Averager R e V where
  op := Q.op.comp P.op
  fixes := by change Q.op (P.op e) = e; rw [P.fixes, Q.fixes]
  preserves := fun x hx => Q.preserves _ (P.preserves x hx)
  bound := fun x => (Q.bound _).trans (P.bound x)
  bicommutes := by
    intro L hL x
    change Q.op (P.op (L x)) = L (Q.op (P.op x))
    rw [P.bicommutes L hL, Q.bicommutes L hL]
def cesaro (R : Action E) (e : E) (V : Submodule ℝ E)
    (he : ∀ a, R.T a e = e)
    (hV : ∀ a x, x ∈ V → R.T a x ∈ V)
    (a : ℝ) (N : ℕ) (hN : 0 < N) : Averager R e V where
  op := (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, R.T ((k : ℝ) * a)
  fixes := by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    change (N : ℝ)⁻¹ • (∑ k ∈ Finset.range N, R.T ((k : ℝ) * a) e) = e
    simp_rw [he]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_smul]
  preserves := by
    intro x hx
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    change (N : ℝ)⁻¹ • (∑ k ∈ Finset.range N, R.T ((k : ℝ) * a) x) ∈ V
    exact V.smul_mem _ (V.sum_mem (fun k _ => hV _ x hx))
  bound := by
    intro x
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    have hi : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNr.le
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    change ‖(N : ℝ)⁻¹ • (∑ k ∈ Finset.range N, R.T ((k : ℝ) * a) x)‖ ≤ ‖x‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi]
    calc
      (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, R.T ((k : ℝ) * a) x‖
          ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖R.T ((k : ℝ) * a) x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hi
      _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, ‖x‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => R.bound _ x)) hi
      _ = ‖x‖ := by simp [hNr.ne', nsmul_eq_mul]
  bicommutes := by
    intro L hL x
    simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    change (N : ℝ)⁻¹ • (∑ k ∈ Finset.range N, R.T ((k : ℝ) * a) (L x)) =
      L ((N : ℝ)⁻¹ • (∑ k ∈ Finset.range N, R.T ((k : ℝ) * a) x))
    rw [map_smul, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact (hL ((k : ℝ) * a) x).symm
end Averager
def annihilable (R : Action E) (e : E) (V : Submodule ℝ E) : Submodule ℝ E where
  carrier := {x | ∀ ε : ℝ, 0 < ε → ∃ Q : Averager R e V, ‖Q.op x‖ < ε}
  zero_mem' := by
    intro ε hε
    exact ⟨Averager.identity R e V, by simpa using hε⟩
  add_mem' := by
    intro x y hx hy ε hε
    obtain ⟨Q, hQ⟩ := hx (ε / 2) (by linarith)
    obtain ⟨P, hP⟩ := hy (ε / 2) (by linarith)
    refine ⟨Q.comp P, ?_⟩
    change ‖Q.op (P.op (x + y))‖ < ε
    rw [map_add, map_add]
    have hx' : ‖Q.op (P.op x)‖ < ε / 2 := by
      rw [Q.commute P x]
      exact (P.bound _).trans_lt hQ
    have hy' : ‖Q.op (P.op y)‖ < ε / 2 := (Q.bound _).trans_lt hP
    have ht := norm_add_le (Q.op (P.op x)) (Q.op (P.op y))
    linarith
  smul_mem' := by
    intro c x hx ε hε
    by_cases hc : c = 0
    · subst c
      exact ⟨Averager.identity R e V, by simpa using hε⟩
    · have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
      obtain ⟨Q, hQ⟩ := hx (ε / ‖c‖) (div_pos hε hc')
      refine ⟨Q, ?_⟩
      rw [map_smul, norm_smul]
      have h := (lt_div_iff₀ hc').mp hQ
      simpa [mul_comm] using h
def coboundaries (R : Action E) : Submodule ℝ E :=
  Submodule.span ℝ {d | ∃ a : ℝ, ∃ x : E, d = R.T a x - x}
end ExoticMean.HahnBanach


