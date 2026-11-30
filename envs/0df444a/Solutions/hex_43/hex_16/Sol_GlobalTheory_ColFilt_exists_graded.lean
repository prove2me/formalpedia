-- Prove2me | solution 1 for GlobalTheory.ColFilt.exists_graded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:56.57251+00:00
-- url     : https://prove2.me/submissions/5b6d309e-9d82-4e8b-864e-48c4f19e6f8c

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
variable {A B : ℤ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
variable {GA GB : ℤ → ℤ → Type*} [∀ p n, AddCommGroup (GA p n)] [∀ p n, AddCommGroup (GB p n)]
  {dA : ∀ n m, A n →+ A m} {gA : ∀ p n m, GA p n →+ GA p m} {FA : ℤ → ∀ n, AddSubgroup (A n)}
  {rA : ∀ p n m, n + p = m → (A n →+ GA p m)}
  {dB : ∀ n m, B n →+ B m} {gB : ∀ p n m, GB p n →+ GB p m} {FB : ℤ → ∀ n, AddSubgroup (B n)}
  {rB : ∀ p n m, n + p = m → (B n →+ GB p m)}
namespace GlobalTheory.ColFilt
theorem _root_.solution (hA : IsFilt dA gA FA rA) (hB : IsFilt dB gB FB rB) (Φ : ∀ n, A n →+ B n)
    (hd : ∀ n m, n + 1 = m → ∀ x, Φ m (dA n m x) = dB n m (Φ n x))
    (hF : ∀ p n, ∀ x ∈ FA p n, Φ n x ∈ FB p n) (p : ℤ) :
    ∃ Ψ : ∀ m, GA p m →+ GB p m,
      (∀ n m (h : n + p = m), ∀ x ∈ FA p n, Ψ m (rA p n m h x) = rB p n m h (Φ n x)) ∧
      ∀ n m, n + 1 = m → ∀ y, Ψ m (gA p n m y) = gB p n m (Ψ n y) := by
  have key : ∀ n m (h : n + p = m), ∀ x ∈ FA p n, ∀ x' ∈ FA p n, rA p n m h x = rA p n m h x' →
      rB p n m h (Φ n x) = rB p n m h (Φ n x') := by
    intro n m h x hx x' hx' e
    have h1 : x - x' ∈ FA p n := sub_mem hx hx'
    have h2 := (hA.ker p n m h _ h1).1 (by rw [map_sub, e, sub_self])
    have h3 := (hB.ker p n m h _ (hF _ _ _ h1)).2 (hF _ _ _ h2)
    rwa [map_sub, map_sub, sub_eq_zero] at h3
  choose s hs hs' using fun m => hA.surj p (m - p) m (by omega)
  let Ψ : ∀ m, GA p m →+ GB p m := fun m => AddMonoidHom.mk' (fun y => rB p (m - p) m (by omega) (Φ _ (s m y)))
    (fun y y' => by
      rw [← map_add, ← map_add]
      exact key _ _ _ _ (hs _ _) _ (add_mem (hs _ _) (hs _ _)) (by rw [map_add, hs', hs', hs']))
  have h1 : ∀ n m (h : n + p = m), ∀ x ∈ FA p n, Ψ m (rA p n m h x) = rB p n m h (Φ n x) := by
    intro n m h x hx
    obtain rfl : n = m - p := by omega
    exact key _ _ _ _ (hs _ _) _ hx (hs' _ _)
  refine ⟨Ψ, h1, fun n m hnm y => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hA.surj p (n - p) n (by omega) y
  rw [← hA.rd p (n - p) (m - p) n m _ (by omega) (by omega) x hx, h1 _ _ _ _ (hA.dF _ _ _ (by omega) _ hx),
    hd _ _ (by omega), hB.rd p (n - p) (m - p) n m (by omega) _ (by omega) _ (hF _ _ _ hx), h1 _ _ _ _ hx]
end GlobalTheory.ColFilt
