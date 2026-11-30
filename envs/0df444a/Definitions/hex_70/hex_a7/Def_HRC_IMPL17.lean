-- Prove2me | Definitions.hex_70.hex_a7.Def_HRC_IMPL17
-- name    : HRC_IMPL17
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:40:39.561639+00:00
-- url     : https://prove2.me/theorems/70a7406b-0a10-5822-9244-7c9d6dda3447
-- title:
--   Hypergraph recovery library, part IMPL17 (IMPL)
-- statement:
--   Part `HRC_IMPL17` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.TOPC.SizeLib`: IMPL / TOPC / SizeLib — bound classes for the core-size bound
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib

section
namespace HypRecov.IMPL.TOPC
def Vd (n r k : ℕ) : Prop := 2 ≤ r ∧ r ≤ n ∧ 2 ≤ k
def lS (n r k : ℕ) : ℕ := Nat.size (n * r * k) + 1
def PG (f : ℕ → ℕ → ℕ → ℕ) : Prop := ∃ K e : ℕ, ∀ n r k, Vd n r k → f n r k ≤ K * lS n r k ^ e
def PB (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ K e : ℕ, ∀ n r k, Vd n r k → f n r k ≤ K * (n * r * k) * lS n r k ^ e
def PP (f : ℕ → ℕ → ℕ → ℕ) : Prop := ∃ K a : ℕ, ∀ n r k, Vd n r k → f n r k ≤ K * (n * r * k) ^ a
theorem one_le_lS (n r k : ℕ) : 1 ≤ lS n r k := by unfold lS; omega
theorem Vd.w_pos {n r k : ℕ} (h : Vd n r k) : 1 ≤ n * r * k := by
  obtain ⟨h1, h2, h3⟩ := h
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
theorem Vd.le_w {n r k : ℕ} (h : Vd n r k) :
    n ≤ n * r * k ∧ r ≤ n * r * k ∧ k ≤ n * r * k ∧ n * r ≤ n * r * k ∧ r * r ≤ n * r * k := by
  obtain ⟨h1, h2, h3⟩ := h
  have a : n * r ≤ n * r * k := Nat.le_mul_of_pos_right _ (by omega)
  have b : n ≤ n * r := Nat.le_mul_of_pos_right n (by omega)
  have c : r ≤ n * r := Nat.le_mul_of_pos_left r (by omega)
  have d : r * r ≤ n * r := Nat.mul_le_mul_right _ h2
  refine ⟨b.trans a, c.trans a, ?_, a, d.trans a⟩
  exact Nat.le_mul_of_pos_left k (Nat.mul_pos (by omega) (by omega))
theorem lS_le {n r k : ℕ} : lS n r k ≤ n * r * k + 1 := by
  unfold lS
  have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n * r * k))
  omega
theorem pow_le_pow_add' {S : ℕ} (hS : 1 ≤ S) (a b : ℕ) : S ^ a ≤ S ^ (a + b) :=
  Nat.pow_le_pow_right hS (Nat.le_add_right a b)
theorem PG.mono {f g : ℕ → ℕ → ℕ → ℕ} (hg : PG g) (h : ∀ n r k, Vd n r k → f n r k ≤ g n r k) :
    PG f :=
  let ⟨K, e, hK⟩ := hg
  ⟨K, e, fun n r k hv => (h n r k hv).trans (hK n r k hv)⟩
theorem PG.const (c : ℕ) : PG (fun _ _ _ => c) := ⟨c, 0, fun _ _ _ _ => by simp⟩
theorem PG.add {f g : ℕ → ℕ → ℕ → ℕ} (hf : PG f) (hg : PG g) :
    PG (fun n r k => f n r k + g n r k) := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ + K₂, e₁ + e₂, fun n r k hv => ?_⟩
  have hS := one_le_lS n r k
  have a1 := pow_le_pow_add' hS e₁ e₂
  have a2 : lS n r k ^ e₂ ≤ lS n r k ^ (e₁ + e₂) := by
    rw [Nat.add_comm]; exact pow_le_pow_add' hS e₂ e₁
  calc f n r k + g n r k ≤ K₁ * lS n r k ^ e₁ + K₂ * lS n r k ^ e₂ :=
        Nat.add_le_add (h₁ n r k hv) (h₂ n r k hv)
    _ ≤ K₁ * lS n r k ^ (e₁ + e₂) + K₂ * lS n r k ^ (e₁ + e₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
    _ = (K₁ + K₂) * lS n r k ^ (e₁ + e₂) := by ring
theorem PG.mul {f g : ℕ → ℕ → ℕ → ℕ} (hf : PG f) (hg : PG g) :
    PG (fun n r k => f n r k * g n r k) := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ * K₂, e₁ + e₂, fun n r k hv => ?_⟩
  calc f n r k * g n r k ≤ (K₁ * lS n r k ^ e₁) * (K₂ * lS n r k ^ e₂) :=
        Nat.mul_le_mul (h₁ n r k hv) (h₂ n r k hv)
    _ = K₁ * K₂ * lS n r k ^ (e₁ + e₂) := by ring
theorem PG.pow {f : ℕ → ℕ → ℕ → ℕ} (hf : PG f) (c : ℕ) : PG (fun n r k => f n r k ^ c) := by
  induction c with
  | zero => exact (PG.const 1).mono (fun _ _ _ _ => by simp)
  | succ c ih => exact (ih.mul hf).mono (fun _ _ _ _ => by rw [pow_succ])
theorem PG.unit : PG lS := ⟨1, 1, fun _ _ _ _ => by simp⟩
theorem PB.mono {f g : ℕ → ℕ → ℕ → ℕ} (hg : PB g) (h : ∀ n r k, Vd n r k → f n r k ≤ g n r k) :
    PB f :=
  let ⟨K, e, hK⟩ := hg
  ⟨K, e, fun n r k hv => (h n r k hv).trans (hK n r k hv)⟩
theorem PB.w : PB (fun n r k => n * r * k) := ⟨1, 0, fun _ _ _ _ => by simp⟩
theorem PB.of_le_w {f : ℕ → ℕ → ℕ → ℕ} (h : ∀ n r k, Vd n r k → f n r k ≤ n * r * k) : PB f :=
  PB.w.mono h
theorem PB.add {f g : ℕ → ℕ → ℕ → ℕ} (hf : PB f) (hg : PB g) :
    PB (fun n r k => f n r k + g n r k) := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ + K₂, e₁ + e₂, fun n r k hv => ?_⟩
  have hS := one_le_lS n r k
  have a1 := pow_le_pow_add' hS e₁ e₂
  have a2 : lS n r k ^ e₂ ≤ lS n r k ^ (e₁ + e₂) := by
    rw [Nat.add_comm]; exact pow_le_pow_add' hS e₂ e₁
  calc f n r k + g n r k ≤ K₁ * (n * r * k) * lS n r k ^ e₁ + K₂ * (n * r * k) * lS n r k ^ e₂ :=
        Nat.add_le_add (h₁ n r k hv) (h₂ n r k hv)
    _ ≤ K₁ * (n * r * k) * lS n r k ^ (e₁ + e₂) + K₂ * (n * r * k) * lS n r k ^ (e₁ + e₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
    _ = (K₁ + K₂) * (n * r * k) * lS n r k ^ (e₁ + e₂) := by ring
theorem PB.mul_PG {f g : ℕ → ℕ → ℕ → ℕ} (hf : PB f) (hg : PG g) :
    PB (fun n r k => f n r k * g n r k) := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ * K₂, e₁ + e₂, fun n r k hv => ?_⟩
  calc f n r k * g n r k ≤ (K₁ * (n * r * k) * lS n r k ^ e₁) * (K₂ * lS n r k ^ e₂) :=
        Nat.mul_le_mul (h₁ n r k hv) (h₂ n r k hv)
    _ = K₁ * K₂ * (n * r * k) * lS n r k ^ (e₁ + e₂) := by ring
theorem PG.mul_PB {f g : ℕ → ℕ → ℕ → ℕ} (hf : PG f) (hg : PB g) :
    PB (fun n r k => f n r k * g n r k) :=
  (hg.mul_PG hf).mono (fun _ _ _ _ => le_of_eq (Nat.mul_comm _ _))
theorem PB.of_PG {f : ℕ → ℕ → ℕ → ℕ} (hf : PG f) : PB f := by
  obtain ⟨K, e, h⟩ := hf
  refine ⟨K, e, fun n r k hv => (h n r k hv).trans ?_⟩
  have := hv.w_pos
  calc K * lS n r k ^ e = K * 1 * lS n r k ^ e := by ring
    _ ≤ K * (n * r * k) * lS n r k ^ e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
theorem PP.mono {f g : ℕ → ℕ → ℕ → ℕ} (hg : PP g) (h : ∀ n r k, Vd n r k → f n r k ≤ g n r k) :
    PP f :=
  let ⟨K, e, hK⟩ := hg
  ⟨K, e, fun n r k hv => (h n r k hv).trans (hK n r k hv)⟩
theorem PP.const (c : ℕ) : PP (fun _ _ _ => c) := ⟨c, 0, fun _ _ _ _ => by simp⟩
theorem PP.w : PP (fun n r k => n * r * k) := ⟨1, 1, fun _ _ _ _ => by simp⟩
theorem PP.of_le_w {f : ℕ → ℕ → ℕ → ℕ} (h : ∀ n r k, Vd n r k → f n r k ≤ n * r * k) : PP f :=
  PP.w.mono h
theorem PP.add {f g : ℕ → ℕ → ℕ → ℕ} (hf : PP f) (hg : PP g) :
    PP (fun n r k => f n r k + g n r k) := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ + K₂, e₁ + e₂, fun n r k hv => ?_⟩
  have hS := hv.w_pos
  have a1 := pow_le_pow_add' hS e₁ e₂
  have a2 : (n * r * k) ^ e₂ ≤ (n * r * k) ^ (e₁ + e₂) := by
    rw [Nat.add_comm]; exact pow_le_pow_add' hS e₂ e₁
  calc f n r k + g n r k ≤ K₁ * (n * r * k) ^ e₁ + K₂ * (n * r * k) ^ e₂ :=
        Nat.add_le_add (h₁ n r k hv) (h₂ n r k hv)
    _ ≤ K₁ * (n * r * k) ^ (e₁ + e₂) + K₂ * (n * r * k) ^ (e₁ + e₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
    _ = (K₁ + K₂) * (n * r * k) ^ (e₁ + e₂) := by ring
theorem PP.mul {f g : ℕ → ℕ → ℕ → ℕ} (hf : PP f) (hg : PP g) :
    PP (fun n r k => f n r k * g n r k) := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ * K₂, e₁ + e₂, fun n r k hv => ?_⟩
  calc f n r k * g n r k ≤ (K₁ * (n * r * k) ^ e₁) * (K₂ * (n * r * k) ^ e₂) :=
        Nat.mul_le_mul (h₁ n r k hv) (h₂ n r k hv)
    _ = K₁ * K₂ * (n * r * k) ^ (e₁ + e₂) := by ring
theorem PP.pow {f : ℕ → ℕ → ℕ → ℕ} (hf : PP f) (c : ℕ) : PP (fun n r k => f n r k ^ c) := by
  induction c with
  | zero => exact (PP.const 1).mono (fun _ _ _ _ => by simp)
  | succ c ih => exact (ih.mul hf).mono (fun _ _ _ _ => by rw [pow_succ])
theorem PP.of_PB {f : ℕ → ℕ → ℕ → ℕ} (hf : PB f) : PP f := by
  obtain ⟨K, e, h⟩ := hf
  refine ⟨K * 2 ^ e, e + 1, fun n r k hv => (h n r k hv).trans ?_⟩
  have hw := hv.w_pos
  have h1 : lS n r k ≤ 2 * (n * r * k) := by have := lS_le (n := n) (r := r) (k := k); omega
  calc K * (n * r * k) * lS n r k ^ e ≤ K * (n * r * k) * (2 * (n * r * k)) ^ e :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 e)
    _ = K * 2 ^ e * (n * r * k) ^ (e + 1) := by rw [mul_pow, pow_succ]; ring
theorem PP.of_PG {f : ℕ → ℕ → ℕ → ℕ} (hf : PG f) : PP f := PP.of_PB (PB.of_PG hf)
theorem log_le_of_le_poly {x K a w : ℕ} (hx : x ≤ K * w ^ a) :
    Nat.log 2 x ≤ (Nat.size K + a) * (Nat.size w + 1) := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · rw [h0]; simp
  have hK := Nat.lt_size_self K
  have hw := Nat.lt_size_self w
  have hlt : x < 2 ^ (Nat.size K + Nat.size w * a) := by
    rw [pow_add, pow_mul]
    calc x ≤ K * w ^ a := hx
      _ < 2 ^ Nat.size K * (2 ^ Nat.size w) ^ a :=
        Nat.mul_lt_mul_of_lt_of_le hK (Nat.pow_le_pow_left hw.le a) (by positivity)
  have := Nat.log_lt_of_lt_pow (by omega) hlt
  have h2 : Nat.size K + Nat.size w * a ≤ (Nat.size K + a) * (Nat.size w + 1) := by nlinarith
  omega
theorem size_le_log (x : ℕ) : Nat.size x ≤ Nat.log 2 x + 1 :=
  Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) x)
theorem PG.log {f : ℕ → ℕ → ℕ → ℕ} (hf : PP f) : PG (fun n r k => Nat.log 2 (f n r k)) := by
  obtain ⟨K, a, h⟩ := hf
  exact ⟨Nat.size K + a, 1, fun n r k hv => by
    have := log_le_of_le_poly (h n r k hv)
    simpa [lS] using this⟩
theorem PG.size {f : ℕ → ℕ → ℕ → ℕ} (hf : PP f) : PG (fun n r k => Nat.size (f n r k)) :=
  ((PG.log hf).add (PG.const 1)).mono (fun _ _ _ _ => size_le_log _)
theorem PG.size_lt_pow {f E : ℕ → ℕ → ℕ → ℕ} (hE : PG E)
    (h : ∀ n r k, Vd n r k → f n r k < 2 ^ E n r k) : PG (fun n r k => Nat.size (f n r k)) :=
  hE.mono (fun n r k hv => Nat.size_le.mpr (h n r k hv))
theorem PP.n : PP (fun n _ _ => n) := PP.of_le_w (fun _ _ _ hv => hv.le_w.1)
theorem PP.r : PP (fun _ r _ => r) := PP.of_le_w (fun _ _ _ hv => hv.le_w.2.1)
theorem PP.k : PP (fun _ _ k => k) := PP.of_le_w (fun _ _ _ hv => hv.le_w.2.2.1)
theorem PB.n : PB (fun n _ _ => n) := PB.of_le_w (fun _ _ _ hv => hv.le_w.1)
theorem PB.nr : PB (fun n r _ => n * r) := PB.of_le_w (fun _ _ _ hv => hv.le_w.2.2.2.1)
theorem PB.rr : PB (fun _ r _ => r * r) := PB.of_le_w (fun _ _ _ hv => hv.le_w.2.2.2.2)
theorem PB.const_mul {f : ℕ → ℕ → ℕ → ℕ} (c : ℕ) (hf : PB f) : PB (fun n r k => c * f n r k) :=
  (PG.const c).mul_PB hf
theorem PG.const_mul {f : ℕ → ℕ → ℕ → ℕ} (c : ℕ) (hf : PG f) : PG (fun n r k => c * f n r k) :=
  (PG.const c).mul hf
theorem sum_size_rep (a b x y : ℕ) :
    ((List.replicate a x ++ List.replicate b y).map fun q => Nat.size q + 1).sum =
      a * (Nat.size x + 1) + b * (Nat.size y + 1) := by
  simp [List.sum_replicate]
theorem sum_size_rep1 (a x : ℕ) :
    ((List.replicate a x).map fun q => Nat.size q + 1).sum = a * (Nat.size x + 1) := by
  simp [List.sum_replicate]
end HypRecov.IMPL.TOPC

end


