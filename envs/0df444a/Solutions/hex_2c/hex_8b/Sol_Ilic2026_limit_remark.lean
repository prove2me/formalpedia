-- Prove2me | solution 1 for Ilic2026.limit_remark
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:55:49.0807+00:00
-- url     : https://prove2.me/submissions/4a75ebd9-1f8e-4ebf-ada0-275a14469303

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

open SimpleGraph

namespace Ilic2026.GLib

variable {V : Type*}

lemma dg_eq_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = G.degree v := by
  unfold dg
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

lemma dg_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dg G v = ∑ w, if G.Adj v w then (1 : ℝ) else 0 := by
  rw [dg_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter,
    Finset.natCast_card_filter]

lemma sum_darts_prod [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℝ) :
    ∑ d : G.Dart, F d.fst d.snd = ∑ v, ∑ w, if G.Adj v w then F v w else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun v w => if G.Adj v w then F v w else 0),
    ← Finset.sum_filter]
  have himg : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2)
      = Finset.univ.image (Dart.toProd : G.Dart → V × V) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨p, h⟩, rfl⟩
    · rintro ⟨d, rfl⟩
      exact d.adj
  rw [himg, Finset.sum_image (fun x _ y _ h => Dart.toProd_injective h)]

lemma sum_darts_edge2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    ∑ d : G.Dart, F d.fst d.snd = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
    (g := fun d : G.Dart => d.edge) (fun d _ => by simp) (fun d => F d.fst d.snd),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    have h : G.Adj u v := by simpa using he
    have hfib : (Finset.univ.filter fun d' : G.Dart => d'.edge = s(u, v))
        = {(⟨(u, v), h⟩ : G.Dart), (⟨(u, v), h⟩ : G.Dart).symm} :=
      Dart.edge_fiber (⟨(u, v), h⟩ : G.Dart)
    rw [hfib, Finset.sum_pair (Dart.symm_ne _).symm]
    simp only [Dart.symm_mk, Prod.swap_prod_mk, Sym2.lift_mk]
    rw [hF v u]
    ring

lemma sum_edges_eq_half [Fintype V] (G : SimpleGraph V) {_ : Fintype G.edgeSet}
    [DecidableRel G.Adj] (F : V → V → ℝ) (hF : ∀ u v, F u v = F v u) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF⟩ e
      = 1 / 2 * ∑ v, ∑ w, if G.Adj v w then F v w else 0 := by
  classical
  have h1 := sum_darts_edge2 G F hF
  have h2 := sum_darts_prod G F
  rw [← h2, h1, ← mul_assoc, show (1 : ℝ) / 2 * 2 = 1 by norm_num, one_mul]
  congr!

/-! ### Adjacency in `Gskm` -/

section Adj
variable {s k m : ℕ}

lemma adj_iff (a b : GV s k m) :
    (Gskm s k m).Adj a b ↔ a ≠ b ∧ (gRel s k m a b ∨ gRel s k m b a) :=
  SimpleGraph.fromRel_adj _ _ _

@[simp] lemma adj_CC (c c' : Fin s × Fin k) :
    (Gskm s k m).Adj (.inl c) (.inl c') ↔ c ≠ c' := by
  simp [adj_iff, gRel]

@[simp] lemma adj_CB (c : Fin s × Fin k) (b : Fin s × Fin m) :
    (Gskm s k m).Adj (.inl c) (.inr (.inl b)) ↔ c.1 = b.1 := by
  simp [adj_iff, gRel]

@[simp] lemma adj_CP (c : Fin s × Fin k) (p : Fin s × Fin m) :
    ¬ (Gskm s k m).Adj (.inl c) (.inr (.inr p)) := by
  simp [adj_iff, gRel]

@[simp] lemma adj_BC (b : Fin s × Fin m) (c : Fin s × Fin k) :
    (Gskm s k m).Adj (.inr (.inl b)) (.inl c) ↔ c.1 = b.1 := by
  simp [adj_iff, gRel]

@[simp] lemma adj_BB (b b' : Fin s × Fin m) :
    (Gskm s k m).Adj (.inr (.inl b)) (.inr (.inl b')) ↔ b ≠ b' ∧ b.1 = b'.1 := by
  simp only [adj_iff, gRel, ne_eq, Sum.inr.injEq, Sum.inl.injEq]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Or.inl h2⟩

@[simp] lemma adj_BP (b p : Fin s × Fin m) :
    (Gskm s k m).Adj (.inr (.inl b)) (.inr (.inr p)) ↔ b = p := by
  simp [adj_iff, gRel]

@[simp] lemma adj_PC (p : Fin s × Fin m) (c : Fin s × Fin k) :
    ¬ (Gskm s k m).Adj (.inr (.inr p)) (.inl c) := by
  simp [adj_iff, gRel]

@[simp] lemma adj_PB (p b : Fin s × Fin m) :
    (Gskm s k m).Adj (.inr (.inr p)) (.inr (.inl b)) ↔ b = p := by
  simp [adj_iff, gRel]

@[simp] lemma adj_PP (p p' : Fin s × Fin m) :
    ¬ (Gskm s k m).Adj (.inr (.inr p)) (.inr (.inr p')) := by
  simp [adj_iff, gRel]

end Adj

/-! ### Counting lemmas -/

lemma sum_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) (r : ℝ) :
    ∑ x : α, (if a ≠ x then r else 0) = ((Fintype.card α - 1 : ℕ) : ℝ) * r := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [show (Finset.univ.filter fun x : α => a ≠ x) = Finset.univ.erase a by
    ext x; simp [eq_comm]]
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

lemma sum_fst_eq {s m : ℕ} (i : Fin s) (r : ℝ) :
    ∑ b : Fin s × Fin m, (if i = b.1 then r else 0) = (m : ℝ) * r := by
  have h : ∑ b : Fin s × Fin m, (if i = b.1 then r else 0)
      = ∑ x : Fin s, ∑ _y : Fin m, (if i = x then r else 0) :=
    Fintype.sum_prod_type' (fun (x : Fin s) (_ : Fin m) => if i = x then r else 0)
  rw [h]
  simp

lemma sum_fst_eq' {s m : ℕ} (i : Fin s) (r : ℝ) :
    ∑ b : Fin s × Fin m, (if b.1 = i then r else 0) = (m : ℝ) * r := by
  rw [← sum_fst_eq (m := m) i r]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [eq_comm]

lemma sum_ne_fst_eq {s m : ℕ} (b : Fin s × Fin m) (r : ℝ) :
    ∑ b' : Fin s × Fin m, (if b ≠ b' ∧ b.1 = b'.1 then r else 0)
      = ((m - 1 : ℕ) : ℝ) * r := by
  obtain ⟨i, j⟩ := b
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · have := sum_ne j r
    simp only [Fintype.card_fin] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp [Prod.ext_iff]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ => ?_
    simp [Ne.symm hi']
  · simp

/-! ### Degrees in `Gskm` -/

section Deg
variable {s k m : ℕ}

lemma dg_C (c : Fin s × Fin k) :
    dg (Gskm s k m) (.inl c) = ((s * k - 1 + m : ℕ) : ℝ) := by
  classical
  rw [dg_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [adj_CC, adj_CB, adj_CP, if_false, Finset.sum_const_zero, add_zero]
  rw [sum_ne, sum_fst_eq]
  simp

lemma dg_B (b : Fin s × Fin m) :
    dg (Gskm s k m) (.inr (.inl b)) = (m : ℝ) + k := by
  classical
  rw [dg_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [adj_BC, adj_BB, adj_BP]
  rw [sum_ne_fst_eq, Finset.sum_ite_eq]
  have h1 : ∑ c : Fin s × Fin k, (if c.1 = b.1 then (1 : ℝ) else 0) = (k : ℝ) * 1 := by
    rw [← sum_fst_eq (m := k) b.1 1]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [eq_comm]
  rw [h1]
  have hm : 1 ≤ m := by
    have := b.2.isLt
    omega
  simp only [Finset.mem_univ, if_true, mul_one]
  push_cast [Nat.cast_sub hm]
  ring

lemma dg_P (p : Fin s × Fin m) :
    dg (Gskm s k m) (.inr (.inr p)) = 1 := by
  classical
  rw [dg_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [adj_PC, adj_PB, adj_PP, if_false, Finset.sum_const_zero, add_zero, zero_add]
  simp

end Deg

/-! ### The Randić index of `Gskm` -/

lemma gskm_formula (s k m : ℕ) :
    Ilic2026.randic (Gskm s k m) =
      (s * k : ℝ) * ((s * k - 1 : ℕ) : ℝ) / (2 * ((s * k - 1 + m : ℕ) : ℝ))
      + (s * k * m : ℝ) / Real.sqrt (((s * k - 1 + m : ℕ) : ℝ) * (m + k))
      + (s * m : ℝ) * ((m - 1 : ℕ) : ℝ) / (2 * (m + k))
      + (s * m : ℝ) / Real.sqrt (m + k) := by
  classical
  unfold Ilic2026.randic
  rw [sum_edges_eq_half (Gskm s k m) (fun u v => 1 / Real.sqrt (dg _ u * dg _ v))
    (fun u v => by simp only [mul_comm])]
  simp only [Fintype.sum_sum_type]
  simp only [adj_CC, adj_CB, adj_CP, adj_BC, adj_BB, adj_BP, adj_PC, adj_PB, adj_PP,
    dg_C, dg_B, dg_P, if_false, Finset.sum_const_zero, add_zero, zero_add]
  simp only [sum_ne, sum_fst_eq, sum_fst_eq', sum_ne_fst_eq, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have hC : (0 : ℝ) ≤ ((s * k - 1 + m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ (m : ℝ) + k := by positivity
  rw [Real.sqrt_mul_self hC, Real.sqrt_mul_self hB, mul_one, one_mul,
    mul_comm ((m : ℝ) + k) ((s * k - 1 + m : ℕ) : ℝ)]
  generalize ((s * k - 1 + m : ℕ) : ℝ) = dC
  generalize ((s * k - 1 : ℕ) : ℝ) = a
  generalize ((m - 1 : ℕ) : ℝ) = b
  generalize (m : ℝ) + k = B
  push_cast
  ring

/-- The formula for `Gsk s k = Gskm s k (3k)` with explicit real parameters. -/
lemma gsk_formula (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    Ilic2026.randic (Gsk s k) =
      (s * k : ℝ) * ((s : ℝ) * k - 1) / (2 * ((s : ℝ) * k - 1 + 3 * k))
      + (s * k : ℝ) * (3 * k) / Real.sqrt (((s : ℝ) * k - 1 + 3 * k) * (4 * k))
      + (s : ℝ) * (3 * k) * (3 * k - 1) / (2 * (4 * k))
      + (s : ℝ) * (3 * k) / Real.sqrt (4 * k) := by
  have h := gskm_formula s k (3 * k)
  have hsk : 1 ≤ s * k := Nat.mul_pos hs hk
  have e1 : ((s * k - 1 : ℕ) : ℝ) = (s : ℝ) * k - 1 := by
    rw [Nat.cast_sub hsk]; push_cast; ring
  have e2 : ((s * k - 1 + 3 * k : ℕ) : ℝ) = (s : ℝ) * k - 1 + 3 * k := by
    rw [Nat.cast_add, e1]; push_cast; ring
  have e3 : ((3 * k - 1 : ℕ) : ℝ) = 3 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e4 : ((3 * k : ℕ) : ℝ) + k = 4 * (k : ℝ) := by push_cast; ring
  have e5 : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by push_cast; ring
  unfold Gsk
  rw [h, e1, e2, e3, e4, e5]

/-- The analytic estimate behind `Gsk_randic_lt`. -/
lemma gsk_randic_lt (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (h : 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12) :
    Ilic2026.randic (Gsk s k) < 7 * (s * k : ℝ) / 4 := by
  have hS : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [gsk_formula s k hs hk]
  generalize (s : ℝ) = S at *
  generalize (k : ℝ) = K at *
  have hrs : 0 < Real.sqrt S := Real.sqrt_pos.mpr (by linarith)
  have hrk : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by linarith)
  have hrs2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt (by linarith)
  have hrk2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by linarith)
  have hT : 1 ≤ S * K := by nlinarith
  have ha : 0 < S * K - 1 + 3 * K := by linarith
  have t1 : S * K * (S * K - 1) / (2 * (S * K - 1 + 3 * K)) < S * K / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have t2 : S * (3 * K) * (3 * K - 1) / (2 * (4 * K)) < 9 * (S * K) / 8 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h4 : Real.sqrt (4 * K) = 2 * Real.sqrt K := by
    rw [show (4 : ℝ) * K = (2 * Real.sqrt K) ^ 2 by rw [mul_pow, hrk2]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have t4 : S * (3 * K) / Real.sqrt (4 * K) = 3 / 2 * (S * K) * (1 / Real.sqrt K) := by
    rw [h4]; field_simp
  have h3 : 2 * K * Real.sqrt S ≤ Real.sqrt ((S * K - 1 + 3 * K) * (4 * K)) := by
    rw [Real.le_sqrt' (by positivity)]
    rw [mul_pow, mul_pow, hrs2]
    nlinarith
  have t3 : S * K * (3 * K) / Real.sqrt ((S * K - 1 + 3 * K) * (4 * K))
      ≤ 3 / 2 * (S * K) * (1 / Real.sqrt S) := by
    calc S * K * (3 * K) / Real.sqrt ((S * K - 1 + 3 * K) * (4 * K))
        ≤ S * K * (3 * K) / (2 * K * Real.sqrt S) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h3
      _ = 3 / 2 * (S * K) * (1 / Real.sqrt S) := by field_simp
  have h5 : 3 / 2 * (S * K) * (1 / Real.sqrt S) + 3 / 2 * (S * K) * (1 / Real.sqrt K)
      ≤ S * K / 8 := by
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 3 / 2 * (S * K))
    linarith
  linarith

/-! ### Connectivity and claw-freeness of `Gskm` -/

lemma gskm_connected (s k m : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) : (Gskm s k m).Connected := by
  let c0 : Fin s × Fin k := (⟨0, hs⟩, ⟨0, hk⟩)
  have hC : ∀ c : Fin s × Fin k, (Gskm s k m).Reachable (.inl c0) (.inl c) := by
    intro c
    by_cases h : c0 = c
    · rw [h]
    · exact ((adj_CC _ _).mpr h).reachable
  have hB : ∀ b : Fin s × Fin m, (Gskm s k m).Reachable (.inl c0) (.inr (.inl b)) := by
    intro b
    have h1 : (Gskm s k m).Adj (.inl (b.1, ⟨0, hk⟩)) (.inr (.inl b)) := (adj_CB _ _).mpr rfl
    exact (hC _).trans h1.reachable
  have hP : ∀ p : Fin s × Fin m, (Gskm s k m).Reachable (.inl c0) (.inr (.inr p)) := by
    intro p
    have h1 : (Gskm s k m).Adj (.inr (.inl p)) (.inr (.inr p)) := (adj_BP _ _).mpr rfl
    exact (hB _).trans h1.reachable
  have hall : ∀ v, (Gskm s k m).Reachable (.inl c0) v := by
    rintro (c | b | p)
    · exact hC c
    · exact hB b
    · exact hP p
  rw [connected_iff]
  exact ⟨fun u v => (hall u).symm.trans (hall v), ⟨.inl c0⟩⟩

lemma gskm_clawFree (s k m : ℕ) : IsClawFree (Gskm s k m) := by
  intro x a b c hxa hxb hxc hab hac hbc
  rcases x with x | x | x <;> rcases a with a | a | a <;> rcases b with b | b | b <;>
    rcases c with c | c | c <;>
    simp only [adj_CC, adj_CB, adj_CP, adj_BC, adj_BB, adj_BP, adj_PC, adj_PB, adj_PP,
      ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true] at * <;>
    grind

end Ilic2026.GLib


open SimpleGraph Ilic2026 Ilic2026.GLib Filter Topology

namespace Ilic2026.GLib

/-- The exact value of `R(G_{k,k,m}) / |V|` for `k, m ≥ 1`, split into four terms. -/
lemma ratio_formula (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Ilic2026.randic (Gskm k k m) / Nat.card (GV k k m)
      = (1 - (1 / (k : ℝ)) ^ 2)
          / (2 * (1 - (1 / (k : ℝ)) ^ 2 + (m : ℝ) / k * (1 / (k : ℝ)))) / (1 + 2 * ((m : ℝ) / k))
        + (m : ℝ) / k * ((m : ℝ) / k - 1 / (k : ℝ)) / (2 * ((m : ℝ) / k + 1))
            / (1 + 2 * ((m : ℝ) / k))
        + ((k : ℝ) * k * m / Real.sqrt (((k : ℝ) * k - 1 + m) * (m + k))
              / ((k : ℝ) * k + 2 * k * m)
            + (k : ℝ) * m / Real.sqrt ((m : ℝ) + k) / ((k : ℝ) * k + 2 * k * m)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hkk : 1 ≤ k * k := Nat.mul_pos hk hk
  have e1 : ((k * k - 1 : ℕ) : ℝ) = (k : ℝ) * k - 1 := by
    rw [Nat.cast_sub hkk]; push_cast; ring
  have e2 : ((k * k - 1 + m : ℕ) : ℝ) = (k : ℝ) * k - 1 + m := by
    rw [Nat.cast_add, e1]
  have e3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm]; push_cast; ring
  have hcard : (Nat.card (GV k k m) : ℝ) = (k : ℝ) * k + 2 * k * m := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [gskm_formula, e1, e2, e3, hcard]
  generalize (k : ℝ) = K at *
  generalize (m : ℝ) = M at *
  have hK0 : K ≠ 0 := by linarith
  have hKK : 1 ≤ K * K := by nlinarith
  have hA : K * K - 1 + M ≠ 0 := by linarith
  have hB : M + K ≠ 0 := by linarith
  have hN : K * K + 2 * K * M ≠ 0 := by nlinarith
  have hN' : K + 2 * M ≠ 0 := by linarith
  have f1 : 1 - (1 / K) ^ 2 + M / K * (1 / K) = (K * K - 1 + M) / (K * K) := by
    field_simp
  have f2 : 1 + 2 * (M / K) = (K + 2 * M) / K := by
    field_simp
  have f3 : 1 - (1 / K) ^ 2 = (K * K - 1) / (K * K) := by
    field_simp
  have f4 : M / K - 1 / K = (M - 1) / K := by
    field_simp
  have f5 : M / K + 1 = (M + K) / K := by
    field_simp
  rw [f1, f2, f3, f4, f5]
  rw [add_div, add_div, add_div]
  have g1 : K * K * (K * K - 1) / (2 * (K * K - 1 + M)) / (K * K + 2 * K * M)
      = (K * K - 1) / (K * K) / (2 * ((K * K - 1 + M) / (K * K))) / ((K + 2 * M) / K) := by
    field_simp
  have g3 : K * M * (M - 1) / (2 * (M + K)) / (K * K + 2 * K * M)
      = M / K * ((M - 1) / K) / (2 * ((M + K) / K)) / ((K + 2 * M) / K) := by
    field_simp
  rw [g1, g3]
  ring

end Ilic2026.GLib

open Ilic2026.GLib

theorem solution (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun k : ℕ => Ilic2026.randic (Gskm k k ⌈c * k⌉₊) / Nat.card (GV k k ⌈c * k⌉₊))
      Filter.atTop (nhds ((c ^ 2 + c + 1) / (2 * (c + 1) * (2 * c + 1)))) := by
  -- the basic sequences
  have hu : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hw : Tendsto (fun k : ℕ => 1 / Real.sqrt (k : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h
  have hx : Tendsto (fun k : ℕ => ((⌈c * k⌉₊ : ℕ) : ℝ) / k) atTop (𝓝 c) := by
    have hupper : Tendsto (fun k : ℕ => c + 1 / (k : ℝ)) atTop (𝓝 (c + 0)) :=
      tendsto_const_nhds.add hu
    rw [add_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hK : (0 : ℝ) < k := by exact_mod_cast hk
      rw [le_div_iff₀ hK]
      exact Nat.le_ceil _
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hK : (0 : ℝ) < k := by exact_mod_cast hk
      have h1 : ((⌈c * k⌉₊ : ℕ) : ℝ) < c * k + 1 := Nat.ceil_lt_add_one (by positivity)
      rw [div_le_iff₀ hK]
      have : (c + 1 / (k : ℝ)) * k = c * k + 1 := by field_simp
      linarith
  -- the two rational terms
  have h1 : Tendsto (fun k : ℕ => (1 - (1 / (k : ℝ)) ^ 2)
        / (2 * (1 - (1 / (k : ℝ)) ^ 2 + ((⌈c * k⌉₊ : ℕ) : ℝ) / k * (1 / (k : ℝ))))
        / (1 + 2 * (((⌈c * k⌉₊ : ℕ) : ℝ) / k))) atTop
      (𝓝 ((1 - (0 : ℝ) ^ 2) / (2 * (1 - (0 : ℝ) ^ 2 + c * 0)) / (1 + 2 * c))) :=
    ((tendsto_const_nhds.sub (hu.pow 2)).div
      (tendsto_const_nhds.mul ((tendsto_const_nhds.sub (hu.pow 2)).add (hx.mul hu)))
      (by norm_num)).div (tendsto_const_nhds.add (tendsto_const_nhds.mul hx)) (by positivity)
  have h3 : Tendsto (fun k : ℕ => ((⌈c * k⌉₊ : ℕ) : ℝ) / k
        * (((⌈c * k⌉₊ : ℕ) : ℝ) / k - 1 / (k : ℝ)) / (2 * (((⌈c * k⌉₊ : ℕ) : ℝ) / k + 1))
        / (1 + 2 * (((⌈c * k⌉₊ : ℕ) : ℝ) / k))) atTop
      (𝓝 (c * (c - 0) / (2 * (c + 1)) / (1 + 2 * c))) :=
    ((hx.mul (hx.sub hu)).div (tendsto_const_nhds.mul (hx.add tendsto_const_nhds))
      (by positivity)).div (tendsto_const_nhds.add (tendsto_const_nhds.mul hx)) (by positivity)
  -- the two square-root terms tend to zero
  have h24 : Tendsto (fun k : ℕ =>
      ((k : ℝ) * k * ((⌈c * k⌉₊ : ℕ) : ℝ)
          / Real.sqrt (((k : ℝ) * k - 1 + ((⌈c * k⌉₊ : ℕ) : ℝ)) * (((⌈c * k⌉₊ : ℕ) : ℝ) + k))
          / ((k : ℝ) * k + 2 * k * ((⌈c * k⌉₊ : ℕ) : ℝ))
        + (k : ℝ) * ((⌈c * k⌉₊ : ℕ) : ℝ) / Real.sqrt (((⌈c * k⌉₊ : ℕ) : ℝ) + k)
          / ((k : ℝ) * k + 2 * k * ((⌈c * k⌉₊ : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ =>
        2 * (((⌈c * k⌉₊ : ℕ) : ℝ) / k * (1 / Real.sqrt (k : ℝ)))) atTop (𝓝 (2 * (c * 0))) :=
      tendsto_const_nhds.mul (hx.mul hw)
    rw [mul_zero, mul_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hM : (0 : ℝ) ≤ ((⌈c * k⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
      have hN : (0 : ℝ) ≤ (k : ℝ) * k + 2 * k * ((⌈c * k⌉₊ : ℕ) : ℝ) := by positivity
      have hKM : (0 : ℝ) ≤ (k : ℝ) * k * ((⌈c * k⌉₊ : ℕ) : ℝ) := by positivity
      exact add_nonneg (div_nonneg (div_nonneg hKM (Real.sqrt_nonneg _)) hN)
        (div_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)) hN)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hm : 1 ≤ ⌈c * k⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
      have hM : (1 : ℝ) ≤ ((⌈c * k⌉₊ : ℕ) : ℝ) := by exact_mod_cast hm
      generalize ((⌈c * k⌉₊ : ℕ) : ℝ) = M at *
      generalize (k : ℝ) = K at *
      have hK0 : 0 < K := by linarith
      have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK0
      have hsK2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0.le
      have hKK : 1 ≤ K * K := by nlinarith
      have hs1 : K * Real.sqrt K ≤ Real.sqrt ((K * K - 1 + M) * (M + K)) := by
        rw [Real.le_sqrt' (by positivity), mul_pow, hsK2]
        have h1 : K ^ 2 ≤ K * K - 1 + M := by nlinarith
        have h2 : K ≤ M + K := by linarith
        calc K ^ 2 * K ≤ (K * K - 1 + M) * K := by gcongr
          _ ≤ (K * K - 1 + M) * (M + K) := by
            apply mul_le_mul_of_nonneg_left h2
            nlinarith
      have hs2 : Real.sqrt K ≤ Real.sqrt (M + K) := Real.sqrt_le_sqrt (by linarith)
      have hn : K * K ≤ K * K + 2 * K * M := by nlinarith
      have b1 : K * K * M / Real.sqrt ((K * K - 1 + M) * (M + K)) / (K * K + 2 * K * M)
          ≤ M / K * (1 / Real.sqrt K) := by
        calc K * K * M / Real.sqrt ((K * K - 1 + M) * (M + K)) / (K * K + 2 * K * M)
            ≤ K * K * M / (K * Real.sqrt K) / (K * K) := by gcongr
          _ = M / K * (1 / Real.sqrt K) := by field_simp
      have b2 : K * M / Real.sqrt (M + K) / (K * K + 2 * K * M)
          ≤ M / K * (1 / Real.sqrt K) := by
        calc K * M / Real.sqrt (M + K) / (K * K + 2 * K * M)
            ≤ K * M / Real.sqrt K / (K * K) := by gcongr
          _ = M / K * (1 / Real.sqrt K) := by field_simp
      linarith
  have hsum := (h1.add h3).add h24
  have hval : (1 - (0 : ℝ) ^ 2) / (2 * (1 - (0 : ℝ) ^ 2 + c * 0)) / (1 + 2 * c)
      + c * (c - 0) / (2 * (c + 1)) / (1 + 2 * c) + 0
      = (c ^ 2 + c + 1) / (2 * (c + 1) * (2 * c + 1)) := by
    field_simp
    ring
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hm : 1 ≤ ⌈c * k⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]
    have hK : (0 : ℝ) < k := by exact_mod_cast hk
    positivity)
  exact (ratio_formula k ⌈c * k⌉₊ hk hm).symm
