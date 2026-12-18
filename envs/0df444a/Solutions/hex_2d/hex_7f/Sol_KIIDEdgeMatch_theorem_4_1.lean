-- Prove2me | solution 1 for KIIDEdgeMatch.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:05:53.317548+00:00
-- url     : https://prove2.me/submissions/2918e4d1-0e2f-4530-a371-71f3d8246d1b

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_31.hex_71.Def_KIIDEdgeMatch_Core_OnlineAlg
import Definitions.hex_8c.hex_46.Def_KIIDEdgeMatch_Hard_K4
namespace KIIDEdgeMatch

open Classical

namespace K4Calc

def pa : Fin 3 → K4Edge := ![⟨s(0,1), by decide⟩, ⟨s(0,2), by decide⟩, ⟨s(0,3), by decide⟩]
def pb : Fin 3 → K4Edge := ![⟨s(2,3), by decide⟩, ⟨s(1,3), by decide⟩, ⟨s(1,2), by decide⟩]
def good (T : Finset K4Edge) : Prop := ∀ i, ¬ (pa i ∈ T ∧ pb i ∈ T)
instance : DecidablePred good := fun T => by unfold good; infer_instance
def tcount (T : Finset K4Edge) : ℕ := (Finset.univ.filter fun i : Fin 3 => pa i ∈ T ∨ pb i ∈ T).card

def wc : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, t => t * wc k t + 2 * (3 - t) * wc k (t + 1)

def W (k : ℕ) (T : Finset K4Edge) : ℕ := if good T then wc k (tcount T) else 0

theorem W_succ (k : ℕ) : ∀ T : Finset K4Edge, W (k + 1) T = ∑ e, W k (insert e T) := by
  have key : ∀ T : Finset K4Edge, good T →
     (Finset.univ.filter fun e => insert e T = T).card = tcount T ∧
     (Finset.univ.filter fun e => good (insert e T) ∧ insert e T ≠ T).card = 2 * (3 - tcount T) ∧
     (∀ e, good (insert e T) → insert e T ≠ T → tcount (insert e T) = tcount T + 1) := by decide
  have bad : ∀ T : Finset K4Edge, ¬ good T → ∀ e, ¬ good (insert e T) := by decide
  intro T
  by_cases hT : good T
  · obtain ⟨h1, h2, h3⟩ := key T hT
    have hsplit : ∀ e, W k (insert e T) =
        (if insert e T = T then wc k (tcount T) else 0) +
        (if good (insert e T) ∧ insert e T ≠ T then wc k (tcount T + 1) else 0) := by
      intro e
      unfold W
      by_cases he : insert e T = T
      · rw [he]; simp [hT]
      · by_cases hg : good (insert e T)
        · simp [hg, he, h3 e hg he]
        · simp [hg, he]
    rw [Finset.sum_congr rfl (fun e _ => hsplit e), Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, h1, h2]
    simp [W, hT, wc]
  · simp [W, hT, bad T hT]

theorem image_cons {k : ℕ} (e : K4Edge) (ω : Fin k → K4Edge) :
    Finset.univ.image (Fin.cons e ω : Fin (k + 1) → K4Edge) = insert e (Finset.univ.image ω) := by
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

theorem sum_good (k : ℕ) : ∀ T : Finset K4Edge,
    (∑ ω : Fin k → K4Edge, (if good (T ∪ Finset.univ.image ω) then 1 else 0 : ℕ)) = W k T := by
  induction k with
  | zero =>
    intro T
    simp [W, wc]
  | succ k ih =>
    intro T
    rw [W_succ, ← (Fin.consEquiv fun _ => K4Edge).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← ih (insert e T)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    show (if good (T ∪ Finset.univ.image (Fin.cons e ω : Fin (k+1) → K4Edge)) then 1 else 0 : ℕ) = _
    rw [image_cons, Finset.union_insert, Finset.insert_union]

theorem count_good : (∑ ω : Fin 6 → K4Edge, (if good (Finset.univ.image ω) then 1 else 0 : ℕ)) = 5070 := by
  have := sum_good 6 ∅
  simp only [Finset.empty_union] at this
  rw [this]; decide


theorem card_K4Edge : Fintype.card K4Edge = 6 := by
  rw [Fintype.card_congr (Equiv.refl _)]; decide

theorem opt_ge (ω : Fin 6 → K4Edge) :
    (2 : ℝ) - (if good (Finset.univ.image ω) then 1 else 0) ≤ (K4.opt ω : ℝ) := by
  have hle : ∀ M : Finset K4Edge, M ⊆ Finset.univ.image ω →
      EdmondsMatching65.Polyhedron.IsMatching K4.toGraph M → M.card ≤ K4.opt ω := by
    intro M hM hm
    unfold TypeGraph.opt
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by convert hM), hm⟩)
  by_cases hg : good (Finset.univ.image ω)
  · rw [if_pos hg]
    have h1 := hle {ω 0} (by simp) (by
      intro e he f hf hef
      simp only [Finset.mem_singleton] at he hf
      exact absurd (he.trans hf.symm) hef)
    simp only [Finset.card_singleton] at h1
    have h1' : (1 : ℝ) ≤ K4.opt ω := by exact_mod_cast h1
    linarith
  · rw [if_neg hg]
    unfold good at hg
    push_neg at hg
    obtain ⟨i, hai, hbi⟩ := hg
    have hm : ∀ i, EdmondsMatching65.Polyhedron.IsMatching K4.toGraph {pa i, pb i} := by
      unfold EdmondsMatching65.Polyhedron.IsMatching
      decide
    have hc : ∀ i, ({pa i, pb i} : Finset K4Edge).card = 2 := by decide
    have h2 := hle {pa i, pb i} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hai
      · exact hbi) (hm i)
    rw [hc i] at h2
    have h2' : (2 : ℝ) ≤ K4.opt ω := by exact_mod_cast h2
    linarith

theorem expOpt_ge : (14707 / 7776 : ℝ) ≤ K4.expOpt := by
  unfold TypeGraph.expOpt expect
  have hm : K4.m = 6 := card_K4Edge
  rw [hm, card_K4Edge]
  have hsum : (∑ ω : Fin 6 → K4Edge, ((2 : ℝ) - (if good (Finset.univ.image ω) then 1 else 0)))
      ≤ ∑ ω : Fin 6 → K4Edge, (K4.opt ω : ℝ) := Finset.sum_le_sum fun ω _ => opt_ge ω
  have hc : (∑ ω : Fin 6 → K4Edge, ((2 : ℝ) - (if good (Finset.univ.image ω) then 1 else 0)))
      = 2 * 46656 - 5070 := by
    rw [Finset.sum_sub_distrib]
    have := count_good
    have h2 : (∑ ω : Fin 6 → K4Edge, (if good (Finset.univ.image ω) then 1 else 0 : ℝ)) = 5070 := by
      exact_mod_cast this
    rw [h2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_K4Edge, Fintype.card_fin]
    norm_num
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-! ### The online side -/

def fc (S : Finset (Fin 4)) : ℕ :=
  (Finset.univ.filter fun e : K4Edge => ∀ v : Fin 4, v ∈ e.1 → v ∉ S).card

noncomputable def U (r : ℕ) (S : Finset (Fin 4)) : ℝ :=
  if S = ∅ then (if r = 0 then 0 else 2 - (5 / 6 : ℝ) ^ (r - 1)) else 1 - (1 - (fc S : ℝ) / 6) ^ r

noncomputable def Sh (h : List (K4Edge × Bool)) : Finset (Fin 4) :=
  Finset.univ.filter fun v => v ∈ K4.histMatched h

theorem mem_Sh (h : List (K4Edge × Bool)) (v : Fin 4) : v ∈ Sh h ↔ v ∈ K4.histMatched h := by
  simp [Sh]

theorem mem_hist_append (h : List (K4Edge × Bool)) (e : K4Edge) (b : Bool) (v : Fin 4) :
    v ∈ K4.histMatched (h ++ [(e, b)]) ↔ v ∈ K4.histMatched h ∨ (b = true ∧ v ∈ e.1) := by
  simp only [TypeGraph.histMatched, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨p, hp | rfl, h1, h2⟩
    · exact Or.inl ⟨p, hp, h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨p, hp, h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨p, Or.inl hp, h1, h2⟩
    · exact ⟨(e, b), Or.inr rfl, h1, h2⟩

theorem Sh_false (h : List (K4Edge × Bool)) (e : K4Edge) : Sh (h ++ [(e, false)]) = Sh h := by
  ext v; simp [mem_Sh, mem_hist_append]

theorem Sh_true (h : List (K4Edge × Bool)) (e : K4Edge) :
    Sh (h ++ [(e, true)]) = Finset.univ.filter fun v => v ∈ Sh h ∨ v ∈ e.1 := by
  ext v; simp [mem_Sh, mem_hist_append]

theorem canMatch_iff (h : List (K4Edge × Bool)) (e : K4Edge) :
    K4.CanMatch h e ↔ ∀ v : Fin 4, v ∈ e.1 → v ∉ Sh h := by
  simp only [TypeGraph.CanMatch, mem_Sh]
  rfl

theorem fc_full : ∀ S : Finset (Fin 4), ∀ e : K4Edge, S ≠ ∅ → (∀ v : Fin 4, v ∈ e.1 → v ∉ S) →
    fc (Finset.univ.filter fun v => v ∈ S ∨ v ∈ e.1) = 0 := by
  unfold fc; decide

theorem fc_one : ∀ e : K4Edge, fc (Finset.univ.filter fun v => v ∈ (∅ : Finset (Fin 4)) ∨ v ∈ e.1) = 1 ∧
    (Finset.univ.filter fun v => v ∈ (∅ : Finset (Fin 4)) ∨ v ∈ e.1) ≠ ∅ := by
  unfold fc; decide

theorem ne_empty_of : ∀ S : Finset (Fin 4), ∀ e : K4Edge,
    (Finset.univ.filter fun v => v ∈ S ∨ v ∈ e.1) ≠ ∅ := by decide

theorem fc_le (S : Finset (Fin 4)) : fc S ≤ 6 := by
  unfold fc
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, card_K4Edge])

theorem U_le_one (r : ℕ) (S : Finset (Fin 4)) (hS : S ≠ ∅) : U r S ≤ 1 := by
  unfold U
  rw [if_neg hS]
  have h0 : (0 : ℝ) ≤ 1 - (fc S : ℝ) / 6 := by
    have : (fc S : ℝ) ≤ 6 := by exact_mod_cast fc_le S
    linarith
  have := pow_nonneg h0 r
  linarith

theorem U_empty_le (r : ℕ) : U r ∅ ≤ 2 - (5 / 6 : ℝ) ^ r := by
  unfold U
  simp only [if_true]
  rcases r with _ | r
  · norm_num
  · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    have : (5 / 6 : ℝ) ^ (r + 1) ≤ (5 / 6) ^ r := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith

theorem alg_le (A : OnlineAlg K4Edge) : ∀ r h, K4.algValue A r h ≤ U r (Sh h) := by
  intro r
  induction r with
  | zero =>
    intro h
    simp only [TypeGraph.algValue, U]
    split_ifs <;> simp
  | succ r ih =>
    intro h
    simp only [TypeGraph.algValue]
    rw [card_K4Edge]
    by_cases hS : Sh h = ∅
    · -- nothing matched yet: every edge is free
      have hterm : ∀ e : K4Edge, (1 / ((6 : ℕ) : ℝ)) *
          (if K4.CanMatch h e then
            A.prob h e * (1 + K4.algValue A r (h ++ [(e, true)])) +
              (1 - A.prob h e) * K4.algValue A r (h ++ [(e, false)])
          else K4.algValue A r (h ++ [(e, false)])) ≤ (1 / 6) * (2 - (5 / 6 : ℝ) ^ r) := by
        intro e
        have hc : K4.CanMatch h e := by
          rw [canMatch_iff, hS]; simp
        rw [if_pos hc]
        have hsel : K4.algValue A r (h ++ [(e, true)]) ≤ 1 - (5 / 6 : ℝ) ^ r := by
          have := ih (h ++ [(e, true)])
          rw [Sh_true, hS] at this
          obtain ⟨h1, h2⟩ := fc_one e
          unfold U at this
          rw [if_neg h2, h1] at this
          convert this using 2; norm_num
        have hrej : K4.algValue A r (h ++ [(e, false)]) ≤ 2 - (5 / 6 : ℝ) ^ r := by
          have := ih (h ++ [(e, false)])
          rw [Sh_false, hS] at this
          exact this.trans (U_empty_le r)
        have hp0 := A.prob_nonneg h e
        have hp1 := A.prob_le_one h e
        have : A.prob h e * (1 + K4.algValue A r (h ++ [(e, true)])) +
            (1 - A.prob h e) * K4.algValue A r (h ++ [(e, false)]) ≤ 2 - (5 / 6 : ℝ) ^ r := by
          nlinarith
        push_cast
        linarith
      refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
      rw [Finset.sum_const, Finset.card_univ, card_K4Edge, hS]
      unfold U
      simp
    · -- something is matched: at most one more edge can be selected
      set u := U r (Sh h) with hu
      have hu1 : u ≤ 1 := U_le_one r _ hS
      have hterm : ∀ e : K4Edge, (1 / ((6 : ℕ) : ℝ)) *
          (if K4.CanMatch h e then
            A.prob h e * (1 + K4.algValue A r (h ++ [(e, true)])) +
              (1 - A.prob h e) * K4.algValue A r (h ++ [(e, false)])
          else K4.algValue A r (h ++ [(e, false)])) ≤
          (1 / 6) * (if (∀ v : Fin 4, v ∈ e.1 → v ∉ Sh h) then 1 else u) := by
        intro e
        have hrej : K4.algValue A r (h ++ [(e, false)]) ≤ u := by
          have := ih (h ++ [(e, false)]); rwa [Sh_false] at this
        by_cases hc : K4.CanMatch h e
        · have hc' := (canMatch_iff h e).mp hc
          rw [if_pos hc, if_pos hc']
          have hsel : K4.algValue A r (h ++ [(e, true)]) ≤ 0 := by
            have := ih (h ++ [(e, true)])
            rw [Sh_true] at this
            unfold U at this
            rw [if_neg (ne_empty_of _ e), fc_full _ e hS hc'] at this
            simpa using this
          have hp0 := A.prob_nonneg h e
          have hp1 := A.prob_le_one h e
          have : A.prob h e * (1 + K4.algValue A r (h ++ [(e, true)])) +
              (1 - A.prob h e) * K4.algValue A r (h ++ [(e, false)]) ≤ 1 := by nlinarith
          push_cast; linarith
        · have hc' : ¬ ∀ v : Fin 4, v ∈ e.1 → v ∉ Sh h := fun h' => hc ((canMatch_iff h e).mpr h')
          rw [if_neg hc, if_neg hc']
          push_cast; linarith
      refine (Finset.sum_le_sum fun e _ => hterm e).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have hcard : (Finset.univ.filter fun e : K4Edge => ∀ v : Fin 4, v ∈ e.1 → v ∉ Sh h).card
          = fc (Sh h) := rfl
      have hcard2 : (Finset.univ.filter fun e : K4Edge => ¬ ∀ v : Fin 4, v ∈ e.1 → v ∉ Sh h).card
          = 6 - fc (Sh h) := by
        rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          Finset.card_univ, card_K4Edge]; rfl
      rw [hcard, hcard2, hu]
      unfold U
      rw [if_neg hS, if_neg hS]
      have h6 := fc_le (Sh h)
      simp only [nsmul_eq_mul, Nat.cast_sub h6]
      push_cast
      ring

theorem expAlg_le (A : OnlineAlg K4Edge) : K4.expAlg A ≤ 2 - (5 / 6 : ℝ) ^ 5 := by
  unfold TypeGraph.expAlg
  have hm : K4.m = 6 := card_K4Edge
  rw [hm]
  refine (alg_le A 6 []).trans (le_of_eq ?_)
  have : Sh [] = ∅ := by
    ext v; simp [mem_Sh, TypeGraph.histMatched]
  rw [this]
  simp [U]

end K4Calc

end KIIDEdgeMatch

open KIIDEdgeMatch

theorem solution : ∀ A : OnlineAlg K4Edge, K4.expAlg A < 0.845 * K4.expOpt := by
  intro A
  have h1 := K4Calc.expAlg_le A
  have h2 := K4Calc.expOpt_ge
  norm_num at h1 ⊢
  linarith
