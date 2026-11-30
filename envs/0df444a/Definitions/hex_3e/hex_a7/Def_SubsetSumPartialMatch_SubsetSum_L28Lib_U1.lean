-- Prove2me | Definitions.hex_3e.hex_a7.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U1
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:01:04.523512+00:00
-- url     : https://prove2.me/theorems/3ea792ab-bf85-5c25-aa22-1f216ae14369
-- title:
--   L28 library U1: record layout and the RAM prologue
-- statement:
--   Correspondence between records and partial-match strings: a left record gives a binary string and a right record a half-star query string; a pair matches iff the prefix coordinates sum to $0$ or $1$; counting specified positions; injectivity of the codes; and the exact word layout of the matching input $(n,\tau,z,w,\ell,N_L,N_R,\text{records})$ in memory.
--
--   The raw RAM prologue that relocates the input and sets up the frame memory with $K=(L+16)^3$ frames, and the epilogue that copies a frame to the output, with exact memory and cost specifications.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_e8.hex_ed.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_G
import Definitions.hex_c6.hex_59.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Util
section SMath

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

theorem codev_inj (X : ℕ → ℤ) (b b' : ℕ) (δ : ℤ) :
    ∀ m, codev X m b δ = codev X m b' δ → ∀ u < m, dig (X (b + u)) δ = dig (X (b' + u)) δ := by
  intro m
  induction m with
  | zero => intro _ u hu; omega
  | succ m ih =>
    intro h u hu
    simp only [codev, Finset.sum_range_succ] at h
    have h1 := codev_bounds X m b δ
    have h2 := codev_bounds X m b' δ
    have hd1 := dig_nonneg (X (b + m)) δ
    have hd2 := dig_nonneg (X (b' + m)) δ
    have e : dig (X (b + m)) δ * 3 ^ m + codev X m b δ = dig (X (b' + m)) δ * 3 ^ m + codev X m b' δ := by
      unfold codev at h1 h2 ⊢; linarith
    obtain ⟨k1, k2⟩ := di_inj hd1 hd2 h1.1 h2.1 h1.2 h2.2 (congrArg Int.toNat e)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
    · exact ih (by unfold codev; exact k2) u hu
    · exact k1

def xsOf (X : ℕ → ℤ) (d n2 b : ℕ) : BinStr n2 :=
  fun t => decide ((if (t : ℕ) < d then (1 : ℤ) else dig (X (b + ((t : ℕ) - d))) 0) = 1)

def ysOf (X : ℕ → ℤ) (d n2 b : ℕ) : QueryStr n2 :=
  fun t => qOf (if (t : ℕ) < d then (1 : ℤ) else dig (X (b + ((t : ℕ) - d))) 2)

theorem matches_iff (X : ℕ → ℤ) (d m3 n2 bl br : ℕ) (hn : n2 = d + m3)
    (hA : ∀ u < m3, X (bl + u) = 0 ∨ X (bl + u) = 1)
    (hB : ∀ u < m3, X (br + u) = -1 ∨ X (br + u) = 0 ∨ X (br + u) = 1) :
    Matches (xsOf X d n2 bl) (ysOf X d n2 br) ↔
      ∀ u < m3, X (bl + u) + X (br + u) = 0 ∨ X (bl + u) + X (br + u) = 1 := by
  constructor
  · intro h u hu
    have ht := h ⟨d + u, by omega⟩
    simp only [specified, Finset.mem_filter, Finset.mem_univ, true_and, xsOf, ysOf] at ht
    have e1 : ¬ (d + u < d) := by omega
    have e2 : d + u - d = u := by omega
    simp only [e1, e2, if_false] at ht
    rcases hA u hu with ha | ha <;> rcases hB u hu with hb | hb | hb <;>
      simp_all [dig, qOf]
  · intro h t ht
    simp only [specified, Finset.mem_filter, Finset.mem_univ, true_and, xsOf, ysOf] at ht ⊢
    by_cases htd : (t : ℕ) < d
    · simp [htd, qOf]
    · simp only [htd, if_false] at ht ⊢
      have hu : (t : ℕ) - d < m3 := by have := t.2; omega
      have := h _ hu
      rcases hA _ hu with ha | ha <;> rcases hB _ hu with hb | hb | hb <;>
        simp_all [dig, qOf]

theorem card_filter_fin (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun t : Fin n => P t).card = ((Finset.range n).filter P).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun t => if P t then 1 else 0) n

theorem card_filter_range_add (a b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (a + b)).filter P).card =
      ((Finset.range a).filter P).card + ((Finset.range b).filter fun u => P (a + u)).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_range_add]

theorem spec_card (X : ℕ → ℤ) (d m3 n2 br : ℕ) (hn : n2 = d + m3)
    (hB : ∀ u < m3, X (br + u) = -1 ∨ X (br + u) = 0 ∨ X (br + u) = 1) :
    (specified (ysOf X d n2 br)).card = d + ((Finset.range m3).filter fun u => X (br + u) ≠ 0).card := by
  have e : specified (ysOf X d n2 br) = Finset.univ.filter fun t : Fin n2 =>
      ((t : ℕ) < d ∨ X (br + ((t : ℕ) - d)) ≠ 0) := by
    ext t
    simp only [specified, Finset.mem_filter, Finset.mem_univ, true_and, ysOf]
    by_cases htd : (t : ℕ) < d
    · simp [htd, qOf]
    · have hu : (t : ℕ) - d < m3 := by have := t.2; omega
      simp only [htd, if_false, false_or]
      rcases hB _ hu with hb | hb | hb <;> simp [hb, dig, qOf, htd]
  have hc := card_filter_fin n2 (fun t => t < d ∨ X (br + (t - d)) ≠ 0)
  rw [e, hc, hn, card_filter_range_add]
  congr 1
  · rw [Finset.filter_true_of_mem (fun t ht => Or.inl (Finset.mem_range.1 ht)), Finset.card_range]
  · congr 1; ext u; simp

theorem prefix_card (n m3 : ℕ) (hm : m3 ≤ n) (B : ℕ → ℤ) :
    (Finset.univ.filter fun i : Fin n => (i : ℕ) < m3 ∧ B i ≠ 0).card =
      ((Finset.range m3).filter fun u => B u ≠ 0).card := by
  have hc := card_filter_fin n (fun t => t < m3 ∧ B t ≠ 0)
  rw [hc, show n = m3 + (n - m3) by omega, card_filter_range_add]
  rw [Finset.filter_false_of_mem (s := Finset.range (n - m3)) (fun u _ => by omega)]
  simp only [Finset.card_empty, add_zero]
  congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_range]; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, h1, h3⟩

theorem xsOf_inj (X : ℕ → ℤ) (d m3 n2 b b' : ℕ) (hn : n2 = d + m3)
    (hA : ∀ u < m3, X (b + u) = 0 ∨ X (b + u) = 1) (hA' : ∀ u < m3, X (b' + u) = 0 ∨ X (b' + u) = 1)
    (h : xsOf X d n2 b = xsOf X d n2 b') : codev X m3 b 0 = codev X m3 b' 0 := by
  unfold codev
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_range.1 hu
  have := congrFun h ⟨d + u, by omega⟩
  simp only [xsOf, show ¬ (d + u < d) by omega, show d + u - d = u by omega, if_false] at this
  rcases hA u hu' with ha | ha <;> rcases hA' u hu' with hb | hb <;> simp_all [dig]

theorem ysOf_inj (X : ℕ → ℤ) (d m3 n2 b b' : ℕ) (hn : n2 = d + m3)
    (hB : ∀ u < m3, X (b + u) = -1 ∨ X (b + u) = 0 ∨ X (b + u) = 1)
    (hB' : ∀ u < m3, X (b' + u) = -1 ∨ X (b' + u) = 0 ∨ X (b' + u) = 1)
    (h : ysOf X d n2 b = ysOf X d n2 b') : codev X m3 b 2 = codev X m3 b' 2 := by
  unfold codev
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := Finset.mem_range.1 hu
  have := congrFun h ⟨d + u, by omega⟩
  simp only [ysOf, show ¬ (d + u < d) by omega, show d + u - d = u by omega, if_false] at this
  rcases hB u hu' with ha | ha | ha <;> rcases hB' u hu' with hb | hb | hb <;>
    simp_all [dig, qOf]

section Layout
variable {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (w ℓ : ℕ) (LA LB : List (Fin n → ℤ))

theorem mw_eq : matchWords z τ w ℓ LA LB = [(n : ℤ), τ] ++ (List.ofFn z ++ ([(w : ℤ), (ℓ : ℤ),
    (LA.length : ℤ), (LB.length : ℤ)] ++ (LA.flatMap (fun a => List.ofFn a) ++
    LB.flatMap (fun b => List.ofFn b)))) := by
  simp [matchWords, instanceWords, recordWords]

theorem mw_length : (matchWords z τ w ℓ LA LB).length = n + 6 + LA.length * n + LB.length * n := by
  rw [mw_eq]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]
  rw [length_flatMap_const _ n (fun a => List.length_ofFn), length_flatMap_const _ n (fun a => List.length_ofFn)]
  ring

abbrev XI : ℕ → ℤ := initMem (matchWords z τ w ℓ LA LB)

theorem XI_zero : XI z τ w ℓ LA LB 0 = ((n + 6 + LA.length * n + LB.length * n : ℕ) : ℤ) := by
  show ((matchWords z τ w ℓ LA LB).length : ℤ) = _; rw [mw_length]

theorem XI_one : XI z τ w ℓ LA LB 1 = n := by
  show (matchWords z τ w ℓ LA LB).getD 0 0 = _; rw [mw_eq]; rfl

theorem XI_two : XI z τ w ℓ LA LB 2 = τ := by
  show (matchWords z τ w ℓ LA LB).getD 1 0 = _; rw [mw_eq]; rfl

theorem XI_z (u : ℕ) (hu : u < n) : XI z τ w ℓ LA LB (3 + u) = z ⟨u, hu⟩ := by
  rw [show 3 + u = (2 + u) + 1 by ring]
  show (matchWords z τ w ℓ LA LB).getD (2 + u) 0 = _
  rw [mw_eq, List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD, hu]

theorem XI_tail (k : ℕ) : XI z τ w ℓ LA LB (n + 3 + k) = ([(w : ℤ), (ℓ : ℤ),
    (LA.length : ℤ), (LB.length : ℤ)] ++ (LA.flatMap (fun a => List.ofFn a) ++
    LB.flatMap (fun b => List.ofFn b))).getD k 0 := by
  rw [show n + 3 + k = (n + 2 + k) + 1 by ring]
  show (matchWords z τ w ℓ LA LB).getD (n + 2 + k) 0 = _
  rw [mw_eq, List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp; omega)]
  congr 1; simp; omega

theorem XI_w : XI z τ w ℓ LA LB (n + 3) = w := by
  have := XI_tail z τ w ℓ LA LB 0; simpa using this

theorem XI_NL : XI z τ w ℓ LA LB (n + 5) = LA.length := by
  have := XI_tail z τ w ℓ LA LB 2; simpa using this

theorem XI_NR : XI z τ w ℓ LA LB (n + 6) = LB.length := by
  have := XI_tail z τ w ℓ LA LB 3; simpa using this

theorem XI_A (i u : ℕ) (hi : i < LA.length) (hu : u < n) :
    XI z τ w ℓ LA LB (n + 7 + i * n + u) = (LA[i]) ⟨u, hu⟩ := by
  have := XI_tail z τ w ℓ LA LB (4 + (i * n + u))
  rw [show n + 3 + (4 + (i * n + u)) = n + 7 + i * n + u by ring] at this
  rw [this, List.getD_append_right _ _ _ _ (by simp), List.getD_append _ _ _ _ (by
    rw [length_flatMap_const _ n (fun a => List.length_ofFn)]; simp; nlinarith)]
  simp only [List.length_cons, List.length_nil, show 4 + (i * n + u) - (0 + 1 + 1 + 1 + 1) = i * n + u by omega]
  rw [getD_flatMap_const _ n (fun a => List.length_ofFn) LA i u hi hu]
  simp [List.getD_eq_getElem?_getD, hu]

theorem XI_B (i u : ℕ) (hi : i < LB.length) (hu : u < n) :
    XI z τ w ℓ LA LB (n + 7 + LA.length * n + i * n + u) = (LB[i]) ⟨u, hu⟩ := by
  have := XI_tail z τ w ℓ LA LB (4 + LA.length * n + (i * n + u))
  rw [show n + 3 + (4 + LA.length * n + (i * n + u)) = n + 7 + LA.length * n + i * n + u by ring]
    at this
  rw [this, List.getD_append_right _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by
    rw [length_flatMap_const _ n (fun a => List.length_ofFn)]; simp; omega)]
  rw [length_flatMap_const _ n (fun a => List.length_ofFn)]
  simp only [List.length_cons, List.length_nil,
    show 4 + LA.length * n + (i * n + u) - (0 + 1 + 1 + 1 + 1) - LA.length * n = i * n + u by omega]
  rw [getD_flatMap_const _ n (fun a => List.length_ofFn) LB i u hi hu]
  simp [List.getD_eq_getElem?_getD, hu]

end Layout

structure TwoPass (X : ℕ → ℤ) (pL pR : PassP) (σ0 σ1 σ2 : St) (NL NR : ℕ) : Prop where
  HL : PassH pL σ0 NL
  HR : PassH pR σ1 NR
  IL2 : ∃ nk ≤ NL, σ1 1 rNK = nk ∧ KSInv σ1 pL.TC nk
  IL4 : ∀ k, 0 ≤ σ1 pL.TC k ∧ σ1 pL.TC k ≤ NL ∧ GroupInv pL σ0 σ1 NL k
  X1 : σ1 2 = X
  IR : PInv pR σ1 NR σ2
  x0 : σ0 2 = X
  lTD : pL.TD = 4
  lTC : pL.TC = 10
  lTM : pL.TM = 8
  lTO : pL.TO = 12
  lδ : pL.δ = 0
  lgl : pL.gl = 1
  lko : pL.ko = 0
  rTD : pR.TD = 5
  rTC : pR.TC = 11
  rTM : pR.TM = 9
  rTO : pR.TO = 13
  rδ : pR.δ = 2
  rgl : pR.gl = 0
  rko : pR.ko = 1
  sn : pR.n = pL.n
  sm : pR.m3 = pL.m3
  sd : pR.d = pL.d
  sn2 : pR.n2 = pL.n2
  sL : pR.L = pL.L
  recL : ∀ i < NL, ∀ u < pL.m3, X (pL.b0 + i * pL.n + u) = 0 ∨ X (pL.b0 + i * pL.n + u) = 1
  recR : ∀ i < NR, ∀ u < pL.m3, X (pR.b0 + i * pL.n + u) = -1 ∨ X (pR.b0 + i * pL.n + u) = 0 ∨
    X (pR.b0 + i * pL.n + u) = 1

theorem dig0_inj {x y : ℤ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (h : dig x 0 = dig y 0) :
    x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [dig]

theorem dig2_inj {x y : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1)
    (h : dig x 2 = dig y 2) : x = y := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [dig]

theorem GroupInv_frames {p : PassP} {σ₀ σ σ' : St} {i k : ℕ} (h : ∀ t, t ≠ 1 → σ' t = σ t)
    (hT : Tags p.TD p.TC p.TM p.TO) (g : GroupInv p σ₀ σ i k) : GroupInv p σ₀ σ' i k := by
  unfold GroupInv orig at g ⊢
  rw [h _ hT.c1, h _ hT.o1, h _ hT.m1]; exact g

theorem KSInv_frames {σ σ' : St} {TC nk : ℕ} (h : ∀ t, t ≠ 1 → σ' t = σ t) (hc : TC ≠ 1)
    (g : KSInv σ TC nk) : KSInv σ' TC nk := by
  unfold KSInv at g ⊢; rw [h _ hc, h 6 (by norm_num)]; exact g

namespace TwoPass
variable {X : ℕ → ℤ} {pL pR : PassP} {σ0 σ1 σ2 : St} {NL NR : ℕ}
  (T : TwoPass X pL pR σ0 σ1 σ2 NL NR)
include T

theorem x1 : σ1 2 = X := T.X1

theorem keep (t : ℕ) (h1 : t ≠ 1) (h5 : t ≠ 5) (h11 : t ≠ 11) (h9 : t ≠ 9) (h13 : t ≠ 13)
    (h6 : t ≠ 6) (j : ℕ) : σ2 t j = σ1 t j :=
  T.IR.1 t j (fun h => absurd h h1) (by rw [T.rTD]; exact h5) (by rw [T.rTC]; exact h11)
    (by rw [T.rTM]; exact h9) (by rw [T.rTO]; exact h13) h6

theorem keep6 (j : ℕ) : σ2 6 j = σ1 6 j := (T.IR.2.2.1 (by rw [T.rko]; norm_num)).2 j

theorem x2 : σ2 2 = X := funext fun j => by rw [T.keep 2 (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num), T.x1]

theorem gL (k : ℕ) : GroupInv pL σ0 σ1 NL k := (T.IL4 k).2.2
theorem gR (k : ℕ) : GroupInv pR σ1 σ2 NR k := (T.IR.2.2.2.1 k).2.2

def ca (k : ℕ) : ℕ := (σ1 10 k).toNat
def cb (k : ℕ) : ℕ := (σ2 11 k).toNat
def oa (k j : ℕ) : ℕ := orig pL σ1 k j
def ob (k j : ℕ) : ℕ := orig pR σ2 k j

theorem cellA (k j t : ℕ) (hj : j < (σ1 10 k).toNat) (ht : t < pL.n2) :
    σ2 8 (k * pL.L + j * pL.n2 + t) = wordOf pL X (orig pL σ1 k j) t := by
  rw [T.keep 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have := (T.gL k).1 j (by rw [T.lTC]; exact hj)
  rw [T.lTM, T.x0] at this
  exact this.2.2.2.2 t ht

theorem cellB (k j t : ℕ) (hj : j < (σ2 11 k).toNat) (ht : t < pL.n2) :
    σ2 9 (k * pL.L + j * pL.n2 + t) = wordOf pR X (orig pR σ2 k j) t := by
  have := (T.gR k).1 j (by rw [T.rTC]; exact hj)
  rw [T.rTM, T.x1, T.sL, T.sn2] at this
  exact this.2.2.2.2 t ht

theorem wordL_eq (i t : ℕ) (hi : i < NL) (ht : t < pL.n2) :
    wordOf pL X i t = 0 ∨ wordOf pL X i t = 1 := by
  unfold wordOf
  split_ifs with h
  · exact Or.inr rfl
  · have hd := T.HL.hd
    have := T.recL i hi (t - pL.d) (by omega)
    rw [T.lδ]; rcases this with h' | h' <;> simp [dig, h']

theorem wordR_range (i t : ℕ) : wordOf pR X i t = 0 ∨ wordOf pR X i t = 1 ∨ wordOf pR X i t = 2 := by
  unfold wordOf
  split_ifs with h
  · exact Or.inr (Or.inl rfl)
  · have h0 := dig_nonneg (X (pR.b0 + i * pR.n + (t - pR.d))) pR.δ
    have h3 := dig_lt (X (pR.b0 + i * pR.n + (t - pR.d))) pR.δ
    omega

theorem oa_lt (k j : ℕ) (hj : j < (σ1 10 k).toNat) : orig pL σ1 k j < NL := by
  have := (T.gL k).1 j (by rw [T.lTC]; exact hj); exact this.2.1

theorem ob_lt (k j : ℕ) (hj : j < (σ2 11 k).toNat) : orig pR σ2 k j < NR := by
  have := (T.gR k).1 j (by rw [T.rTC]; exact hj); exact this.2.1

theorem cells8 (k u : ℕ) (hu : u < (σ1 10 k).toNat * pL.n2) :
    σ2 8 (k * pL.L + u) = 0 ∨ σ2 8 (k * pL.L + u) = 1 := by
  have hn : 0 < pL.n2 := by
    rcases Nat.eq_zero_or_pos pL.n2 with h | h
    · rw [h] at hu; simp at hu
    · exact h
  have e : u = u / pL.n2 * pL.n2 + u % pL.n2 := (Nat.div_add_mod' u pL.n2).symm
  have hj : u / pL.n2 < (σ1 10 k).toNat := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu)
  rw [e, ← add_assoc, T.cellA k _ _ hj (Nat.mod_lt _ hn)]
  exact T.wordL_eq _ _ (T.oa_lt k _ hj) (Nat.mod_lt _ hn)

theorem cells9 (k u : ℕ) (hu : u < (σ2 11 k).toNat * pL.n2) :
    σ2 9 (k * pL.L + u) = 0 ∨ σ2 9 (k * pL.L + u) = 1 ∨ σ2 9 (k * pL.L + u) = 2 := by
  have hn : 0 < pL.n2 := by
    rcases Nat.eq_zero_or_pos pL.n2 with h | h
    · rw [h] at hu; simp at hu
    · exact h
  have e : u = u / pL.n2 * pL.n2 + u % pL.n2 := (Nat.div_add_mod' u pL.n2).symm
  have hj : u / pL.n2 < (σ2 11 k).toNat := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu)
  rw [e, ← add_assoc, T.cellB k _ _ hj (Nat.mod_lt _ hn)]
  exact T.wordR_range _ _

theorem Aof_eq (k lo hi : ℕ) (hhi : hi ≤ (σ1 10 k).toNat) :
    Aof σ2 (k * pL.L + lo * pL.n2) pL.n2 (hi - lo) = List.ofFn (fun j : Fin (hi - lo) =>
      xsOf X pL.d pL.n2 (pL.b0 + orig pL σ1 k (lo + j) * pL.n)) := by
  unfold Aof
  congr 1; funext j t
  rw [show k * pL.L + lo * pL.n2 + (j : ℕ) * pL.n2 + t = k * pL.L + (lo + j) * pL.n2 + t by ring,
    T.cellA k _ _ (by omega) t.2]
  simp only [xsOf, wordOf, T.lδ]

theorem Bof_eq (k : ℕ) :
    Bof σ2 (k * pL.L) pL.n2 (σ2 11 k).toNat = List.ofFn (fun j : Fin (σ2 11 k).toNat =>
      ysOf X pL.d pL.n2 (pR.b0 + orig pR σ2 k j * pL.n)) := by
  unfold Bof
  congr 1; funext j t
  rw [T.cellB k _ _ j.2 t.2]
  simp only [ysOf, wordOf, T.rδ, T.sd, T.sn]

theorem Mt_iff (k lo hi : ℕ) (hhi : hi ≤ (σ1 10 k).toNat) :
    Mt σ2 k lo hi (σ2 11 k).toNat pL.n2 pL.L ↔ ∃ j, lo ≤ j ∧ j < hi ∧ ∃ j' < (σ2 11 k).toNat,
      Matches (xsOf X pL.d pL.n2 (pL.b0 + orig pL σ1 k j * pL.n))
        (ysOf X pL.d pL.n2 (pR.b0 + orig pR σ2 k j' * pL.n)) := by
  unfold Mt
  rw [T.Aof_eq k lo hi hhi, T.Bof_eq k]
  constructor
  · rintro ⟨x, hx, y, hy, hm⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨j', rfl⟩ := List.mem_ofFn.1 hy
    exact ⟨lo + j, by omega, by omega, j', j'.2, hm⟩
  · rintro ⟨j, h1, h2, j', hj', hm⟩
    refine ⟨_, List.mem_ofFn.2 ⟨⟨j - lo, by omega⟩, rfl⟩, _, List.mem_ofFn.2 ⟨⟨j', hj'⟩, rfl⟩, ?_⟩
    simp only [show lo + (j - lo) = j by omega]; exact hm

theorem PB_iff (ia ib : ℕ) (ha : ia < NL) (hb : ib < NR) :
    Matches (xsOf X pL.d pL.n2 (pL.b0 + ia * pL.n)) (ysOf X pL.d pL.n2 (pR.b0 + ib * pL.n)) ↔
      ∀ u < pL.m3, X (pL.b0 + ia * pL.n + u) + X (pR.b0 + ib * pL.n + u) = 0 ∨
        X (pL.b0 + ia * pL.n + u) + X (pR.b0 + ib * pL.n + u) = 1 :=
  matches_iff X pL.d pL.m3 pL.n2 _ _ T.HL.hd (T.recL ia ha) (T.recR ib hb)

theorem codeL_eq (i : ℕ) : codeOf pL X i = codev X pL.m3 (pL.b0 + i * pL.n) 0 := by
  unfold codeOf; rw [T.lδ]

theorem codeR_eq (i : ℕ) : codeOf pR X i = codev X pL.m3 (pR.b0 + i * pL.n) 2 := by
  unfold codeOf; rw [T.rδ, T.sm, T.sn]

theorem Aof_nodup (k lo hi : ℕ) (hhi : hi ≤ (σ1 10 k).toNat) :
    (Aof σ2 (k * pL.L + lo * pL.n2) pL.n2 (hi - lo)).Nodup := by
  rw [T.Aof_eq k lo hi hhi, List.nodup_ofFn]
  intro j j' h
  have hj : lo + (j : ℕ) < (σ1 10 k).toNat := by omega
  have hj' : lo + (j' : ℕ) < (σ1 10 k).toNat := by omega
  have hc := xsOf_inj X pL.d pL.m3 pL.n2 _ _ T.HL.hd (T.recL _ (T.oa_lt k _ hj))
    (T.recL _ (T.oa_lt k _ hj')) h
  have := (T.gL k).2.1 (lo + j) (by rw [T.lTC]; exact hj) (lo + j') (by rw [T.lTC]; exact hj')
    (by rw [T.x0, T.codeL_eq, T.codeL_eq]; exact hc)
  exact Fin.ext (by omega)

theorem Bof_nodup (k : ℕ) : (Bof σ2 (k * pL.L) pL.n2 (σ2 11 k).toNat).Nodup := by
  rw [T.Bof_eq k, List.nodup_ofFn]
  intro j j' h
  have hc := ysOf_inj X pL.d pL.m3 pL.n2 _ _ T.HL.hd (T.recR _ (T.ob_lt k _ j.2))
    (T.recR _ (T.ob_lt k _ j'.2)) h
  have := (T.gR k).2.1 j (by rw [T.rTC]; exact j.2) j' (by rw [T.rTC]; exact j'.2)
    (by rw [T.x1, T.codeR_eq, T.codeR_eq]; exact hc)
  exact Fin.ext this

theorem Bof_spec (k w : ℕ) (hw : 2 * (pL.d + w) = pL.n2)
    (hcnt : ∀ i < NR, ((Finset.range pL.m3).filter fun u => X (pR.b0 + i * pL.n + u) ≠ 0).card = w) :
    ∀ y ∈ Bof σ2 (k * pL.L) pL.n2 (σ2 11 k).toNat, 2 * (specified y).card = pL.n2 := by
  intro y hy
  rw [T.Bof_eq k] at hy
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
  rw [spec_card X pL.d pL.m3 pL.n2 _ T.HL.hd (T.recR _ (T.ob_lt k _ j.2)), hcnt _ (T.ob_lt k _ j.2), hw]

theorem gdL (i : ℕ) : gd pL σ0 i := by
  unfold gd
  rcases T.HL.side with ⟨g1, -, -, h0⟩ | ⟨g0, -⟩
  · rw [h0, g1]; norm_num
  · rw [T.lgl] at g0; norm_num at g0

theorem ksinv : ∃ nk ≤ NL, σ1 1 rNK = nk ∧ KSInv σ1 10 nk := by
  obtain ⟨nk, h1, h2, h3⟩ := T.IL2
  rw [T.lTC] at h3; exact ⟨nk, h1, h2, h3⟩

theorem complete (ia ib : ℕ) (ha : ia < NL) (hb : ib < NR)
    (hk : keyOf pL X ia = keyOf pR X ib)
    (hm : ∀ u < pL.m3, X (pL.b0 + ia * pL.n + u) + X (pR.b0 + ib * pL.n + u) = 0 ∨
      X (pL.b0 + ia * pL.n + u) + X (pR.b0 + ib * pL.n + u) = 1) :
    ∃ nk ≤ NL, σ1 1 rNK = nk ∧ ∃ e < nk, σ1 6 e = (keyN pL X ia : ℤ) ∧
      Mt σ2 (keyN pL X ia) 0 (σ1 10 (keyN pL X ia)).toNat (σ2 11 (keyN pL X ia)).toNat
        pL.n2 pL.L := by
  set k := keyN pL X ia with hkdef
  have G3 := (T.gL k).2.2 ia ha (T.gdL ia) (by rw [T.x0])
  rw [T.lTC] at G3
  obtain ⟨j, hj, hcj⟩ := G3
  rw [T.x0, T.codeL_eq, T.codeL_eq] at hcj
  have hpos : 0 < σ1 10 k := by omega
  have hkR : keyN pR X ib = k := by unfold keyN at hkdef ⊢; rw [hkdef, hk]
  have G3' := (T.gR k).2.2 ib hb (by unfold gd; rw [T.x1, hkR, T.rgl]; simpa using hpos)
    (by rw [T.x1, hkR])
  rw [T.rTC] at G3'
  obtain ⟨j', hj', hcj'⟩ := G3'
  rw [T.x1, T.codeR_eq, T.codeR_eq] at hcj'
  obtain ⟨nk, hnk, hnkr, K1, K2, K3⟩ := T.ksinv
  obtain ⟨e, he, hek⟩ := K3 k hpos
  refine ⟨nk, hnk, hnkr, e, he, hek, (T.Mt_iff k 0 _ le_rfl).2 ⟨j, by omega, hj, j', hj', ?_⟩⟩
  have ha' := T.oa_lt k j hj
  have hb' := T.ob_lt k j' hj'
  rw [T.PB_iff _ _ ha' hb']
  intro u hu
  have e1 := dig0_inj (T.recL _ ha' u hu) (T.recL _ ha u hu)
    (codev_inj X _ _ 0 pL.m3 hcj u hu)
  have e2 := dig2_inj (T.recR _ hb' u hu) (T.recR _ hb u hu)
    (codev_inj X _ _ 2 pL.m3 hcj' u hu)
  rw [e1, e2]; exact hm u hu

theorem keys_eq (k j j' : ℕ) (hj : j < (σ1 10 k).toNat) (hj' : j' < (σ2 11 k).toNat) :
    keyOf pL X (orig pL σ1 k j) = keyOf pR X (orig pR σ2 k j') := by
  have a := (T.gL k).1 j (by rw [T.lTC]; exact hj)
  have b := (T.gR k).1 j' (by rw [T.rTC]; exact hj')
  rw [T.x0] at a; rw [T.x1] at b
  have ka := T.HL.hkey _ a.2.1
  have kb := T.HR.hkey _ b.2.1
  rw [T.x0] at ka; rw [T.x1] at kb
  have e1 := a.2.2.1; have e2 := b.2.2.1
  unfold keyN at e1 e2
  omega

theorem ca_le (k : ℕ) : (σ1 10 k).toNat ≤ 3 ^ pL.m3 := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range (σ1 10 k).toNat)
    (t := Finset.range (3 ^ pL.m3)) (fun j => (codeOf pL X (orig pL σ1 k j)).toNat) ?_ ?_
  · simpa using h
  · intro j _
    simp only [Finset.mem_coe, Finset.mem_range]
    have := codev_bounds X pL.m3 (pL.b0 + orig pL σ1 k j * pL.n) pL.δ
    have e3 : ((3 ^ pL.m3 : ℕ) : ℤ) = 3 ^ pL.m3 := by push_cast; rfl
    unfold codeOf; omega
  · intro j hj j' hj' h
    simp only [Finset.mem_coe, Finset.mem_range] at hj hj'
    dsimp only at h
    have c1 := codev_bounds X pL.m3 (pL.b0 + orig pL σ1 k j * pL.n) pL.δ
    have c2 := codev_bounds X pL.m3 (pL.b0 + orig pL σ1 k j' * pL.n) pL.δ
    have := (T.gL k).2.1 j (by rw [T.lTC]; exact hj) j' (by rw [T.lTC]; exact hj')
      (by rw [T.x0]; unfold codeOf at h ⊢; omega)
    exact this

theorem sum_ca (nk : ℕ) (hks : KSInv σ1 10 nk) :
    ∑ e ∈ Finset.range nk, (σ1 10 (σ1 6 e).toNat).toNat ≤ NL := by
  obtain ⟨K1, K2, K3⟩ := hks
  have h := Finset.card_le_card_of_injOn (s := (Finset.range nk).sigma
      fun e => Finset.range (σ1 10 (σ1 6 e).toNat).toNat) (t := Finset.range NL)
    (fun q => orig pL σ1 (σ1 6 q.1).toNat q.2) ?_ ?_
  · simpa [Finset.card_sigma] using h
  · rintro ⟨e, j⟩ hq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq ⊢
    exact T.oa_lt _ _ hq.2
  · rintro ⟨e, j⟩ hq ⟨e', j'⟩ hq' h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq hq' h
    have a := (T.gL (σ1 6 e).toNat).1 j (by rw [T.lTC]; exact hq.2)
    have a' := (T.gL (σ1 6 e').toNat).1 j' (by rw [T.lTC]; exact hq'.2)
    have hk : (σ1 6 e).toNat = (σ1 6 e').toNat := by rw [← a.2.2.1, ← a'.2.2.1, h]
    have he : e = e' := K2 e hq.1 e' hq'.1 (by have := (K1 e hq.1).1; have := (K1 e' hq'.1).1; omega)
    subst he
    have := (T.gL (σ1 6 e).toNat).2.1 j (by rw [T.lTC]; exact hq.2) j' (by rw [T.lTC]; exact hq'.2)
      (by rw [h])
    subst this; rfl

theorem sum_cb (nk : ℕ) (hks : KSInv σ1 10 nk) :
    ∑ e ∈ Finset.range nk, (σ2 11 (σ1 6 e).toNat).toNat ≤ NR := by
  obtain ⟨K1, K2, K3⟩ := hks
  have h := Finset.card_le_card_of_injOn (s := (Finset.range nk).sigma
      fun e => Finset.range (σ2 11 (σ1 6 e).toNat).toNat) (t := Finset.range NR)
    (fun q => orig pR σ2 (σ1 6 q.1).toNat q.2) ?_ ?_
  · simpa [Finset.card_sigma] using h
  · rintro ⟨e, j⟩ hq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq ⊢
    exact T.ob_lt _ _ hq.2
  · rintro ⟨e, j⟩ hq ⟨e', j'⟩ hq' h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq hq' h
    have a := (T.gR (σ1 6 e).toNat).1 j (by rw [T.rTC]; exact hq.2)
    have a' := (T.gR (σ1 6 e').toNat).1 j' (by rw [T.rTC]; exact hq'.2)
    have hk : (σ1 6 e).toNat = (σ1 6 e').toNat := by rw [← a.2.2.1, ← a'.2.2.1, h]
    have he : e = e' := K2 e hq.1 e' hq'.1 (by have := (K1 e hq.1).1; have := (K1 e' hq'.1).1; omega)
    subst he
    have := (T.gR (σ1 6 e).toNat).2.1 j (by rw [T.rTC]; exact hq.2) j' (by rw [T.rTC]; exact hq'.2)
      (by rw [h])
    subst this; rfl

end TwoPass

end L28
end SubsetSumPartialMatch.SubsetSum

end SMath
section SProA

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

def RAgr (σ₀ σ : St) (E : List ℕ) : Prop := ∀ x, x ∉ E → σ 1 x = σ₀ 1 x

theorem RAgr.refl (σ : St) (E : List ℕ) : RAgr σ σ E := fun _ _ => rfl

def saveCode : ℕ → List Instr
  | 0 => []
  | t + 1 => saveCode t ++ [Instr.add 0 0 1, Instr.store 0 (t + 2)]

def pro1 : List Instr := [Instr.add 0 0 0, Instr.add 0 0 0, Instr.add 0 0 0, Instr.store 0 1,
  Instr.const 1 1]

def pro2a : List Instr := [Instr.const 1 8, Instr.sub 0 0 1, Instr.div 0 0 1,
  Instr.const 1 16, Instr.add 2 0 1, Instr.mul 3 2 2, Instr.mul 3 3 2,
  Instr.const 4 11, Instr.mul 4 4 3, Instr.const 5 1, Instr.add 4 4 5]

def pro2b : List Instr := [Instr.store 4 0, Instr.const 4 0, Instr.add 0 3 4]

def pro2 : List Instr := pro2a ++ pro2b

theorem adr_small {k : ℕ} (hk : k ≤ 20) : adrLen k ≤ 21 := by
  have := adrLen_le_self k; omega

theorem wl_nat_mono {x y : ℕ} (h : x ≤ y) : wordLen (x : ℤ) ≤ wordLen (y : ℤ) :=
  wordLen_mono (by simp only [Int.natAbs_natCast]; exact h)

theorem pro1_exec (ω : ℕ → Bool) (c : Config) (L : ℕ) (hL : c.mem 0 = L) (hL2 : 2 ≤ L) :
    (execs pro1 ω c).mem =
      Function.update (Function.update (Function.update c.mem 0 ((8 * L : ℕ) : ℤ)) (8 * L)
        (c.mem 1)) 1 1 ∧
    (execs pro1 ω c).coins = c.coins ∧
    (execs pro1 ω c).cost ≤ c.cost + 8 * wordLen ((8 * L : ℕ) : ℤ) + wordLen (c.mem 1) + 300 := by
  simp only [pro1, execs_cons, execs_nil, exec, Config.write]
  simp only [Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne,
    one_ne_zero, Function.update_idem, hL]
  have e : ((L : ℤ) + L + (L + L) + (L + L + (L + L))) = ((8 * L : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((L : ℤ) + L + (L + L)) = ((4 * L : ℕ) : ℤ) := by push_cast; ring
  have e3 : ((L : ℤ) + L) = ((2 * L : ℕ) : ℤ) := by push_cast; ring
  rw [e, Int.natAbs_natCast]
  refine ⟨rfl, trivial, ?_⟩
  rw [e2, e3]
  have := wl_nat_mono (show L ≤ 8 * L by omega)
  have := wl_nat_mono (show 2 * L ≤ 8 * L by omega)
  have := wl_nat_mono (show 4 * L ≤ 8 * L by omega)
  have := adr_small (k := 0) (by omega)
  have := adr_small (k := 1) (by omega)
  have w1 : wordLen (1 : ℤ) = 2 := wordLen_one
  omega

theorem save_exec (ω : ℕ → Bool) (X Wi : ℕ) (hX : 10 ≤ X) : ∀ t, t ≤ 8 → ∀ c : Config,
    c.mem 0 = X → c.mem 1 = 1 → (∀ k, 2 ≤ k → k ≤ 9 → wordLen (c.mem k) ≤ Wi) →
    (execs (saveCode t) ω c).mem = (fun a => if a = 0 then ((X + t : ℕ) : ℤ)
      else if X + 1 ≤ a ∧ a ≤ X + t then c.mem (a - X + 1) else c.mem a) ∧
    (execs (saveCode t) ω c).coins = c.coins ∧
    (execs (saveCode t) ω c).cost ≤ c.cost + t * (2 * wordLen ((X + 8 : ℕ) : ℤ) + Wi + 200)
  | 0, _, c, h0, _, _ => by
    simp only [saveCode, execs_nil]
    refine ⟨?_, by simp, by simp⟩
    funext a
    split_ifs with h1 h2
    · subst h1; simpa using h0
    · omega
    · rfl
  | t + 1, ht, c, h0, h1, hW => by
    obtain ⟨m, co, k⟩ := save_exec ω X Wi hX t (by omega) c h0 h1 hW
    simp only [saveCode, execs_append, execs_cons, execs_nil, exec, Config.write, m]
    have hn1 : ¬ ((1 : ℕ) = 0) := by omega
    have hn2 : ¬ (X + 1 ≤ 1 ∧ 1 ≤ X + t) := by omega
    have hn3 : ¬ ((t + 2 : ℕ) = 0) := by omega
    have hn4 : ¬ (X + 1 ≤ t + 2 ∧ t + 2 ≤ X + t) := by omega
    simp only [Function.update_self, hn1, hn2, hn3, hn4, if_false, if_true, h1]
    have e : (((X + t : ℕ) : ℤ) + 1).natAbs = X + (t + 1) := by omega
    rw [e]
    refine ⟨?_, co, ?_⟩
    · funext a
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | contradiction | omega | (congr 1; omega) | (push_cast; ring_nf)
    · simp only [Function.update_apply, hn3, hn4, if_false]
      have e2 : ((X + t : ℕ) : ℤ) + 1 = ((X + (t + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [e2]
      have := wl_nat_mono (show X + t ≤ X + 8 by omega)
      have := wl_nat_mono (show X + (t + 1) ≤ X + 8 by omega)
      have := adr_small (k := 0) (by omega)
      have := adr_small (k := 1) (by omega)
      have := adr_small (k := t + 2) (by omega)
      have w1 : wordLen (1 : ℤ) = 2 := wordLen_one
      have := hW (t + 2) (by omega) (by omega)
      have e3 : (t + 1) * (2 * wordLen ((X + 8 : ℕ) : ℤ) + Wi + 200) =
          t * (2 * wordLen ((X + 8 : ℕ) : ℤ) + Wi + 200) + (2 * wordLen ((X + 8 : ℕ) : ℤ) + Wi + 200) := by ring
      rw [e3]
      omega

def Kof (L : ℕ) : ℕ := (L + 16) ^ 3

theorem pro2a_exec (ω : ℕ → Bool) (c : Config) (L : ℕ) (hL : c.mem 0 = ((8 * L + 8 : ℕ) : ℤ)) :
    (execs pro2a ω c).mem = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update c.mem 1 16) 0 (L : ℤ)) 2 ((L + 16 : ℕ) : ℤ)) 3
        (Kof L : ℤ)) 4 ((11 * Kof L + 1 : ℕ) : ℤ)) 5 1 ∧
    (execs pro2a ω c).coins = c.coins ∧
    (execs pro2a ω c).cost ≤ c.cost + 30 * (wordLen ((12 * Kof L : ℕ) : ℤ) + 21) ^ 2 := by
  have eL : (((8 * L + 8 : ℕ) : ℤ) - 8) / 8 = (L : ℤ) := by push_cast; omega
  simp only [pro2a, execs_cons, execs_nil, exec, Config.write]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne, Function.update_idem,
    hL, eL]
  have eK : ((L : ℤ) + 16) * (L + 16) * (L + 16) = (Kof L : ℤ) := by simp only [Kof]; push_cast; ring
  have eK2 : ((L : ℤ) + 16) * (L + 16) = ((L + 16) ^ 2 : ℕ) := by push_cast; ring
  rw [eK]
  refine ⟨?_, trivial, ?_⟩
  · funext a
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega | (push_cast; ring)
  · rw [eK2]
    have hK : (L + 16) ^ 2 * (L + 16) = Kof L := by simp only [Kof]; ring
    have hK1 : L + 16 ≤ (L + 16) ^ 2 := by nlinarith
    have hK2 : (L + 16) ^ 2 ≤ Kof L := by rw [← hK]; nlinarith
    set W := wordLen ((12 * Kof L : ℕ) : ℤ)
    have b1 : ∀ x : ℕ, x ≤ 12 * Kof L → wordLen (x : ℤ) ≤ W := fun x hx => wl_nat_mono hx
    have v1 := b1 (8 * L + 8) (by nlinarith)
    have v2 : wordLen (((8 * L + 8 : ℕ) : ℤ) - 8) ≤ W := by
      have : ((8 * L + 8 : ℕ) : ℤ) - 8 = ((8 * L : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact b1 _ (by nlinarith)
    have v3 := b1 L (by nlinarith)
    have v4 : wordLen ((L : ℤ) + 16) ≤ W := by
      have : (L : ℤ) + 16 = ((L + 16 : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact b1 _ (by nlinarith)
    have v5 := b1 ((L + 16) ^ 2) (by nlinarith)
    have v6 := b1 (Kof L) (by nlinarith)
    have v7 : wordLen (11 * (Kof L : ℤ)) ≤ W := by
      have : 11 * (Kof L : ℤ) = ((11 * Kof L : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact b1 _ (by nlinarith)
    have v8 : wordLen (11 * (Kof L : ℤ) + 1) ≤ W := by
      have : 11 * (Kof L : ℤ) + 1 = ((11 * Kof L + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this]; have : 1 ≤ Kof L := by unfold Kof; exact Nat.one_le_pow _ _ (by omega)
      exact b1 _ (by omega)
    have c8 : wordLen (8 : ℤ) = 5 := by decide
    have c16 : wordLen (16 : ℤ) = 6 := by decide
    have c11 : wordLen (11 : ℤ) = 5 := by decide
    have c1 : wordLen (1 : ℤ) = 2 := by decide
    have a0 := adr_small (k := 0) (by omega)
    have a1 := adr_small (k := 1) (by omega)
    have a2 := adr_small (k := 2) (by omega)
    have a3 := adr_small (k := 3) (by omega)
    have a4 := adr_small (k := 4) (by omega)
    have a5 := adr_small (k := 5) (by omega)
    have m1 : wordLen (((8 * L + 8 : ℕ) : ℤ) - 8) * 5 ≤ 5 * W := by nlinarith
    have m2 : wordLen ((L : ℤ) + 16) * wordLen ((L : ℤ) + 16) ≤ W * W := Nat.mul_le_mul v4 v4
    have m3 : wordLen (((L + 16) ^ 2 : ℕ) : ℤ) * wordLen ((L : ℤ) + 16) ≤ W * W := Nat.mul_le_mul v5 v4
    have m4 : 5 * wordLen ((Kof L : ℤ)) ≤ 5 * W := by omega
    rw [c8, c16, c11, c1]
    have hsq : (W + 21) ^ 2 = W * W + 42 * W + 441 := by ring
    rw [hsq]
    clear_value W
    clear eK eK2 hK hK1 hK2 b1 hL eL
    generalize wordLen (((8 * L + 8 : ℕ) : ℤ) - 8) = x1 at *
    generalize wordLen ((L : ℤ) + 16) = x2 at *
    generalize wordLen (((L + 16) ^ 2 : ℕ) : ℤ) = x3 at *
    generalize wordLen ((Kof L : ℤ)) = x4 at *
    generalize W * W = WW at *
    omega

theorem pro2b_exec (ω : ℕ → Bool) (c : Config) (L : ℕ) (h4 : c.mem 4 = ((11 * Kof L + 1 : ℕ) : ℤ))
    (h0 : c.mem 0 = L) (h3 : c.mem 3 = Kof L) :
    (execs pro2b ω c).mem = Function.update (Function.update (Function.update c.mem
      (11 * Kof L + 1) (L : ℤ)) 4 0) 0 (Kof L : ℤ) ∧
    (execs pro2b ω c).coins = c.coins ∧
    (execs pro2b ω c).cost ≤ c.cost + 3 * wordLen ((12 * Kof L : ℕ) : ℤ) + 200 := by
  have hK1 : 1 ≤ Kof L := by unfold Kof; exact Nat.one_le_pow _ _ (by omega)
  have hLK : L < Kof L := by
    unfold Kof; nlinarith [Nat.one_le_pow 2 (L + 16) (by omega)]
  have n3 : (3 : ℕ) ≠ 11 * Kof L + 1 := by omega
  have n4 : (4 : ℕ) ≠ 11 * Kof L + 1 := by omega
  have n0 : (0 : ℕ) ≠ 11 * Kof L + 1 := by omega
  simp only [pro2b, execs_cons, execs_nil, exec, Config.write, h4, h0, Int.natAbs_natCast]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne]
  rw [Function.update_of_ne n3, h3, add_zero]
  refine ⟨rfl, trivial, ?_⟩
  have := wl_nat_mono (show 11 * Kof L + 1 ≤ 12 * Kof L by omega)
  have := wl_nat_mono (show L ≤ 12 * Kof L by omega)
  have := wl_nat_mono (show Kof L ≤ 12 * Kof L by omega)
  have a0 := adr_small (k := 0) (by omega)
  have a3 := adr_small (k := 3) (by omega)
  have a4 := adr_small (k := 4) (by omega)
  have : wordLen (0 : ℤ) = 1 := wordLen_zero
  omega

theorem wordLen_initMem_le (inp : List ℤ) (k : ℕ) (hk : 1 ≤ k) :
    wordLen (initMem inp k) ≤ wordsLen inp + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  show wordLen (inp.getD j 0) ≤ wordsLen inp + 1
  by_cases hj : j < inp.length
  · rw [List.getD_eq_getElem _ _ hj]
    have : wordLen inp[j] ≤ wordsLen inp :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj))
    omega
  · rw [List.getD_eq_default _ _ (by omega), wordLen_zero]; omega

theorem Kof_gt (L : ℕ) : 8 * L + 8 < Kof L := by
  unfold Kof
  have h1 : 16 * (L + 16) ≤ (L + 16) * (L + 16) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (L + 16) * (L + 16) * 1 ≤ (L + 16) * (L + 16) * (L + 16) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [pow_three]; nlinarith

def proCode : List Instr := pro1 ++ saveCode 8 ++ pro2a ++ pro2b

theorem pro_exec (ω : ℕ → Bool) (inp : List ℤ) (hL : 2 ≤ inp.length) (Wi : ℕ)
    (hWi0 : ∀ k, 1 ≤ k → wordLen (initMem inp k) ≤ Wi + 1) :
    let L := inp.length
    let m := (execs proCode ω (initConfig inp)).mem
    m 0 = Kof L ∧
    (∀ a, 6 ≤ a → m a = if a = 11 * Kof L + 1 then (L : ℤ)
        else if 8 * L ≤ a ∧ a ≤ 8 * L + 8 then initMem inp (a - 8 * L + 1) else initMem inp a) ∧
    (execs proCode ω (initConfig inp)).coins = 0 ∧
    (execs proCode ω (initConfig inp)).cost ≤ 50 * (wordLen ((12 * Kof inp.length : ℕ) : ℤ) +
      Wi + 30) ^ 2 := by
  intro L m
  have hm0 : (initConfig inp).mem 0 = (L : ℤ) := rfl
  have hmdef : m = (execs proCode ω (initConfig inp)).mem := rfl
  have hLdef : L = inp.length := rfl
  clear_value m L
  subst hmdef
  have hL' : 2 ≤ L := hLdef ▸ hL
  obtain ⟨m1, o1, k1⟩ := pro1_exec ω (initConfig inp) L hm0 hL'
  set c1 := execs pro1 ω (initConfig inp)
  have hWi : ∀ k, 1 ≤ k → wordLen (initMem inp k) ≤ Wi + 1 := hWi0
  have c1_0 : c1.mem 0 = ((8 * L : ℕ) : ℤ) := by
    rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  have c1_1 : c1.mem 1 = 1 := by rw [m1]; simp
  have c1_k : ∀ k, 2 ≤ k → k ≤ 9 → c1.mem k = initMem inp k := by
    intro k h2 h9
    rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; rfl
  obtain ⟨m2, o2, k2⟩ := save_exec ω (8 * L) (Wi + 1) (by omega) 8 le_rfl c1 c1_0 c1_1
    (fun k h2 h9 => by rw [c1_k k h2 h9]; exact hWi k (by omega))
  set c2 := execs (saveCode 8) ω c1
  have c2_0 : c2.mem 0 = ((8 * L + 8 : ℕ) : ℤ) := by rw [m2]; simp
  obtain ⟨m3, o3, k3⟩ := pro2a_exec ω c2 L c2_0
  set c3 := execs pro2a ω c2
  have c3_4 : c3.mem 4 = ((11 * Kof L + 1 : ℕ) : ℤ) := by
    rw [m3, Function.update_of_ne (by omega), Function.update_self]
  have c3_0 : c3.mem 0 = (L : ℤ) := by
    rw [m3]; simp (disch := decide) only [Function.update_of_ne, Function.update_self]
  have c3_3 : c3.mem 3 = (Kof L : ℤ) := by
    rw [m3]; simp (disch := decide) only [Function.update_of_ne, Function.update_self]
  obtain ⟨m4, o4, k4⟩ := pro2b_exec ω c3 L c3_4 c3_0 c3_3
  have hexe : execs proCode ω (initConfig inp) = execs pro2b ω c3 := by
    simp only [proCode, execs_append]; rfl
  have hK8 : 8 * L + 8 < Kof L := Kof_gt L
  have hK1 : L < Kof L := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (execs proCode ω (initConfig inp)).mem 0 = _
    rw [hexe, m4, Function.update_self]
  · intro a ha
    show (execs proCode ω (initConfig inp)).mem a = _
    rw [hexe, m4, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hk : a = 11 * Kof L + 1
    · subst hk; rw [Function.update_self, if_pos rfl]
    rw [Function.update_of_ne hk, if_neg hk, m3]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), m2]
    simp only [show a ≠ 0 by omega, if_false]
    by_cases hs : 8 * L + 1 ≤ a ∧ a ≤ 8 * L + 8
    · rw [if_pos hs, if_pos ⟨by omega, hs.2⟩, c1_k _ (by omega) (by omega)]
    · rw [if_neg hs, m1, Function.update_of_ne (by omega)]
      by_cases h8 : a = 8 * L
      · subst h8; rw [Function.update_self, if_pos ⟨le_rfl, by omega⟩]
        show initMem inp 1 = initMem inp (8 * L - 8 * L + 1); simp
      · rw [Function.update_of_ne h8, Function.update_of_ne (by omega),
          if_neg (fun h => hs ⟨by omega, h.2⟩)]
        rfl
  · show (execs proCode ω (initConfig inp)).coins = 0
    rw [hexe, o4, o3, o2, o1]; rfl
  · show (execs proCode ω (initConfig inp)).cost ≤ _
    rw [hexe]
    have e0 : (initConfig inp).cost = 0 := rfl
    have w1 := wl_nat_mono (show 8 * L ≤ 12 * Kof L by omega)
    have w2 := wl_nat_mono (show 8 * L + 8 ≤ 12 * Kof L by omega)
    have w3 := hWi 1 le_rfl
    have hm1 : (initConfig inp).mem 1 = initMem inp 1 := rfl
    rw [hm1] at k1
    rw [e0] at k1
    rw [← hLdef]
    clear m1 m2 m3 m4 c1_k c3_4 c3_0 c3_3 hexe c1_0 c1_1 c2_0
    generalize wordLen ((12 * Kof L : ℕ) : ℤ) = W at *
    generalize wordLen ((8 * L : ℕ) : ℤ) = x1 at *
    generalize wordLen ((8 * L + 8 : ℕ) : ℤ) = x2 at *
    generalize wordLen (initMem inp 1) = x3 at *
    have hsq : (W + Wi + 30) ^ 2 = W * W + Wi * Wi + 2 * W * Wi + 60 * W + 60 * Wi + 900 := by ring
    have hsq2 : (W + 21) ^ 2 = W * W + 42 * W + 441 := by ring
    rw [hsq] at ⊢; rw [hsq2] at k3
    nlinarith

end L28
end SubsetSumPartialMatch.SubsetSum

end SProA


