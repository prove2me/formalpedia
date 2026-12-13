-- Prove2me | solution 1 for KMPMixing.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @SuperCat
-- created : 2026-12-13T03:22:07.093381+00:00
-- url     : https://prove2.me/submissions/2206e663-6b91-40a3-9de3-2f059f8ca307

import Mathlib.Data.Finset.Max
import Definitions.hex_fc.hex_37.Def_KMPMixing_kmpChain
open MarkovMixing
open Relation

open KMPMixing

variable {d t : ℕ}

/- If only the two endpoints can change, preserving the total mass is
   equivalent to preserving their sum. -/
private theorem total_iff_pair {i j : Fin d} (hij : i ≠ j) {f g : Fin d → ℕ}
    (hoff : ∀ v, v ≠ i → v ≠ j → f v = g v) :
    (∑ v, f v) = ∑ v, g v ↔ f i + f j = g i + g j := by
  let rest := (Finset.univ.erase i).erase j
  have decomp (a : Fin d → ℕ) : ∑ v, a v = a i + a j + ∑ v ∈ rest, a v := by
    rw [← Finset.add_sum_erase _ a (Finset.mem_univ i),
      ← Finset.add_sum_erase _ a (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
      ← Nat.add_assoc]
  have hrest : ∑ v ∈ rest, f v = ∑ v ∈ rest, g v := by
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨hvj, hvi⟩ := Finset.mem_erase.mp hv
    exact hoff v (Finset.mem_erase.mp hvi).1 hvj
  rw [decomp f, decomp g, hrest]
  exact ⟨Nat.add_right_cancel, fun h => congrArg (· + _) h⟩

private abbrev validSplit (i j : Fin d) (r s : State d t) : Prop :=
  (∀ v, v ≠ i → v ≠ j → s.val v = r.val v) ∧
    s.val i + s.val j = r.val i + r.val j

/- A legal outcome is uniquely specified by the new count at i, which
   runs from 0 to m inclusive. This also covers an empty edge (m = 0). -/
private theorem split_card {i j : Fin d} (hij : i ≠ j) (r : State d t) :
    (Finset.univ.filter (validSplit i j r)).card = r.val i + r.val j + 1 := by
  let m := r.val i + r.val j
  rw [← Finset.card_range (m + 1)]
  refine Finset.card_bij (fun s _ => s.val i) ?_ ?_ ?_
  · intro s hs
    have h := (Finset.mem_filter.mp hs).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans_eq h.2))
  · intro s hs u hu he
    obtain ⟨hs', hsum⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨hu', hsum'⟩ := (Finset.mem_filter.mp hu).2
    change s.val i = u.val i at he
    apply Subtype.ext
    funext v
    by_cases hi : v = i
    · subst v
      exact he
    by_cases hj : v = j
    · subst v
      rw [he] at hsum
      exact Nat.add_left_cancel (hsum.trans hsum'.symm)
    exact (hs' v hi hj).trans (hu' v hi hj).symm
  · intro a ha
    have hle : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    let f := fun v => if v = i then a else if v = j then m - a else r.val v
    have hi : f i = a := by simp [f]
    have hoff : ∀ v, v ≠ i → v ≠ j → f v = r.val v := by
      intro v hvi hvj
      simp only [f, if_neg hvi, if_neg hvj]
    have hsum : f i + f j = r.val i + r.val j := by
      rw [hi, show f j = m - a by simp [f, hij.symm]]
      exact Nat.add_sub_of_le hle
    have hf : f ∈ Finset.Nat.antidiagonalTuple d t :=
      Finset.Nat.mem_antidiagonalTuple.mpr (((total_iff_pair hij hoff).mpr hsum).trans
        (Finset.Nat.mem_antidiagonalTuple.mp r.property))
    exact ⟨⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoff, hsum⟩, hi⟩

private theorem edge_sum_one {i j : Fin d} (hij : i ≠ j) (r : State d t) :
    ∑ s, edgeKernel i j r s = 1 := by
  let m := r.val i + r.val j
  have hn : (m : ℝ) + 1 ≠ 0 := by positivity
  calc
    _ = ∑ _s ∈ Finset.univ.filter (validSplit i j r), 1 / ((m : ℝ) + 1) := by
      simp only [Finset.sum_filter, edgeKernel, validSplit, m]
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, split_card hij, Nat.cast_add, Nat.cast_one,
        one_div, mul_inv_cancel₀ hn]

private theorem edge_symm (i j : Fin d) (r s : State d t) :
    edgeKernel i j r s = edgeKernel i j s r := by
  have flip (u v : State d t) (h : validSplit i j u v) : validSplit i j v u :=
    ⟨fun w wi wj => (h.1 w wi wj).symm, h.2.symm⟩
  unfold edgeKernel
  by_cases h : validSplit i j r s
  · rw [if_pos h, if_pos (flip _ _ h), h.2]
  · rw [if_neg h, if_neg (fun h' => h (flip _ _ h'))]

private theorem edge_nonneg (i j : Fin d) (r s : State d t) : 0 ≤ edgeKernel i j r s := by
  unfold edgeKernel
  split
  · positivity
  · exact le_rfl

variable {G : SimpleGraph (Fin d)} [DecidableRel G.Adj]

private theorem edges_nonempty (hd : 2 ≤ d) (hG : G.Connected) : (edgePairs G).Nonempty := by
  have : Nontrivial (Fin d) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    exact hd)
  let i : Fin d := ⟨0, by omega⟩
  obtain ⟨j, h⟩ := hG.preconnected.exists_adj_of_nontrivial i
  rcases lt_or_gt_of_ne h.ne with hlt | hgt
  · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h⟩⟩
  · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, h.symm⟩⟩

private theorem chain_entry (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (r s : State d t) :
    kmpChain G t r s =
      ((edgePairs G).card : ℝ)⁻¹ * ∑ e ∈ edgePairs G, edgeKernel e.1 e.2 r s := by
  simp only [kmpChain, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

private theorem chain_stochastic (hne : (edgePairs G).Nonempty) (t : ℕ) :
    IsStochastic (kmpChain G t) := by
  constructor
  · intro r s
    rw [chain_entry]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => edge_nonneg _ _ _ _)
  · intro r
    have hn : ((edgePairs G).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    simp only [chain_entry]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h : ∑ e ∈ edgePairs G, ∑ s, edgeKernel e.1 e.2 r s = ∑ _e ∈ edgePairs G, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro e he
      exact edge_sum_one (Finset.mem_filter.mp he).2.1.ne r
    rw [h, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn]

private theorem move_pos {i j : Fin d} (hij : G.Adj i j) {r s : State d t}
    (hoff : ∀ v, v ≠ i → v ≠ j → s.val v = r.val v) : 0 < kmpChain G t r s := by
  have step {a b : Fin d} (he : G.Adj a b) (hab : a < b)
      (ho : ∀ v, v ≠ a → v ≠ b → s.val v = r.val v) : 0 < kmpChain G t r s := by
    have mem : (a, b) ∈ edgePairs G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, he⟩
    have hs : validSplit a b r s := ⟨ho, (total_iff_pair hab.ne ho).mp
      ((Finset.Nat.mem_antidiagonalTuple.mp s.property).trans
        (Finset.Nat.mem_antidiagonalTuple.mp r.property).symm)⟩
    rw [chain_entry]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, mem⟩))) ?_
    refine Finset.sum_pos' (fun _ _ => edge_nonneg _ _ _ _) ⟨(a, b), mem, ?_⟩
    change 0 < edgeKernel a b r s
    rw [edgeKernel, if_pos hs]
    positivity
  rcases lt_or_gt_of_ne hij.ne with h | h
  · exact step hij h hoff
  · exact step hij.symm h (fun v hvj hvi => hoff v hvi hvj)

/- View n particles as a single block placed on top of a fixed background.
   Along a graph path the block can move without changing that background. -/
private def block (b : Fin d → ℕ) (n : ℕ) (hb : (∑ v, b v) + n = t) (u : Fin d) :
    State d t :=
  ⟨fun v => b v + if v = u then n else 0, by
    rw [Finset.Nat.mem_antidiagonalTuple, Finset.sum_add_distrib]
    simpa using hb⟩

private abbrev canMove (G : SimpleGraph (Fin d)) [DecidableRel G.Adj] (r s : State d t) :=
  ReflTransGen (fun x y => 0 < kmpChain G t x y) r s

private theorem move_block (hG : G.Connected) (b : Fin d → ℕ) (n : ℕ)
    (hb : (∑ v, b v) + n = t) (u v : Fin d) :
    canMove G (block b n hb u) (block b n hb v) := by
  have path := (SimpleGraph.reachable_iff_reflTransGen (G := G) u v).mp (hG.preconnected u v)
  induction path with
  | refl => exact .refl
  | tail _ he ih =>
    refine ih.tail (move_pos he ?_)
    intro w hwi hwj
    simp only [block, if_neg hwi, if_neg hwj]

private def concentrated (t : ℕ) (u : Fin d) : State d t :=
  block (fun _ => 0) t (by simp) u

/- Remove one possible occupied site at a time by taking its whole mass
   to u. Intermediate sites on the path recover their original counts. -/
private theorem gather (hG : G.Connected) (u : Fin d) (A : Finset (Fin d))
    (r : State d t) (hsupp : ∀ v, v ≠ u → v ∉ A → r.val v = 0) :
    canMove G r (concentrated t u) := by
  induction A using Finset.induction_on generalizing r with
  | empty =>
    have hu := Finset.Nat.mem_antidiagonalTuple.mp r.property
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)
      (fun v _ h => hsupp v h (Finset.notMem_empty _))] at hu
    have he : r = concentrated t u := by
      apply Subtype.ext
      funext v
      by_cases hv : v = u
      · subst v
        simpa [concentrated, block] using hu
      · simpa [concentrated, block, hv] using hsupp v hv (Finset.notMem_empty _)
    rw [he]
  | @insert i A _ ih =>
    let b := fun v => if v = i then 0 else r.val v
    have dec (v) : b v + (if v = i then r.val i else 0) = r.val v := by
      by_cases hv : v = i <;> simp [b, hv]
    have hb : (∑ v, b v) + r.val i = t := by
      have h : (∑ v, (b v + if v = i then r.val i else 0)) = ∑ v, r.val v :=
        Finset.sum_congr rfl fun v _ => dec v
      rw [Finset.sum_add_distrib, Finset.Nat.mem_antidiagonalTuple.mp r.property] at h
      simpa using h
    have hm := move_block hG b (r.val i) hb i u
    rw [show block b (r.val i) hb i = r from Subtype.ext (funext dec)] at hm
    refine hm.trans (ih _ ?_)
    intro v hv hA
    by_cases hi : v = i
    · simp only [block, b, if_neg hv, if_pos hi, Nat.add_zero]
    · have hz := hsupp v hv (by simp [hi, hA])
      simp only [block, b, if_neg hv, if_neg hi, hz, Nat.add_zero]

section FiniteChain

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}

private theorem power_nonneg (h : IsStochastic P) (k : ℕ) (x y : V) :
    0 ≤ (P ^ k) x y := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (h.1 i y)

private theorem path_positive (h : IsStochastic P) {x y : V}
    (hp : ReflTransGen (fun a b => 0 < P a b) x y) : ∃ k : ℕ, 0 < (P ^ k) x y := by
  induction hp with
  | refl => exact ⟨0, by simp⟩
  | @tail z y _ hzy ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (power_nonneg h k x i) (h.1 i y))
      ⟨z, Finset.mem_univ _, mul_pos hk hzy⟩

private theorem loops_aperiodic (h : ∀ x, 0 < P x x) : Aperiodic P := by
  intro x
  have h1 : 1 ∈ returnSet P x := ⟨le_rfl, by simpa using h x⟩
  have he : {n : ℕ | ∀ k ∈ returnSet P x, n ∣ k} = {1} := by
    ext n
    exact ⟨fun hn => Nat.dvd_one.mp (hn 1 h1), fun hn k _ => by
      change n = 1 at hn
      rw [hn]
      exact one_dvd _⟩
  rw [period, he, csSup_singleton]

omit [DecidableEq V] in
private theorem stationary_of_balance (h : IsStochastic P) {π : V → ℝ}
    (hπ : IsDist π) (hb : DetailedBalance P π) : IsStationary P π := by
  refine ⟨hπ, ?_⟩
  funext x
  rw [Matrix.vecMul_apply_eq_sum]
  calc
    _ = ∑ i, π x * P x i := Finset.sum_congr rfl fun i _ => hb i x
    _ = _ := by rw [← Finset.mul_sum, h.2, mul_one]

private theorem stationary_pow {μ : V → ℝ} (hμ : IsStationary P μ) (k : ℕ) (z : V) :
    ∑ i, μ i * (P ^ k) i z = μ z := by
  have hp : Matrix.vecMul μ (P ^ k) = μ := by
    induction k with
    | zero => rw [pow_zero, Matrix.vecMul_one]
    | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hμ.2]
  exact congrFun hp z

/- At a maximizer of μ/π, stationarity rules out a strict inequality
   anywhere that can reach the maximizer in finitely many steps. -/
private theorem stationary_unique [Nonempty V] (h : IsStochastic P)
    (hir : MarkovMixing.Irreducible P) {π : V → ℝ} (hπ : IsStationary P π)
    (hpos : ∀ i, 0 < π i) (μ : V → ℝ) (hμ : IsStationary P μ) : μ = π := by
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ (fun i => μ i / π i)
    Finset.univ_nonempty
  let c := μ z / π z
  have bound (i) : μ i ≤ c * π i := (div_le_iff₀ (hpos i)).mp (hz i (Finset.mem_univ _))
  have heq (x) : μ x = c * π x := by
    by_contra hne
    obtain ⟨k, hk⟩ := hir x z
    have hlt : (∑ i, μ i * (P ^ k) i z) < ∑ i, c * π i * (P ^ k) i z :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (bound i) (power_nonneg h k i z))
        ⟨x, Finset.mem_univ _, mul_lt_mul_of_pos_right ((bound x).lt_of_ne hne) hk⟩
    simp only [mul_assoc c, ← Finset.mul_sum, stationary_pow hμ, stationary_pow hπ] at hlt
    exact hlt.ne (div_mul_cancel₀ _ (hpos z).ne').symm
  have hc : (∑ i, μ i) = ∑ i, c * π i := Finset.sum_congr rfl fun i _ => heq i
  rw [hμ.1.2, ← Finset.mul_sum, hπ.1.2, mul_one] at hc
  funext x
  rw [heq, ← hc, one_mul]

end FiniteChain

/-- **Lemma 3.2** (Chen, Liu, Qin, Schulman, Song, Yao, Zhao, *A Tale of Two Walks: From Kac to
KMP and Back*, arXiv:2609.38044, p.15 (PDF p.17)). Let `G = ([d], E)` be a connected graph on
`d ≥ 2` vertices and `t` a positive integer. The transition matrix `M^{(t,G)}_KMP` is symmetric.
Moreover, the KMP chain is irreducible, aperiodic, and reversible with respect to the uniform
distribution `π_KMP` on `Δ_G`, which is its unique stationary distribution.

**Formalization Note** "Markov chain" in Definition 3.1 includes that `M` is a transition
matrix; this is the clause `IsStochastic`. Uniqueness is stated over all stationary
distributions. -/
theorem solution {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph (Fin d)) [DecidableRel G.Adj]
    (hG : G.Connected) (t : ℕ) (ht : 0 < t) :
    (kmpChain G t).transpose = kmpChain G t ∧
    IsStochastic (kmpChain G t) ∧
    MarkovMixing.Irreducible (kmpChain G t) ∧
    Aperiodic (kmpChain G t) ∧
    DetailedBalance (kmpChain G t) (uniformDist (State d t)) ∧
    IsStationary (kmpChain G t) (uniformDist (State d t)) ∧
    ∀ μ : State d t → ℝ, IsStationary (kmpChain G t) μ → μ = uniformDist (State d t) := by
  have hne := edges_nonempty hd hG
  have hst := chain_stochastic hne t
  obtain ⟨⟨a, b⟩, he⟩ := hne
  have hab : G.Adj a b := (Finset.mem_filter.mp he).2.2
  have hs (r s : State d t) : kmpChain G t r s = kmpChain G t s r := by
    rw [chain_entry, chain_entry]
    apply congrArg (((edgePairs G).card : ℝ)⁻¹ * ·)
    exact Finset.sum_congr rfl fun e _ => edge_symm e.1 e.2 r s
  have hir : MarkovMixing.Irreducible (kmpChain G t) := by
    have toA (r : State d t) : canMove G r (concentrated t a) :=
      gather hG a Finset.univ r (fun v _ hv => (hv (Finset.mem_univ v)).elim)
    have rev {r s : State d t} (h : canMove G r s) : canMove G s r := by
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        apply ReflTransGen.head _ ih
        rw [hs]
        exact hstep
    intro r s
    exact path_positive hst ((toA r).trans (rev (toA s)))
  have haper : Aperiodic (kmpChain G t) :=
    loops_aperiodic fun _ => move_pos hab (fun _ _ _ => rfl)
  have : Nonempty (State d t) := ⟨concentrated t a⟩
  have hc : 0 < (Fintype.card (State d t) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu : ∀ r, 0 < uniformDist (State d t) r := fun _ => inv_pos.mpr hc
  have hdist : IsDist (uniformDist (State d t)) := by
    refine ⟨fun r => (hu r).le, ?_⟩
    simp only [uniformDist, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have hbal : DetailedBalance (kmpChain G t) (uniformDist (State d t)) := by
    intro r s
    exact congrArg (uniformDist (State d t) r * ·) (hs r s)
  have hstat := stationary_of_balance hst hdist hbal
  exact ⟨Matrix.ext fun r s => hs s r, hst, hir, haper, hbal, hstat,
    stationary_unique hst hir hstat hu⟩
