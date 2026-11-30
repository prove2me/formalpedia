-- Prove2me | solution 1 for TestingEstimation.Dense.canonical_tester
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:05:13.495928+00:00
-- url     : https://prove2.me/submissions/1a63aa8c-7ada-4c8e-97da-8da041d60b5a

import Definitions.hex_63.hex_35.Def_TestingEstimation_Dense_GraphModel

noncomputable section
open TestingEstimation.Dense
namespace TestingEstimation.Dense.FE
attribute [local instance] Classical.propDecidable

lemma mkEdge_val {n : ℕ} (u v : Fin n) (h : u ≠ v) : (mkEdge u v h).val = (min u v, max u v) := by
  unfold mkEdge
  split_ifs with huv
  · simp [min_eq_left huv.le, max_eq_right huv.le]
  · have : v ≤ u := not_lt.mp huv
    simp [min_eq_right this, max_eq_left this]

lemma edge_ext {n : ℕ} {e f : Edge n} (h : e.val = f.val) : e = f := Subtype.ext h

lemma edge_val_eq {n : ℕ} (e : Edge n) : e.val = (min e.val.1 e.val.2, max e.val.1 e.val.2) := by
  have := e.property
  simp [min_eq_left this.le, max_eq_right this.le]

lemma mapEdge_val {s n : ℕ} (w : Fin s ↪ Fin n) (e : Edge s) :
    (mapEdge w e).val = (min (w e.val.1) (w e.val.2), max (w e.val.1) (w e.val.2)) := by
  unfold mapEdge; exact mkEdge_val _ _ _

lemma mkEdge_congr {n : ℕ} {u v u' v' : Fin n} (h : u ≠ v) (h' : u' ≠ v') (hu : u = u') (hv : v = v') :
    mkEdge u v h = mkEdge u' v' h' := by subst hu; subst hv; rfl

lemma mapEdge_mkEdge {s n : ℕ} (w : Fin s ↪ Fin n) (i j : Fin s) (h : i ≠ j) (h' : w i ≠ w j) :
    mapEdge w (mkEdge i j h) = mkEdge (w i) (w j) h' := by
  apply edge_ext
  rw [mapEdge_val, mkEdge_val, mkEdge_val]
  rcases le_total i j with hij | hij
  · simp [min_eq_left hij, max_eq_right hij]
  · simp [min_eq_right hij, max_eq_left hij, min_comm, max_comm]

lemma mapEdge_comp {s t n : ℕ} (w : Fin s ↪ Fin t) (v : Fin t ↪ Fin n) (e : Edge s) :
    mapEdge v (mapEdge w e) = mapEdge (w.trans v) e := by
  apply edge_ext
  rw [mapEdge_val, mapEdge_val, mapEdge_val]
  simp only [Function.Embedding.trans_apply]
  rcases le_total (w e.val.1) (w e.val.2) with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, min_comm, max_comm]

lemma mapEdge_refl {n : ℕ} (e : Edge n) : mapEdge (Function.Embedding.refl (Fin n)) e = e := by
  apply edge_ext
  rw [mapEdge_val]
  simpa using (edge_val_eq e).symm

lemma induced_induced {s t n : ℕ} (G : Graph n) (v : Fin t ↪ Fin n) (w : Fin s ↪ Fin t) :
    induced (induced G v) w = induced G (w.trans v) := by
  funext e; simp [induced, mapEdge_comp]

lemma induced_refl {n : ℕ} (G : Graph n) : induced G (Function.Embedding.refl (Fin n)) = G := by
  funext e; simp [induced, mapEdge_refl]

def depth {n : ℕ} {α : Type} : QueryTree n α → ℕ
  | .leaf _ => 0
  | .query _ next => 1 + max (depth (next false)) (depth (next true))

def trunc {n : ℕ} {α : Type} (dflt : α) : ℕ → QueryTree n α → QueryTree n α
  | _, .leaf a => .leaf a
  | 0, .query _ _ => .leaf dflt
  | d+1, .query e next => .query e (fun b => trunc dflt d (next b))

lemma depth_next_le {n : ℕ} {α : Type} (e : Edge n) (next : Bool → QueryTree n α) (b : Bool) :
    depth (next b) + 1 ≤ depth (.query e next) := by
  simp only [depth]; cases b <;> omega

lemma depth_trunc {n : ℕ} {α : Type} (dflt : α) : ∀ (d : ℕ) (t : QueryTree n α), depth (trunc dflt d t) ≤ d := by
  intro d t
  induction t generalizing d with
  | leaf a => cases d <;> simp [trunc, depth]
  | query e next ih =>
    cases d with
    | zero => simp [trunc, depth]
    | succ d =>
      simp only [trunc, depth]
      have h1 := ih false d; have h2 := ih true d
      omega

lemma run_trunc {n : ℕ} {α : Type} (dflt : α) (G : Graph n) : ∀ (t : QueryTree n α) (d : ℕ),
    t.queries G ≤ d → (trunc dflt d t).run G = t.run G := by
  intro t
  induction t with
  | leaf a => intro d _; cases d <;> simp [trunc, QueryTree.run]
  | query e next ih =>
    intro d hd
    cases d with
    | zero => simp [QueryTree.queries] at hd
    | succ d =>
      simp only [trunc, QueryTree.run]
      apply ih
      simp only [QueryTree.queries] at hd; omega

def bindT {n : ℕ} {α β : Type} : QueryTree n α → (α → QueryTree n β) → QueryTree n β
  | .leaf a, k => k a
  | .query e next, k => .query e (fun b => bindT (next b) k)

lemma run_bindT {n : ℕ} {α β : Type} (G : Graph n) (k : α → QueryTree n β) : ∀ t : QueryTree n α,
    (bindT t k).run G = (k (t.run G)).run G := by
  intro t; induction t with
  | leaf a => simp [bindT, QueryTree.run]
  | query e next ih => simp [bindT, QueryTree.run, ih]

lemma queries_bindT {n : ℕ} {α β : Type} (G : Graph n) (k : α → QueryTree n β) : ∀ t : QueryTree n α,
    (bindT t k).queries G = t.queries G + (k (t.run G)).queries G := by
  intro t; induction t with
  | leaf a => simp [bindT, QueryTree.run, QueryTree.queries]
  | query e next ih => simp [bindT, QueryTree.run, QueryTree.queries, ih]; omega

def multi {n : ℕ} (k : ℕ) : List (QueryTree n Bool) → ℕ → QueryTree n Bool
  | [], c => .leaf (decide (2*c < k))
  | t :: ts, c => bindT t (fun b => multi k ts (c + if b then 0 else 1))

lemma run_multi {n : ℕ} (k : ℕ) (G : Graph n) : ∀ (ts : List (QueryTree n Bool)) (c : ℕ),
    (multi k ts c).run G =
      decide (2 * (c + (ts.map (fun t => if t.run G then 0 else 1)).sum) < k) := by
  intro ts; induction ts with
  | nil => intro c; simp [multi, QueryTree.run]
  | cons t ts ih =>
    intro c; simp only [multi, run_bindT, ih, List.map_cons, List.sum_cons]
    congr 2; split_ifs <;> omega

lemma queries_multi {n : ℕ} (k : ℕ) (G : Graph n) : ∀ (ts : List (QueryTree n Bool)) (c : ℕ),
    (multi k ts c).queries G = (ts.map (fun t => t.queries G)).sum := by
  intro ts; induction ts with
  | nil => intro c; simp [multi, QueryTree.queries]
  | cons t ts ih => intro c; simp [multi, queries_bindT, ih]

end TestingEstimation.Dense.FE

noncomputable section
open TestingEstimation.Dense Finset
namespace TestingEstimation.Dense.FE
attribute [local instance] Classical.propDecidable

def amp {n : ℕ} (A : Procedure n Bool) (k : ℕ) : Procedure n Bool where
  seeds := A.seeds ^ k
  positive := pow_pos A.positive k
  tree := fun r => multi k (List.ofFn (fun i => A.tree ((finFunctionFinEquiv.symm r) i))) 0

lemma tail (m M : ℕ) (hm : 0 < m) (X : Fin m → Prop) [DecidablePred X] (hX' : (∑ r, if X r then (1:ℝ) else 0) ≤ m/3) :
    (∑ ρ : Fin (2*M) → Fin m, if M ≤ ∑ i, (if X (ρ i) then 1 else 0) then (1:ℝ) else 0) / (m:ℝ)^(2*M)
      ≤ (8/9:ℝ)^M := by
  have hX : ((univ.filter X).card : ℝ) ≤ m/3 := by rw [Finset.sum_boole] at hX'; simpa using hX'
  set g : Fin m → ℝ := fun r => if X r then 2 else 1 with hg
  have hpt : ∀ ρ : Fin (2*M) → Fin m,
      (if M ≤ ∑ i, (if X (ρ i) then 1 else 0) then (1:ℝ) else 0) ≤ (∏ i, g (ρ i)) / 2^M := by
    intro ρ
    have hprod : (∏ i, g (ρ i)) = (2:ℝ)^(∑ i, (if X (ρ i) then 1 else 0)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl; intro i _; simp only [hg]; split_ifs <;> simp
    rw [hprod]
    split_ifs with h
    · rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ (by norm_num) h
    · positivity
  have hsum : (∑ ρ : Fin (2*M) → Fin m, ∏ i, g (ρ i)) = (∑ r, g r)^(2*M) := by
    have := Finset.prod_univ_sum (fun _ : Fin (2*M) => (Finset.univ : Finset (Fin m))) (fun _ r => g r)
    rw [Fintype.piFinset_univ] at this
    rw [← this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hg_sum : (∑ r, g r) ≤ 4 * m / 3 := by
    have : (∑ r, g r) = m + ((univ.filter X).card : ℝ) := by
      simp only [hg]
      rw [show (fun r => if X r then (2:ℝ) else 1) = fun r => 1 + (if X r then (1:ℝ) else 0) by
        funext r; split_ifs <;> norm_num]
      rw [Finset.sum_add_distrib, Finset.sum_boole]; simp
    rw [this]; linarith
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  calc (∑ ρ : Fin (2*M) → Fin m, if M ≤ ∑ i, (if X (ρ i) then 1 else 0) then (1:ℝ) else 0) / (m:ℝ)^(2*M)
      ≤ (∑ ρ : Fin (2*M) → Fin m, (∏ i, g (ρ i)) / 2^M) / (m:ℝ)^(2*M) := by
        gcongr with ρ; exact hpt ρ
    _ = (∑ r, g r)^(2*M) / 2^M / (m:ℝ)^(2*M) := by rw [← Finset.sum_div, hsum]
    _ ≤ (4 * m / 3)^(2*M) / 2^M / (m:ℝ)^(2*M) := by
        gcongr
    _ = (8/9:ℝ)^M := by
        rw [show (4 * (m:ℝ) / 3)^(2*M) = (2 * (8/9) * (m:ℝ)^2)^M by rw [pow_mul]; congr 1; ring]
        rw [mul_pow, mul_pow, pow_mul]
        field_simp

lemma prob_eq {n : ℕ} (A : Procedure n Bool) (G : Graph n) (ev : Bool → Prop) :
    probability A G ev = ((univ.filter (fun r => ev ((A.tree r).run G))).card : ℝ) / A.seeds := by
  unfold probability mean
  rw [Finset.sum_boole]; simp

lemma prob_true_add_false {n : ℕ} (A : Procedure n Bool) (G : Graph n) :
    probability A G (fun b => b = true) + probability A G (fun b => b = false) = 1 := by
  unfold probability mean
  rw [← add_div, ← Finset.sum_add_distrib]
  have : ∀ r : Fin A.seeds, ((if (A.tree r).run G = true then (1:ℝ) else 0) +
      (if (A.tree r).run G = false then 1 else 0)) = 1 := by
    intro r; cases (A.tree r).run G <;> simp
  trans (∑ _r : Fin A.seeds, (1:ℝ)) / Fintype.card (Fin A.seeds)
  · congr 1; apply Finset.sum_congr rfl; intro r _; cases h : (A.tree r).run G <;> simp
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (by rw [Fintype.card_fin]; exact_mod_cast A.positive.ne')

lemma prob_amp {n : ℕ} (A : Procedure n Bool) (k : ℕ) (G : Graph n) (ev : Bool → Prop) :
    probability (amp A k) G ev =
      (∑ ρ : Fin k → Fin A.seeds,
        if ev (decide (2 * (∑ i, if (A.tree (ρ i)).run G then 0 else 1) < k)) then (1:ℝ) else 0) /
        (A.seeds : ℝ)^k := by
  unfold probability mean
  simp only [Fintype.card_fin]
  congr 1
  · exact Fintype.sum_equiv (finFunctionFinEquiv.symm : Fin (A.seeds ^ k) ≃ (Fin k → Fin A.seeds)) _ _
      (fun r => by simp only [amp, run_multi, List.map_ofFn, List.sum_ofFn, Function.comp_def, zero_add])
  · simp [amp]

lemma amp_reject_le {n : ℕ} (A : Procedure n Bool) (G : Graph n)
    (hp : (2:ℝ)/3 ≤ probability A G (fun b => b = true)) (M : ℕ) :
    probability (amp A (2*M)) G (fun b => b = false) ≤ (8/9:ℝ)^M := by
  rw [prob_amp]
  have hX : (∑ r, if (A.tree r).run G = false then (1:ℝ) else 0) ≤ A.seeds / 3 := by
    have h1 := prob_true_add_false A G
    have hY : probability A G (fun b => b = false) ≤ 1/3 := by linarith
    have hs : (0:ℝ) < A.seeds := by exact_mod_cast A.positive
    unfold probability mean at hY
    rw [Fintype.card_fin, div_le_iff₀ hs] at hY
    refine le_trans (le_of_eq ?_) (hY.trans (le_of_eq (by ring)))
    apply Finset.sum_congr rfl; intro r _
    by_cases h : (A.tree r).run G <;> simp [h]
  refine le_trans (le_of_eq ?_) (tail A.seeds M A.positive _ hX)
  congr 1
  apply Finset.sum_congr rfl; intro ρ _
  have : (∑ i, if (A.tree (ρ i)).run G then 0 else 1) = ∑ i, (if (A.tree (ρ i)).run G = false then 1 else 0) := by
    apply Finset.sum_congr rfl; intro i _; cases (A.tree (ρ i)).run G <;> simp
  rw [this]
  by_cases h : M ≤ ∑ i, (if (A.tree (ρ i)).run G = false then 1 else 0)
  · rw [if_pos h, if_pos]; simp only [decide_eq_false_iff_not, not_lt]; omega
  · rw [if_neg h, if_neg]; simp only [decide_eq_false_iff_not, not_not]; omega

lemma amp_accept_le {n : ℕ} (A : Procedure n Bool) (G : Graph n)
    (hp : (2:ℝ)/3 ≤ probability A G (fun b => b = false)) (M : ℕ) :
    probability (amp A (2*M)) G (fun b => b = true) ≤ (8/9:ℝ)^M := by
  rw [prob_amp]
  have hX : (∑ r, if (A.tree r).run G = true then (1:ℝ) else 0) ≤ A.seeds / 3 := by
    have h1 := prob_true_add_false A G
    have hY : probability A G (fun b => b = true) ≤ 1/3 := by linarith
    have hs : (0:ℝ) < A.seeds := by exact_mod_cast A.positive
    unfold probability mean at hY
    rw [Fintype.card_fin, div_le_iff₀ hs] at hY
    refine le_trans (le_of_eq ?_) (hY.trans (le_of_eq (by ring)))
    apply Finset.sum_congr rfl; intro r _
    by_cases h : (A.tree r).run G <;> simp [h]
  refine le_trans ?_ (tail A.seeds M A.positive _ hX)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro ρ _
  have hsplit : ∀ i, ((if (A.tree (ρ i)).run G then 0 else 1) + (if (A.tree (ρ i)).run G = true then 1 else 0) : ℕ) = 1 := by
    intro i; cases (A.tree (ρ i)).run G <;> simp
  have htot : (∑ i, if (A.tree (ρ i)).run G then 0 else 1) + (∑ i, if (A.tree (ρ i)).run G = true then 1 else 0) = 2*M := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => hsplit i)]; simp
  by_cases h : 2 * (∑ i, if (A.tree (ρ i)).run G then 0 else 1) < 2*M
  · have : M ≤ ∑ i, (if (A.tree (ρ i)).run G = true then 1 else 0) := by omega
    rw [if_pos (by simpa using h), if_pos this]
  · rw [if_neg (by simpa using h)]
    split_ifs <;> norm_num

lemma queries_amp {n : ℕ} (A : Procedure n Bool) (k q : ℕ) (hq : ∀ G r, (A.tree r).queries G ≤ q)
    (G : Graph n) (r : Fin (amp A k).seeds) : ((amp A k).tree r).queries G ≤ k * q := by
  simp only [amp, queries_multi, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  calc (∑ i, (A.tree ((finFunctionFinEquiv.symm r) i)).queries G) ≤ ∑ _i : Fin k, q :=
        Finset.sum_le_sum (fun i _ => hq _ _)
    _ = k * q := by simp

end TestingEstimation.Dense.FE

noncomputable section
open TestingEstimation.Dense Finset
namespace TestingEstimation.Dense.FE
attribute [local instance] Classical.propDecidable

def fmean {X : Type*} [Fintype X] (p : X → Prop) (F : X → ℝ) : ℝ :=
  (∑ x, if p x then F x else 0) / ((Finset.univ.filter p).card : ℝ)

lemma fmean_const {X : Type*} [Fintype X] (p : X → Prop) (c : ℝ) (h : ∃ x, p x) :
    fmean p (fun _ => c) = c := by
  unfold fmean
  obtain ⟨x0, hx0⟩ := h
  have hpos : 0 < (Finset.univ.filter p).card := Finset.card_pos.mpr ⟨x0, by simp [hx0]⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  field_simp

lemma fmean_congr {X : Type*} [Fintype X] (p : X → Prop) (F F' : X → ℝ) (h : ∀ x, p x → F x = F' x) :
    fmean p F = fmean p F' := by
  unfold fmean; congr 1
  apply Finset.sum_congr rfl; intro x _
  by_cases hx : p x
  · rw [if_pos hx, if_pos hx, h x hx]
  · rw [if_neg hx, if_neg hx]

lemma fmean_iff {X : Type*} [Fintype X] (p p' : X → Prop) (F : X → ℝ) (h : ∀ x, p x ↔ p' x) :
    fmean p F = fmean p' F := by
  have : p = p' := funext (fun x => propext (h x))
  subst this; rfl

lemma fmean_decomp {X ι : Type*} [Fintype X] (p : X → Prop) (F : X → ℝ) (Z : Finset ι) (g : X → ι)
    (hg : ∀ x, p x → g x ∈ Z) (c : ℕ) (hc : 0 < c)
    (hcard : ∀ z ∈ Z, (Finset.univ.filter (fun x => p x ∧ g x = z)).card = c) :
    fmean p F = (∑ z ∈ Z, fmean (fun x => p x ∧ g x = z) F) / Z.card := by
  unfold fmean
  have h1 : (∑ x, if p x then F x else 0) = ∑ z ∈ Z, ∑ x, if (p x ∧ g x = z) then F x else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : p x
    · rw [if_pos hx, Finset.sum_eq_single (g x)]
      · simp [hx]
      · intro z _ hz; rw [if_neg]; intro h; exact hz h.2.symm
      · intro h; exact absurd (hg x hx) h
    · rw [if_neg hx]; symm; apply Finset.sum_eq_zero; intro z _; rw [if_neg]; intro h; exact hx h.1
  have h2 : ((Finset.univ.filter p).card : ℝ) = Z.card * c := by
    have := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ.filter p) (t := Z)
      (fun x hx => hg x (by simpa using hx))
    rw [this]; push_cast
    rw [Finset.sum_congr rfl (fun z hz => by rw [Finset.filter_filter, hcard z hz])]
    simp
  rw [h1, h2, mul_comm, ← div_div, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl; intro z hz
  rw [← hcard z hz]
  congr 1
  · apply Finset.sum_congr rfl; intro x _
    by_cases h : p x ∧ g x = z
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  · congr 2; ext x; simp

def PF {n : ℕ} (L W : List (Fin n)) (π : Equiv.Perm (Fin n)) : Prop := L.map π = W

def EF {s n : ℕ} (W : List (Fin n)) (u : Fin s ↪ Fin n) : Prop :=
  ∀ (i : Fin s) (h : i.val < W.length), u i = W[i.val]

lemma PF_append {n : ℕ} (L W : List (Fin n)) (x z : Fin n) (hlen : L.length = W.length)
    (π : Equiv.Perm (Fin n)) : PF (L ++ [x]) (W ++ [z]) π ↔ PF L W π ∧ π x = z := by
  unfold PF
  rw [List.map_append]
  constructor
  · intro h
    have := List.append_inj h (by simp [hlen])
    exact ⟨this.1, by simpa using this.2⟩
  · rintro ⟨h1, h2⟩; rw [h1]; simp [h2]

lemma EF_append {s n : ℕ} (W : List (Fin n)) (z : Fin n) (hs : W.length < s) (u : Fin s ↪ Fin n) :
    EF (W ++ [z]) u ↔ EF W u ∧ u ⟨W.length, hs⟩ = z := by
  unfold EF
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [h i (by simp only [List.length_append, List.length_singleton]; omega)]; rw [List.getElem_append_left hi]
    · rw [h ⟨W.length, hs⟩ (by simp)]; simp
  · rintro ⟨h1, h2⟩ i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i.val W.length with hlt | hge
    · rw [h1 i hlt, List.getElem_append_left hlt]
    · have : i = ⟨W.length, hs⟩ := Fin.ext (by show i.val = W.length; have := hi; simp at this; omega)
      subst this; rw [h2]; simp

lemma PF_mem {n : ℕ} {L W : List (Fin n)} {π : Equiv.Perm (Fin n)} (h : PF L W π) {a : Fin n}
    (ha : a ∈ L) : π a ∈ W := by
  unfold PF at h; rw [← h]; exact List.mem_map_of_mem ha

lemma EF_mem {s n : ℕ} {W : List (Fin n)} {u : Fin s ↪ Fin n} (h : EF W u) (i : Fin s)
    (hi : i.val < W.length) : u i ∈ W := by
  rw [h i hi]; exact List.getElem_mem _

lemma PF_not_mem {n : ℕ} {L W : List (Fin n)} {π : Equiv.Perm (Fin n)} (h : PF L W π) {x : Fin n}
    (hx : x ∉ L) : π x ∉ W := by
  unfold PF at h; rw [← h]; intro hm
  obtain ⟨a, ha, hax⟩ := List.mem_map.mp hm
  rw [π.injective hax] at ha; exact hx ha

lemma EF_not_mem {s n : ℕ} {W : List (Fin n)} {u : Fin s ↪ Fin n} (h : EF W u) (hs : W.length < s) :
    u ⟨W.length, hs⟩ ∉ W := by
  intro hm
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hm
  have h2 := h ⟨i, by omega⟩ hi
  rw [hix] at h2
  have := Fin.ext_iff.mp (u.injective h2)
  simp at this; omega

lemma PF_extend {n : ℕ} {L W : List (Fin n)} {π : Equiv.Perm (Fin n)} (h : PF L W π) {x z : Fin n}
    (hx : x ∉ L) (hz : z ∉ W) : PF L W (Equiv.swap (π x) z * π) ∧ (Equiv.swap (π x) z * π) x = z := by
  refine ⟨?_, by simp⟩
  unfold PF at h ⊢
  rw [← h]; apply List.map_congr_left; intro a ha
  simp only [Equiv.Perm.mul_apply]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h'; exact hx (π.injective h' ▸ ha)
  · intro h'; exact hz (h' ▸ PF_mem h ha)

lemma EF_extend {s n : ℕ} {W : List (Fin n)} {u : Fin s ↪ Fin n} (h : EF W u) (hs : W.length < s)
    {z : Fin n} (hz : z ∉ W) :
    EF W (u.trans (Equiv.swap (u ⟨W.length, hs⟩) z).toEmbedding) ∧
      (u.trans (Equiv.swap (u ⟨W.length, hs⟩) z).toEmbedding) ⟨W.length, hs⟩ = z := by
  refine ⟨?_, by simp⟩
  intro i hi
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  rw [Equiv.swap_apply_of_ne_of_ne]
  · exact h i hi
  · intro h'; have := Fin.ext_iff.mp (u.injective h'); simp at this; omega
  · intro h'; exact hz (h' ▸ EF_mem h i hi)

lemma card_PF_swap {n : ℕ} (L W : List (Fin n)) (x z z' : Fin n) (hz : z ∉ W) (hz' : z' ∉ W) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => PF L W π ∧ π x = z)).card =
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => PF L W π ∧ π x = z')).card := by
  have key : ∀ (a b : Fin n), a ∉ W → b ∉ W → ∀ π : Equiv.Perm (Fin n), PF L W π → PF L W (Equiv.swap a b * π) := by
    intro a b ha hb π hπ
    unfold PF at hπ ⊢
    rw [← hπ]; apply List.map_congr_left; intro c hc
    simp only [Equiv.Perm.mul_apply]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h'; exact ha (h' ▸ PF_mem hπ hc)
    · intro h'; exact hb (h' ▸ PF_mem hπ hc)
  apply Finset.card_bij (fun π _ => Equiv.swap z z' * π)
  · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact ⟨key z z' hz hz' π hπ.1, by simp [hπ.2]⟩
  · intro a _ b _ hab; exact mul_left_cancel hab
  · intro π hπ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    refine ⟨Equiv.swap z z' * π, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨key z z' hz hz' π hπ.1, by simp [hπ.2]⟩
    · simp [← mul_assoc]

lemma card_EF_swap {s n : ℕ} (W : List (Fin n)) (k : Fin s) (hk : k.val = W.length) (z z' : Fin n)
    (hz : z ∉ W) (hz' : z' ∉ W) :
    (Finset.univ.filter (fun u : Fin s ↪ Fin n => EF W u ∧ u k = z)).card =
    (Finset.univ.filter (fun u : Fin s ↪ Fin n => EF W u ∧ u k = z')).card := by
  have key : ∀ (a b : Fin n), a ∉ W → b ∉ W → ∀ u : Fin s ↪ Fin n, EF W u →
      EF W (u.trans (Equiv.swap a b).toEmbedding) := by
    intro a b ha hb u hu i hi
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    rw [Equiv.swap_apply_of_ne_of_ne]
    · exact hu i hi
    · intro h'; exact ha (h' ▸ EF_mem hu i hi)
    · intro h'; exact hb (h' ▸ EF_mem hu i hi)
  apply Finset.card_bij (fun u _ => u.trans (Equiv.swap z z').toEmbedding)
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨key z z' hz hz' u hu.1, by simp [hu.2]⟩
  · intro a _ b _ hab
    ext i
    have := congrArg (fun f : Fin s ↪ Fin n => f i) hab
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this
    exact congrArg Fin.val ((Equiv.swap z z').injective this)
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨u.trans (Equiv.swap z z').toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨key z z' hz hz' u hu.1, by simp [hu.2]⟩
    · ext i; simp

lemma exists_not_mem {n : ℕ} (W : List (Fin n)) (h : W.length < n) : ∃ z, z ∉ W := by
  by_contra hc
  push Not at hc
  have : (Finset.univ : Finset (Fin n)) ⊆ W.toFinset := fun z _ => List.mem_toFinset.mpr (hc z)
  have h1 := Finset.card_le_card this
  simp at h1
  have := List.toFinset_card_le W
  omega

lemma PF_decomp {n : ℕ} (L W : List (Fin n)) (x : Fin n) (hx : x ∉ L) (hlen : L.length = W.length)
    (hWn : W.length < n) (hP : ∃ π, PF L W π) (F : Equiv.Perm (Fin n) → ℝ) :
    fmean (PF L W) F = (∑ z ∈ Finset.univ.filter (fun z => z ∉ W),
      fmean (PF (L ++ [x]) (W ++ [z])) F) / (Finset.univ.filter (fun z => z ∉ W)).card := by
  obtain ⟨z0, hz0⟩ := exists_not_mem W hWn
  obtain ⟨π0, hπ0⟩ := hP
  rw [fmean_decomp (PF L W) F (Finset.univ.filter (fun z => z ∉ W)) (fun π => π x)
    (fun π hπ => by simpa using PF_not_mem hπ hx)
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => PF L W π ∧ π x = z0)).card)
    (Finset.card_pos.mpr ⟨Equiv.swap (π0 x) z0 * π0, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact PF_extend hπ0 hx hz0⟩)
    (fun z hz => by
      convert card_PF_swap L W x z z0 (by simpa using hz) hz0 using 2 <;> (ext; simp))]
  congr 1
  apply Finset.sum_congr rfl; intro z _
  apply fmean_iff; intro π; rw [PF_append L W x z hlen]

lemma EF_decomp {s n : ℕ} (W : List (Fin n)) (hs : W.length < s) (hsn : s ≤ n)
    (hE : ∃ u : Fin s ↪ Fin n, EF W u) (F : (Fin s ↪ Fin n) → ℝ) :
    fmean (EF W) F = (∑ z ∈ Finset.univ.filter (fun z => z ∉ W),
      fmean (EF (W ++ [z])) F) / (Finset.univ.filter (fun z => z ∉ W)).card := by
  obtain ⟨z0, hz0⟩ := exists_not_mem W (by omega)
  obtain ⟨u0, hu0⟩ := hE
  rw [fmean_decomp (EF W) F (Finset.univ.filter (fun z => z ∉ W)) (fun u => u ⟨W.length, hs⟩)
    (fun u hu => by simpa using EF_not_mem hu hs)
    ((Finset.univ.filter (fun u : Fin s ↪ Fin n => EF W u ∧ u ⟨W.length, hs⟩ = z0)).card)
    (Finset.card_pos.mpr ⟨u0.trans (Equiv.swap (u0 ⟨W.length, hs⟩) z0).toEmbedding, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact EF_extend hu0 hs hz0⟩)
    (fun z hz => by
      convert card_EF_swap W ⟨W.length, hs⟩ rfl z z0 (by simpa using hz) hz0 using 2 <;> (ext; simp))]
  congr 1
  apply Finset.sum_congr rfl; intro z _
  apply fmean_iff; intro u; rw [EF_append W z hs]

lemma step {n s : ℕ} (hsn : s ≤ n) (L W : List (Fin n)) (x : Fin n) (hx : x ∉ L)
    (hlen : L.length = W.length) (hs : L.length < s)
    (hP : ∃ π, PF L W π) (hE : ∃ u : Fin s ↪ Fin n, EF W u)
    (Fp : Equiv.Perm (Fin n) → ℝ) (Fe : (Fin s ↪ Fin n) → ℝ)
    (h : ∀ z, z ∉ W → (∃ π, PF (L++[x]) (W++[z]) π) → (∃ u : Fin s ↪ Fin n, EF (W++[z]) u) →
      fmean (PF (L++[x]) (W++[z])) Fp = fmean (EF (W++[z])) Fe) :
    fmean (PF L W) Fp = fmean (EF W) Fe := by
  rw [PF_decomp L W x hx hlen (by omega) hP, EF_decomp W (by omega) hsn hE]
  congr 1
  apply Finset.sum_congr rfl; intro z hz
  have hz' : z ∉ W := by simpa using hz
  obtain ⟨π0, hπ0⟩ := hP
  obtain ⟨u0, hu0⟩ := hE
  apply h z hz'
  · exact ⟨_, (PF_append L W x z hlen _).mpr (PF_extend hπ0 hx hz')⟩
  · exact ⟨_, (EF_append W z (by omega) _).mpr (EF_extend hu0 (by omega) hz')⟩

end TestingEstimation.Dense.FE

noncomputable section
open TestingEstimation.Dense Finset
namespace TestingEstimation.Dense.FE
attribute [local instance] Classical.propDecidable

def addNew {n : ℕ} (L : List (Fin n)) (x : Fin n) : List (Fin n) := if x ∈ L then L else L ++ [x]

lemma addNew_of_mem {n : ℕ} {L : List (Fin n)} {x : Fin n} (h : x ∈ L) : addNew L x = L := by
  simp [addNew, h]

lemma addNew_of_not_mem {n : ℕ} {L : List (Fin n)} {x : Fin n} (h : x ∉ L) : addNew L x = L ++ [x] := by
  simp [addNew, h]

lemma mem_addNew {n : ℕ} (L : List (Fin n)) (x : Fin n) : x ∈ addNew L x := by
  by_cases h : x ∈ L
  · rw [addNew_of_mem h]; exact h
  · rw [addNew_of_not_mem h]; simp

lemma subset_addNew {n : ℕ} (L : List (Fin n)) (x a : Fin n) (ha : a ∈ L) : a ∈ addNew L x := by
  by_cases h : x ∈ L
  · rw [addNew_of_mem h]; exact ha
  · rw [addNew_of_not_mem h]; simp [ha]

lemma length_addNew {n : ℕ} (L : List (Fin n)) (x : Fin n) : (addNew L x).length ≤ L.length + 1 := by
  by_cases h : x ∈ L
  · rw [addNew_of_mem h]; omega
  · rw [addNew_of_not_mem h]; simp

lemma nodup_append_single {n : ℕ} {L : List (Fin n)} (hL : L.Nodup) {x : Fin n} (h : x ∉ L) :
    (L ++ [x]).Nodup :=
  List.nodup_append.mpr ⟨hL, by simp, by simpa using (fun a ha hax => h (hax ▸ ha) : ∀ a ∈ L, ¬a = x)⟩

lemma nodup_addNew {n : ℕ} {L : List (Fin n)} (hL : L.Nodup) (x : Fin n) : (addNew L x).Nodup := by
  by_cases h : x ∈ L
  · rw [addNew_of_mem h]; exact hL
  · rw [addNew_of_not_mem h]; exact nodup_append_single hL h

def sim {n s : ℕ} (J : Graph s) : QueryTree n Bool → List (Fin n) → Bool
  | .leaf a, _ => a
  | .query e next, L =>
      if h : (addNew (addNew L e.val.1) e.val.2).idxOf e.val.1 < s ∧
          (addNew (addNew L e.val.1) e.val.2).idxOf e.val.2 < s ∧
          (addNew (addNew L e.val.1) e.val.2).idxOf e.val.1 ≠
            (addNew (addNew L e.val.1) e.val.2).idxOf e.val.2 then
        sim J (next (J (mkEdge ⟨_, h.1⟩ ⟨_, h.2.1⟩ (fun hh => h.2.2 (congrArg Fin.val hh)))))
          (addNew (addNew L e.val.1) e.val.2)
      else false

lemma sim_query {n s : ℕ} (J : Graph s) (e : Edge n) (next : Bool → QueryTree n Bool) (L : List (Fin n))
    (h1 : (addNew (addNew L e.val.1) e.val.2).idxOf e.val.1 < s)
    (h2 : (addNew (addNew L e.val.1) e.val.2).idxOf e.val.2 < s)
    (h3 : (addNew (addNew L e.val.1) e.val.2).idxOf e.val.1 ≠
            (addNew (addNew L e.val.1) e.val.2).idxOf e.val.2) :
    sim J (.query e next) L =
      sim J (next (J (mkEdge ⟨_, h1⟩ ⟨_, h2⟩ (fun hh => h3 (congrArg Fin.val hh)))))
        (addNew (addNew L e.val.1) e.val.2) := by
  rw [sim, dif_pos ⟨h1, h2, h3⟩]

theorem claim {n s : ℕ} (hsn : s ≤ n) (G : Graph n) (φ : Bool → ℝ) : ∀ (t : QueryTree n Bool)
    (L W : List (Fin n)), L.Nodup → W.Nodup → L.length = W.length → L.length + 2 * depth t ≤ s →
    (∃ π, PF L W π) → (∃ u : Fin s ↪ Fin n, EF W u) →
    fmean (PF L W) (fun π => φ (t.run (induced G π.toEmbedding)))
      = fmean (EF (s := s) W) (fun u => φ (sim (induced G u) t L)) := by
  intro t
  induction t with
  | leaf a =>
    intro L W _ _ _ _ hP hE
    simp only [QueryTree.run, sim]
    rw [fmean_const _ _ hP, fmean_const _ _ hE]
  | query e next ih =>
    intro L W hL hW hlen hd hP hE
    have hxy : e.val.1 ≠ e.val.2 := ne_of_lt e.property
    have hdep : 1 ≤ depth (QueryTree.query e next) := by simp only [depth]; omega
    have hL1len := length_addNew L e.val.1
    have hL2len := length_addNew (addNew L e.val.1) e.val.2
    have hL2nd : (addNew (addNew L e.val.1) e.val.2).Nodup := nodup_addNew (nodup_addNew hL _) _
    have hxL2 : e.val.1 ∈ addNew (addNew L e.val.1) e.val.2 := subset_addNew _ _ _ (mem_addNew _ _)
    have hyL2 : e.val.2 ∈ addNew (addNew L e.val.1) e.val.2 := mem_addNew _ _
    have hix := List.idxOf_lt_length_of_mem hxL2
    have hiy := List.idxOf_lt_length_of_mem hyL2
    have hgx := List.getElem_idxOf hix
    have hgy := List.getElem_idxOf hiy
    have hne : (addNew (addNew L e.val.1) e.val.2).idxOf e.val.1 ≠
        (addNew (addNew L e.val.1) e.val.2).idxOf e.val.2 := by
      intro h; apply hxy
      have h1 : (addNew (addNew L e.val.1) e.val.2)[(addNew (addNew L e.val.1) e.val.2).idxOf e.val.1] =
          (addNew (addNew L e.val.1) e.val.2)[(addNew (addNew L e.val.1) e.val.2).idxOf e.val.2] := by
        simp only [h]
      rw [hgx, hgy] at h1; exact h1
    have hixs : (addNew (addNew L e.val.1) e.val.2).idxOf e.val.1 < s := by omega
    have hiys : (addNew (addNew L e.val.1) e.val.2).idxOf e.val.2 < s := by omega

    have final : ∀ W2 : List (Fin n), W2.Nodup → (addNew (addNew L e.val.1) e.val.2).length = W2.length →
        (∃ π, PF (addNew (addNew L e.val.1) e.val.2) W2 π) → (∃ u : Fin s ↪ Fin n, EF W2 u) →
        fmean (PF (addNew (addNew L e.val.1) e.val.2) W2)
          (fun π => φ ((QueryTree.query e next).run (induced G π.toEmbedding)))
        = fmean (EF (s := s) W2) (fun u => φ (sim (induced G u) (QueryTree.query e next) L)) := by
      intro W2 hW2 hlen2 hP2 hE2
      set L2 := addNew (addNew L e.val.1) e.val.2 with hL2def
      set ix := L2.idxOf e.val.1
      set iy := L2.idxOf e.val.2
      have hix2 : ix < W2.length := by omega
      have hiy2 : iy < W2.length := by omega
      have hWne : W2[ix] ≠ W2[iy] := by
        intro h; exact hne ((List.Nodup.getElem_inj_iff hW2).mp h)
      have hdn : ∀ b, L2.length + 2 * depth (next b) ≤ s := by
        intro b; have := depth_next_le e next b; omega
      rw [fmean_congr (PF L2 W2) _
        (fun π => φ ((next (G (mkEdge W2[ix] W2[iy] hWne))).run (induced G π.toEmbedding))),
        ih _ L2 W2 hL2nd hW2 hlen2 (hdn _) hP2 hE2]
      · apply fmean_congr; intro u hu
        rw [sim_query _ e next L hixs hiys hne]
        congr 3
        simp only [induced]
        rw [mapEdge_mkEdge]
        · congr 1
          apply mkEdge_congr
          · exact (hu ⟨ix, hixs⟩ hix2).symm
          · exact (hu ⟨iy, hiys⟩ hiy2).symm
        · intro h; exact hne (congrArg Fin.val (u.injective h))
      · intro π hπ
        simp only [QueryTree.run]
        congr 3
        simp only [induced, mapEdge, Equiv.coe_toEmbedding]
        unfold PF at hπ
        have hxπ : (L2.map π)[ix]'(by simp; omega) = π e.val.1 := by
          rw [List.getElem_map]; exact congrArg π hgx
        have hyπ : (L2.map π)[iy]'(by simp; omega) = π e.val.2 := by
          rw [List.getElem_map]; exact congrArg π hgy
        subst hπ
        congr 1
        apply mkEdge_congr
        · exact hxπ.symm
        · exact hyπ.symm

    have mid : ∀ W1 : List (Fin n), W1.Nodup → (addNew L e.val.1).length = W1.length →
        (∃ π, PF (addNew L e.val.1) W1 π) → (∃ u : Fin s ↪ Fin n, EF W1 u) →
        fmean (PF (addNew L e.val.1) W1)
          (fun π => φ ((QueryTree.query e next).run (induced G π.toEmbedding)))
        = fmean (EF (s := s) W1) (fun u => φ (sim (induced G u) (QueryTree.query e next) L)) := by
      intro W1 hW1 hlen1 hP1 hE1
      by_cases hy : e.val.2 ∈ addNew L e.val.1
      · have := addNew_of_mem hy
        have h := final W1 hW1 (by rw [this]; exact hlen1) (by rw [this]; exact hP1) hE1
        rw [this] at h; exact h
      · have hrw := addNew_of_not_mem hy
        apply step hsn _ W1 e.val.2 hy hlen1 (by omega) hP1 hE1
        intro z hz hPz hEz
        have := final (W1 ++ [z]) (nodup_append_single hW1 hz)
          (by rw [hrw]; simp [hlen1]) (by rw [hrw]; exact hPz) hEz
        rw [hrw] at this; exact this
    by_cases hx : e.val.1 ∈ L
    · have := addNew_of_mem hx
      have h := mid W (by exact hW) (by rw [this]; exact hlen) (by rw [this]; exact hP) hE
      rw [this] at h; exact h
    · have hrw := addNew_of_not_mem hx
      apply step hsn L W e.val.1 hx hlen (by omega) hP hE
      intro z hz hPz hEz
      have := mid (W ++ [z]) (nodup_append_single hW hz)
        (by rw [hrw]; simp [hlen]) (by rw [hrw]; exact hPz) hEz
      rw [hrw] at this; exact this

end TestingEstimation.Dense.FE

noncomputable section
open TestingEstimation.Dense Finset
namespace TestingEstimation.Dense.FE
attribute [local instance] Classical.propDecidable

def edgePerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Edge n ≃ Edge n where
  toFun := mapEdge π.toEmbedding
  invFun := mapEdge π.symm.toEmbedding
  left_inv e := by
    show mapEdge π.symm.toEmbedding (mapEdge π.toEmbedding e) = e
    rw [mapEdge_comp]
    have : π.toEmbedding.trans π.symm.toEmbedding = Function.Embedding.refl (Fin n) := by
      ext i; simp
    rw [this, mapEdge_refl]
  right_inv e := by
    show mapEdge π.toEmbedding (mapEdge π.symm.toEmbedding e) = e
    rw [mapEdge_comp]
    have : π.symm.toEmbedding.trans π.toEmbedding = Function.Embedding.refl (Fin n) := by
      ext i; simp
    rw [this, mapEdge_refl]

lemma editDistance_induced {n : ℕ} (G H : Graph n) (π : Equiv.Perm (Fin n)) :
    editDistance (induced G π.toEmbedding) (induced H π.toEmbedding) = editDistance G H := by
  unfold editDistance mean
  congr 1
  exact Fintype.sum_equiv (edgePerm π) _ _ (fun e => rfl)

lemma induced_perm_inv {n : ℕ} (H : Graph n) (π : Equiv.Perm (Fin n)) :
    induced (induced H π.symm.toEmbedding) π.toEmbedding = H := by
  rw [induced_induced]
  have : π.toEmbedding.trans π.symm.toEmbedding = Function.Embedding.refl (Fin n) := by
    ext i; simp
  rw [this, induced_refl]

lemma distance_induced {n : ℕ} (P : Property) (G : Graph n) (π : Equiv.Perm (Fin n)) :
    distance P (induced G π.toEmbedding) = distance P G := by
  unfold distance
  split_ifs with h1 h2
  · rfl
  · congr 1
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨H, hH, rfl⟩
      refine ⟨induced H π.symm.toEmbedding, (P.iso n H π.symm).mp hH, ?_⟩
      rw [← editDistance_induced G _ π, induced_perm_inv]
    · rintro ⟨H, hH, rfl⟩
      exact ⟨induced H π.toEmbedding, (P.iso n H π).mp hH, editDistance_induced G H π⟩
  · rfl

lemma mean_comm {α β : Type*} [Fintype α] [Fintype β] (F : α → β → ℝ) :
    mean (fun a => mean (fun b => F a b)) = mean (fun b => mean (fun a => F a b)) := by
  unfold mean
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

lemma mean_le_of {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ) (c : ℝ) (h : ∀ a, F a ≤ c) :
    mean F ≤ c := by
  unfold mean
  have hc : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hc]
  calc (∑ a, F a) ≤ ∑ _a : α, c := Finset.sum_le_sum (fun a _ => h a)
    _ = c * Fintype.card α := by simp [mul_comm]

lemma le_mean_of {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ) (c : ℝ) (h : ∀ a, c ≤ F a) :
    c ≤ mean F := by
  unfold mean
  have hc : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hc]
  calc c * Fintype.card α = ∑ _a : α, c := by simp [mul_comm]
    _ ≤ (∑ a, F a) := Finset.sum_le_sum (fun a _ => h a)

lemma fmean_true {X : Type*} [Fintype X] (p : X → Prop) (hp : ∀ x, p x) (F : X → ℝ) :
    fmean p F = mean F := by
  unfold fmean mean
  congr 1
  · apply Finset.sum_congr rfl; intro x _; rw [if_pos (hp x)]
  · congr 1; rw [Finset.filter_true_of_mem (fun x _ => hp x), Finset.card_univ]

def avgQ {X : Type*} [Fintype X] (g : X → ℚ) : ℚ := (∑ x, g x) / Fintype.card X

lemma avgQ_cast {X : Type*} [Fintype X] (g : X → ℚ) : ((avgQ g : ℚ) : ℝ) = mean (fun x => (g x : ℝ)) := by
  unfold avgQ mean; push_cast; rfl

lemma avgQ_bounds {X : Type*} [Fintype X] [Nonempty X] (g : X → ℚ) (h : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    0 ≤ avgQ g ∧ avgQ g ≤ 1 := by
  unfold avgQ
  have hc : (0:ℚ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun x _ => (h x).1)) hc.le
  · rw [div_le_one hc]
    calc (∑ x, g x) ≤ ∑ _x : X, (1:ℚ) := Finset.sum_le_sum (fun x _ => (h x).2)
      _ = Fintype.card X := by simp

lemma canon_fixed {n s d : ℕ} (hsn : s ≤ n) (hd : 2 * d ≤ s) (B : Procedure n Bool)
    (hB : ∀ G r, (B.tree r).queries G ≤ d) :
    ∃ f : Rule s, SymmetricRule f ∧ ∀ G : Graph n,
      graphRej f G = mean (fun π : Equiv.Perm (Fin n) =>
        probability B (induced G π.toEmbedding) (fun b => b = false)) := by
  have : Nonempty (Fin B.seeds) := ⟨⟨0, B.positive⟩⟩
  let T : Fin B.seeds → QueryTree n Bool := fun r => trunc true d (B.tree r)
  let f0 : Graph s → ℚ := fun J => avgQ (fun r : Fin B.seeds => if sim J (T r) [] = false then (1:ℚ) else 0)
  have hf0 : ∀ J, 0 ≤ f0 J ∧ f0 J ≤ 1 := fun J => avgQ_bounds _ (fun r => by split_ifs <;> norm_num)
  let fs : Graph s → ℚ := fun J => avgQ (fun σ : Equiv.Perm (Fin s) => f0 (induced J σ.toEmbedding))
  have hfs : ∀ J, 0 ≤ fs J ∧ fs J ≤ 1 := fun J => avgQ_bounds _ (fun σ => hf0 _)
  refine ⟨⟨fs, hfs⟩, ?_, ?_⟩
  · intro J τ
    show avgQ (fun σ : Equiv.Perm (Fin s) => f0 (induced (induced J τ.toEmbedding) σ.toEmbedding)) =
      avgQ (fun σ : Equiv.Perm (Fin s) => f0 (induced J σ.toEmbedding))
    unfold avgQ; congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
    simp only [induced_induced]
    congr 2
  · intro G
    unfold graphRej ruleValue
    simp only

    have h1 : mean (fun v : Fin s ↪ Fin n => ((fs (induced G v) : ℚ) : ℝ)) =
        mean (fun v : Fin s ↪ Fin n => ((f0 (induced G v) : ℚ) : ℝ)) := by
      simp only [fs, avgQ_cast]
      rw [mean_comm]
      have : ∀ σ : Equiv.Perm (Fin s), mean (fun v : Fin s ↪ Fin n => ((f0 (induced (induced G v) σ.toEmbedding)) : ℝ)) =
          mean (fun v : Fin s ↪ Fin n => ((f0 (induced G v) : ℚ) : ℝ)) := by
        intro σ
        unfold mean; congr 1
        let e : (Fin s ↪ Fin n) ≃ (Fin s ↪ Fin n) :=
          { toFun := fun v => σ.toEmbedding.trans v
            invFun := fun v => σ.symm.toEmbedding.trans v
            left_inv := fun v => by ext i; simp
            right_inv := fun v => by ext i; simp }
        exact Fintype.sum_equiv e _ _ (fun v => by simp only [induced_induced]; rfl)
      simp only [this]
      unfold mean; simp
    rw [h1]

    simp only [f0, avgQ_cast]
    rw [mean_comm]
    simp only [probability]
    conv_rhs => rw [mean_comm]
    congr 1; funext r
    have hdep : ([] : List (Fin n)).length + 2 * depth (T r) ≤ s := by
      have := depth_trunc true d (B.tree r); show 0 + 2 * depth (trunc true d (B.tree r)) ≤ s; omega
    have hc := claim hsn G (fun b => if b = false then (1:ℝ) else 0) (T r) [] [] (by simp) (by simp)
      rfl hdep ⟨1, by simp [PF]⟩ ⟨Fin.castLEEmb hsn, by intro i h; simp at h⟩
    rw [fmean_true _ (fun π => by simp [PF]), fmean_true _ (fun u => by intro i h; simp at h)] at hc
    have e1 : mean (fun v : Fin s ↪ Fin n => (((if sim (induced G v) (T r) [] = false then (1:ℚ) else 0) : ℚ) : ℝ)) =
        mean (fun u : Fin s ↪ Fin n => if sim (induced G u) (T r) [] = false then (1:ℝ) else 0) := by
      congr 1; funext v; split_ifs <;> simp
    rw [e1, ← hc]
    congr 1; funext π
    rw [run_trunc true _ (B.tree r) d (hB _ r)]
    by_cases h : QueryTree.run (induced G π.toEmbedding) (B.tree r) = false <;> simp [h]

end TestingEstimation.Dense.FE

noncomputable section
open TestingEstimation.Dense Finset
namespace TestingEstimation.Dense.FE
attribute [local instance] Classical.propDecidable

lemma logTwo_ge_one {τ : ℝ} (hτ : 0 < τ) (hτ3 : τ ≤ 1/3) : 1 ≤ logTwo (1/τ) := by
  unfold logTwo
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ h2, one_mul]
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ hτ]; linarith

lemma pow_le_tau {τ : ℝ} (hτ : 0 < τ) (hτ3 : τ ≤ 1/3) (M : ℕ) (hM : 6 * logTwo (1/τ) ≤ M) :
    (8/9:ℝ)^M ≤ τ := by
  have h2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl89 : Real.log (8/9) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have h6 : 6 * Real.log (8/9) ≤ - Real.log 2 := by
    have : Real.log ((8/9:ℝ)^6) ≤ Real.log (1/2) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, one_div, Real.log_inv] at this; push_cast at this; linarith
  have hLg : 0 ≤ logTwo (1/τ) := le_trans zero_le_one (logTwo_ge_one hτ hτ3)
  rw [← Real.log_le_log_iff (by positivity) hτ, Real.log_pow]
  have hlt : Real.log τ = - (logTwo (1/τ) * Real.log 2) := by
    unfold logTwo; rw [div_mul_cancel₀ _ h2.ne', one_div, Real.log_inv]; ring
  rw [hlt]
  calc (M:ℝ) * Real.log (8/9) ≤ (6 * logTwo (1/τ)) * Real.log (8/9) :=
        mul_le_mul_of_nonpos_right hM hl89.le
    _ = logTwo (1/τ) * (6 * Real.log (8/9)) := by ring
    _ ≤ logTwo (1/τ) * (- Real.log 2) := mul_le_mul_of_nonneg_left h6 hLg
    _ = - (logTwo (1/τ) * Real.log 2) := by ring

theorem canonical_main :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Property) (τ : ℝ) (q : ℝ),
      0 < τ → τ ≤ (1:ℝ)/3 →
      (∃ A : (n : ℕ) → Procedure n Bool, IsTester P τ A ∧ HasQueryBound A q) →
      ∃ s : ℕ, 2 ≤ s ∧ (s:ℝ) ≤ C * max 1 q * logTwo (1/τ) ∧
        ∀ n : ℕ, s ≤ n → ∃ f : Rule s,
          SymmetricRule f ∧ CanonicalGuarantees P τ n f := by
  refine ⟨28, by norm_num, ?_⟩
  rintro P τ q hτ hτ3 ⟨A, hA, hq⟩
  have hq0 : 0 ≤ q := by
    have := hq 0 (fun _ => false) ⟨0, (A 0).positive⟩
    exact le_trans (Nat.cast_nonneg _) this
  set q' := ⌊q⌋₊ with hq'def
  have hq' : ∀ n G r, ((A n).tree r).queries G ≤ q' := fun n G r => Nat.le_floor (hq n G r)
  set Lg := logTwo (1/τ) with hLgdef
  have hLg : 1 ≤ Lg := logTwo_ge_one hτ hτ3
  set M := ⌈6 * Lg⌉₊ with hMdef
  have hM : (8/9:ℝ)^M ≤ τ := pow_le_tau hτ hτ3 M (Nat.le_ceil _)
  have hM' : (M:ℝ) < 6 * Lg + 1 := Nat.ceil_lt_add_one (by linarith)
  set k := 2 * M with hkdef
  refine ⟨max 2 (2 * (k * q')), le_max_left _ _, ?_, ?_⟩
  · have hq'le : (q':ℝ) ≤ q := Nat.floor_le hq0
    have h1 : (1:ℝ) ≤ max 1 q := le_max_left _ _
    have h2 : q ≤ max 1 q := le_max_right _ _
    push_cast
    rcases le_total 2 (2 * (k * q')) with h | h
    · rw [max_eq_right (by exact_mod_cast h)]
      have hk : (k:ℝ) ≤ 14 * Lg := by
        rw [hkdef]; push_cast; nlinarith
      have : (2:ℝ) * ((k:ℝ) * q') ≤ 2 * (14 * Lg * max 1 q) := by
        have hq'0 : (0:ℝ) ≤ q' := Nat.cast_nonneg _
        have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
        nlinarith
      linarith
    · rw [max_eq_left (by exact_mod_cast h)]
      nlinarith
  · intro n hsn
    let B := amp (A n) k
    have hB : ∀ G r, (B.tree r).queries G ≤ k * q' := fun G r => queries_amp (A n) k q' (hq' n) G r
    obtain ⟨f, hfs, hf⟩ := canon_fixed hsn (le_max_right _ _) B hB
    refine ⟨f, hfs, fun G => ⟨fun hG => ?_, fun hfar => ?_⟩⟩
    · rw [hf G]
      apply mean_le_of; intro π
      have hmem : induced G π.toEmbedding ∈ P.graphs n := (P.iso n G π).mp hG
      exact le_trans (amp_reject_le (A n) _ ((hA n _).1 hmem) M) hM
    · rw [hf G]
      apply le_mean_of; intro π
      have hfar' : τ ≤ distance P (induced G π.toEmbedding) := by rw [distance_induced]; exact hfar
      have h1 := amp_accept_le (A n) _ ((hA n _).2 hfar') M
      have h2 := prob_true_add_false B (induced G π.toEmbedding)
      linarith

end TestingEstimation.Dense.FE

open TestingEstimation.Dense

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Property) (τ : ℝ) (q : ℝ),
      0 < τ → τ ≤ (1:ℝ)/3 →
      (∃ A : (n : ℕ) → Procedure n Bool, IsTester P τ A ∧ HasQueryBound A q) →
      ∃ s : ℕ, 2 ≤ s ∧ (s:ℝ) ≤ C * max 1 q * logTwo (1/τ) ∧
        ∀ n : ℕ, s ≤ n → ∃ f : Rule s,
          SymmetricRule f ∧ CanonicalGuarantees P τ n f :=
  TestingEstimation.Dense.FE.canonical_main
