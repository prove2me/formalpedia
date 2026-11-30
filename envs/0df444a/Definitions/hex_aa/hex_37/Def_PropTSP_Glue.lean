-- Prove2me | Definitions.hex_aa.hex_37.Def_PropTSP_Glue
-- name    : PropTSP_Glue
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:32:55.753919+00:00
-- url     : https://prove2.me/theorems/aa37d715-9b88-4be7-b4c4-dcc533933558
-- title:
--   Proportional TSP: assembly of Theorem 1.1 from phase specifications
-- statement:
--   Assembly of Theorem 1.1 of Fang–Guo–Lu–Yao, in three steps.
--
--   1. The mathematical interface statements are instantiated with their proofs.
--   2. An admissible optimal tour exists: it combines the symbolic perturbation, Theorem 2.8, coverage of the generated family, and the block decomposition of tours.
--   3. The top-level program (independent set, relabelling, then either the answer $[0]$ or the dynamic programs) is shown to produce a correct headline output within time $2^{38}(n+1)^{13}\gamma^n$.
--
--   The final statement derives the target theorem from the five phase specifications and the compiler correctness theorems.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_4f.hex_d0.Def_PropTSP_A2
import Definitions.hex_78.hex_f0.Def_PropTSP_B
import Definitions.hex_d3.hex_40.Def_PropTSP_Math1
import Definitions.hex_85.hex_11.Def_PropTSP_Base
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
theorem theorem_2_8_i {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (G : SimpleGraph (Vertex m k)) (hG : SectionGraph G)
    (w : Sym2 (Vertex m k) → ℝ) (H : Finset (Sym2 (Vertex m k)))
    (hH : OptimalTour G w H) :
    ∃ a : Fin m → ℝ,
      (∀ r, ∃ l, s(Sum.inl l, Sum.inr r) ∈ H ∧ TightEdge (cross w) a Finset.univ l r) ∧
      ∃ A : Assignment m k,
        (∀ r, s(Sum.inl (A r), Sum.inr r) ∈ H) ∧ TightAssignment (cross w) a A ∧
        MinimumAssignment (cross w) (load A) A ∧
        (Generic (cross w) → balanced (load A) ∧ A = canonical (cross w) (load A)) := theorem_2_8_i_pf hk hkm G hG w H hH
theorem coverage {m k : ℕ} [NeZero m] [NeZero k] (hkm : k ≤ m)
    (w : Fin m → Fin k → ℝ) (hw : Generic w) (d : Load m) (hd : FeasBal k d)
    (U : Finset (Vertex m k)) (hU : Compatible (canonical w d) U) :
    U ∈ family (canonical w) := coverage_pf hkm w hw d hd U hU
theorem realization {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (hkm : k ≤ m)
    (G : SimpleGraph (Vertex m k)) (hR : ∀ r s, ¬ G.Adj (.inr r) (.inr s))
    (w : Sym2 (Vertex m k) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      Generic (cross (fun e => realize ε (symbolicCosts G w e))) ∧
      (∀ d : Load m, ∑ l, d l = k →
        canonical (cross (fun e => realize ε (symbolicCosts G w e))) d =
          canonicalBy lexLE (cross (symbolicCosts G w)) d) ∧
      (∀ H : Finset (Sym2 (Vertex m k)),
        OptimalTour (completedGraph G) (fun e => realize ε (symbolicCosts G w e)) H ↔
          SymbolicOptimal (completedGraph G) (symbolicCosts G w) H) := realization_pf hk hkm G hR w
theorem canonBy_eq_of_lexmin {m k : ℕ} [NeZero m] (G : SimpleGraph (Vertex m k))
    (w : Sym2 (Vertex m k) → ℝ) (d : Load m) (A : Assignment m k) (hA : load A = d)
    (hmin : ∀ B : Assignment m k, load B = d →
      lexLE (assignmentCost (cross (symbolicCosts G w)) A)
            (assignmentCost (cross (symbolicCosts G w)) B)) :
    A = canonicalBy lexLE (cross (symbolicCosts G w)) d := canonBy_eq_of_lexmin_pf G w d A hA hmin
theorem famBound_le {m k : ℕ} [NeZero m] (hk : 1 ≤ k) (z : ℝ) (hz : 1 ≤ z) :
    (famBound m k : ℝ) ≤
      2 * m * (2 : ℝ) ^ ((k : ℤ) - (m : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ m := famBound_le_pf hk z hz
theorem gamma_facts (α : ℝ) (h1 : 3 / 7 < α) (h2 : α ≤ 1 / 2) :
    ∃ γ z : ℝ, 1 ≤ z ∧ GammaValue α γ ∧ γ = gammaExpr α z ∧ 0 < γ ∧ γ < 2 ∧ 2 ≤ γ ^ 2 ∧
      (∀ n k : ℕ, α * n ≤ k → k ≤ n →
        (2 : ℝ) ^ ((k : ℤ) - ((n - k : ℕ) : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ (n - k) ≤ γ ^ n) ∧
      (∀ n k : ℕ, α * n ≤ k → k ≤ n → (3 : ℝ) ^ (n - k) ≤ γ ^ n) := gamma_facts_pf α h1 h2
theorem block_chain {m k : ℕ} (G : SimpleGraph (Vertex m k))
    (hR : ∀ r s, ¬ G.Adj (.inr r) (.inr s))
    (H : Finset (Sym2 (Vertex m k))) (hH : IsTour G H) (A : Assignment m k)
    (hA : ∀ r, s(Sum.inl (A r), Sum.inr r) ∈ H) (hbal : ∀ l, load A l ≤ 2) (s : Fin k) :
    ∃ xs : List (Vertex m k), cycleEdges xs = H ∧ 3 ≤ xs.length ∧ xs.Nodup ∧
      xs.toFinset = Finset.univ ∧ xs.head? = some (.inr s) ∧
      ∃ bl : List ℕ, (∀ b ∈ bl, 1 ≤ b ∧ b ≤ 3) ∧ 1 + bl.sum = xs.length ∧
        ∀ j, 1 ≤ j → j ≤ bl.length → Compatible A (xs.take (1 + (bl.take j).sum)).toFinset := block_chain_pf G hR H hH A hA hbal s
theorem no_tour_of_large_indep {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))
    (hR : Independent G R) (h : n < 2 * R.card) : ¬ ∃ H, IsTour G H := no_tour_of_large_indep_pf G R hR h
end
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
namespace G1
theorem list_toFinset_map {V W : Type} [DecidableEq V] [DecidableEq W] (f : V → W) (l : List V) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext x; simp
theorem cycleEdges_map {V W : Type} [DecidableEq V] [DecidableEq W] (f : V → W) (xs : List V) :
    cycleEdges (xs.map f) = (cycleEdges xs).image (Sym2.map f) := by
  unfold cycleEdges
  rw [Finset.image_image]
  have : (xs.map f).zip ((xs.map f).drop 1 ++ (xs.map f).take 1) =
      (xs.zip (xs.drop 1 ++ xs.take 1)).map (Prod.map f f) := by
    rw [← List.map_drop, ← List.map_take, ← List.map_append, List.zip_map]
  rw [this, list_toFinset_map, Finset.image_image]
  rfl
theorem isTour_comap {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph W) (e : V ≃ W) (H : Finset (Sym2 W)) (hH : IsTour G H) :
    IsTour (G.comap e) (H.image (Sym2.map e.symm)) := by
  obtain ⟨xs, h3, hnd, hfin, rfl, hed⟩ := hH
  refine ⟨xs.map e.symm, by simpa using h3, hnd.map e.symm.injective, ?_, ?_, ?_⟩
  · ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_univ, iff_true]
    refine ⟨e v, ?_, by simp⟩
    have : e v ∈ xs.toFinset := by rw [hfin]; exact Finset.mem_univ _
    simpa using this
  · rw [cycleEdges_map]
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := hed y hy
    induction y using Sym2.ind with
    | _ a b => simpa [SimpleGraph.comap_adj] using this
theorem tourCost_image {V W : Type} [DecidableEq V] [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) (w : Sym2 W → ℝ) (H : Finset (Sym2 V)) :
    tourCost w (H.image (Sym2.map f)) = tourCost (fun e => w (e.map f)) H := by
  unfold tourCost
  rw [Finset.sum_image]
  intro x _ y _ h
  exact Sym2.map.injective hf h
theorem sum_load {m k : ℕ} (A : Assignment m k) : ∑ l, load A l = k := by
  unfold load
  rw [← Finset.card_eq_sum_card_fiberwise (f := A) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp
theorem firstPositive_pos {m : ℕ} [NeZero m] (d : Load m) (h : ∃ l, 0 < d l) :
    0 < d (firstPositive d) := by
  unfold firstPositive
  cases hf : (List.finRange m).find? (fun l => decide (0 < d l)) with
  | some l =>
    have := List.find?_some hf
    simpa using this
  | none =>
    exfalso
    obtain ⟨l, hl⟩ := h
    have := List.find?_eq_none.mp hf l (List.mem_finRange l)
    simp [hl] at this
theorem sum_dj {m k : ℕ} [NeZero m] (d : Load m) (hd : ∑ l, d l = k) (hk : 1 ≤ k) (j : Fin m) :
    ∑ l, dj d j l = k := by
  have hpos : 0 < d (firstPositive d) := by
    apply firstPositive_pos
    by_contra hc
    push Not at hc
    have : ∑ l, d l = 0 := Finset.sum_eq_zero (fun l _ => by have := hc l; omega)
    omega
  unfold dj plusUnit removeFirst
  rw [Finset.sum_add_distrib]
  have h1 : ∑ l, unitLoad j l = 1 := by simp [unitLoad]
  have h2 : ∑ l, (d l - unitLoad (firstPositive d) l) + 1 = ∑ l, d l := by
    have hu : ∑ l, unitLoad (firstPositive d) l = 1 := by simp [unitLoad]
    rw [← hu, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    have : unitLoad (firstPositive d) l ≤ d l := by
      unfold unitLoad; split_ifs with h
      · subst h; omega
      · omega
    omega
  omega
theorem family_congr {m k : ℕ} [NeZero m] [NeZero k] (Ad Ad' : Load m → Assignment m k)
    (h : ∀ d : Load m, ∑ l, d l = k → Ad d = Ad' d) : family Ad = family Ad' := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  unfold family
  apply Finset.biUnion_congr rfl
  intro e he
  have hd : ∑ l, toLoad e l = k := by
    simpa [balLoads, toLoad] using he
  set d := toLoad e
  have hA : Ad d = Ad' d := h d hd
  have hrj : rj Ad d = rj Ad' d := by
    funext j; unfold rj; rw [hA, h _ (sum_dj d hd hk j)]
  have hpar : par Ad d = par Ad' d := by
    funext j; unfold par; rw [hrj, hA]
  have hcl : climb Ad d = climb Ad' d := by
    funext t l
    induction t with
    | zero => rfl
    | succ t ih => simp only [climb, ih, hpar]
  have hcol : color Ad d = color Ad' d := by
    funext mask l; unfold color; rw [hcl]
  have hgen : genSet Ad d = genSet Ad' d := by
    funext mask; unfold genSet; rw [hcol, hA]
  rw [hgen]
end G1
open G1 in
theorem famN_card_le_pf {n m k : ℕ} [NeZero m] [NeZero k] (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) : (famN G w ρ).card ≤ famBound m k := by
  unfold famN famBound family
  refine (Finset.card_image_le).trans ?_
  refine (Finset.card_biUnion_le).trans ?_
  apply Finset.sum_le_sum
  intro e _
  exact (Finset.card_image_le).trans (by simp)
end
end PTSP
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
namespace G1
theorem fst_sum' {α A B : Type} [AddCommMonoid A] [AddCommMonoid B] (s : Finset α) (f : α → A × B) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := map_sum (AddMonoidHom.fst A B) f s
theorem snd_sum' {α A B : Type} [AddCommMonoid A] [AddCommMonoid B] (s : Finset α) (f : α → A × B) :
    (∑ x ∈ s, f x).2 = ∑ x ∈ s, (f x).2 := map_sum (AddMonoidHom.snd A B) f s
theorem tour_fst {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ)
    (H : Finset (Sym2 (Vertex m k))) :
    (tourCost (symbolicCosts G w) H).1 = ∑ e ∈ H, (if e ∈ G.edgeSet then (0 : ℤ) else 1) := by
  unfold tourCost; rw [fst_sum']
  apply Finset.sum_congr rfl; intro e _
  unfold symbolicCosts; split_ifs <;> rfl
theorem tour_snd {m k : ℕ} (G : SimpleGraph (Vertex m k)) (w : Sym2 (Vertex m k) → ℝ)
    (H : Finset (Sym2 (Vertex m k))) (hH : ∀ e ∈ H, e ∈ G.edgeSet) :
    (tourCost (symbolicCosts G w) H).2.1 = tourCost w H := by
  unfold tourCost; rw [snd_sum', fst_sum']
  apply Finset.sum_congr rfl; intro e he
  unfold symbolicCosts; rw [if_pos (hH e he)]
theorem lexLE_fst {x y : SymbolicCost} (h : lexLE x y) : x.1 ≤ y.1 := by
  rcases h with h | ⟨h, _⟩ <;> omega
theorem lexLE_snd {x y : SymbolicCost} (h : lexLE x y) (h1 : x.1 = y.1) : x.2.1 ≤ y.2.1 := by
  rcases h with h | ⟨_, h | ⟨h, _⟩⟩
  · omega
  · exact h.le
  · exact h.le
theorem isTour_mono {V : Type} [Fintype V] [DecidableEq V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) {H : Finset (Sym2 V)} (hH : IsTour G₁ H) : IsTour G₂ H := by
  obtain ⟨xs, a, b, c, d, e⟩ := hH
  exact ⟨xs, a, b, c, d, fun x hx => SimpleGraph.edgeSet_mono hle (e x hx)⟩
end G1
open G1 in
theorem exists_admissible_opt_pf {n m k : ℕ} [NeZero m] [NeZero k] (hkm : k ≤ m)
    (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
    (hR : Independent G (Finset.univ.image (fun r : Fin k => ρ (.inr r))))
    (hT : ∃ H, IsTour G H) :
    ∃ ys, Admissible G (famN G w ρ) (ρ (.inr 0)) ys ∧
      ∀ H, IsTour G H → tourCost w (cycleEdges ys) ≤ tourCost w H := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  set Gp := G' G ρ with hGp
  set wp := w' w ρ with hwp
  have hRp : ∀ r s, ¬ Gp.Adj (.inr r) (.inr s) := by
    intro r s h
    simp only [hGp, G', SimpleGraph.comap_adj] at h
    exact hR _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩) _
      (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩) h
  obtain ⟨ε, -, hgen, hcan, hopt⟩ := realization hk hkm Gp hRp wp
  set rw : Sym2 (Vertex m k) → ℝ := fun e => realize ε (symbolicCosts Gp wp e) with hrw
  set Gc := completedGraph Gp with hGc
  have hSec : SectionGraph Gc := by
    refine ⟨?_, ?_⟩
    · intro r s h
      simp only [hGc, completedGraph, SimpleGraph.fromRel_adj] at h
      obtain ⟨-, h | h⟩ := h
      · rcases h with h | ⟨l, r', h1, -⟩
        · exact hRp r s h
        · cases h1
      · rcases h with h | ⟨l, r', h1, -⟩
        · exact hRp s r h
        · cases h1
    · intro l r
      simp only [hGc, completedGraph, SimpleGraph.fromRel_adj]
      exact ⟨Sum.inl_ne_inr, Or.inl (Or.inr ⟨l, r, rfl, rfl⟩)⟩
  have hle : Gp ≤ Gc := by
    intro x y h
    simp only [hGc, completedGraph, SimpleGraph.fromRel_adj]
    exact ⟨Gp.ne_of_adj h, Or.inl (Or.inl h)⟩
  have tourp : ∀ H, IsTour G H → IsTour Gp (H.image (Sym2.map ρ.symm)) :=
    fun H hH => isTour_comap G ρ H hH
  have costp : ∀ H : Finset (Sym2 (Fin n)), tourCost wp (H.image (Sym2.map ρ.symm)) = tourCost w H := by
    intro H
    rw [tourCost_image _ ρ.symm.injective]
    unfold tourCost; apply Finset.sum_congr rfl; intro e _
    simp only [hwp, w', Sym2.map_map]
    congr 1
    induction e using Sym2.ind with
    | _ a b => simp
  obtain ⟨H0, hH0⟩ := hT
  set S := Finset.univ.filter (fun H : Finset (Sym2 (Vertex m k)) => IsTour Gc H) with hS
  have hSne : S.Nonempty :=
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isTour_mono hle (tourp H0 hH0)⟩⟩
  obtain ⟨Hs, hHsS, hmin⟩ := S.exists_min_image (tourCost rw) hSne
  have hHsT : IsTour Gc Hs := (Finset.mem_filter.mp hHsS).2
  have hOpt : OptimalTour Gc rw Hs :=
    ⟨hHsT, fun H' h' => hmin H' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)⟩
  have hSym := (hopt Hs).mp hOpt
  have hHsE : ∀ e ∈ Hs, e ∈ Gp.edgeSet := by
    have h1 := lexLE_fst (hSym.2 _ (isTour_mono hle (tourp H0 hH0)))
    have hz : (tourCost (symbolicCosts Gp wp) (H0.image (Sym2.map ρ.symm))).1 = 0 := by
      rw [tour_fst]
      apply Finset.sum_eq_zero; intro e he
      rw [if_pos]
      obtain ⟨_, _, _, _, _, hed⟩ := tourp H0 hH0
      exact hed e he
    rw [hz, tour_fst] at h1
    have hnn : ∀ e ∈ Hs, (0 : ℤ) ≤ if e ∈ Gp.edgeSet then 0 else 1 := by
      intro e _; split_ifs <;> norm_num
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm h1 (Finset.sum_nonneg hnn))
    intro e he
    have := h0 e he
    by_contra hc
    rw [if_neg hc] at this
    exact one_ne_zero this
  have hHsTp : IsTour Gp Hs := by
    obtain ⟨xs, a, b, c, d, -⟩ := hHsT
    exact ⟨xs, a, b, c, d, hHsE⟩
  have hHsMin : ∀ H', IsTour Gp H' → tourCost wp Hs ≤ tourCost wp H' := by
    intro H' hH'
    have hl := hSym.2 H' (isTour_mono hle hH')
    have hE' : ∀ e ∈ H', e ∈ Gp.edgeSet := by
      obtain ⟨_, _, _, _, _, hed⟩ := hH'; exact hed
    have f1 : (tourCost (symbolicCosts Gp wp) Hs).1 = 0 := by
      rw [tour_fst]; exact Finset.sum_eq_zero (fun e he => if_pos (hHsE e he))
    have f2 : (tourCost (symbolicCosts Gp wp) H').1 = 0 := by
      rw [tour_fst]; exact Finset.sum_eq_zero (fun e he => if_pos (hE' e he))
    have := lexLE_snd hl (by rw [f1, f2])
    rwa [tour_snd _ _ _ hHsE, tour_snd _ _ _ hE'] at this
  obtain ⟨a, -, A, hAH, -, -, hg⟩ := theorem_2_8_i hk hkm Gc hSec rw Hs hOpt
  obtain ⟨hbal, hAeq⟩ := hg hgen
  have hsum : ∑ l, load A l = k := sum_load A
  have hfam : family (canonical (cross rw)) = family (Canon G w ρ) :=
    family_congr _ _ (fun d hd => hcan d hd)
  obtain ⟨xs, hce, h3, hnd, hfin, hhead, bl, hbl, hblsum, hcomp⟩ :=
    block_chain Gc hSec.1 Hs hHsT A hAH hbal 0
  refine ⟨xs.map ρ, ⟨⟨by simpa using h3, hnd.map ρ.injective, ?_, ?_⟩, ?_, bl, hbl,
    by simpa using hblsum, ?_⟩, ?_⟩
  · ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_univ, iff_true]
    refine ⟨ρ.symm v, ?_, by simp⟩
    have : ρ.symm v ∈ xs.toFinset := by rw [hfin]; exact Finset.mem_univ _
    simpa using this
  · rw [cycleEdges_map, hce]
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨f, hf, rfl⟩ := he
    have := hHsE f hf
    induction f using Sym2.ind with
    | _ x y => simpa [hGp, G', SimpleGraph.comap_adj] using this
  · rw [List.head?_map, hhead]; rfl
  · intro j h1 h2
    have hc := hcomp j h1 h2
    have hcov := coverage hkm (cross rw) hgen (load A) ⟨hsum, hbal⟩ _ (by rw [← hAeq]; exact hc)
    rw [hfam] at hcov
    unfold famN
    rw [Finset.mem_image]
    refine ⟨_, hcov, ?_⟩
    rw [← List.map_take, list_toFinset_map, Finset.map_eq_image]
    rfl
  · intro H hH
    have e1 : cycleEdges (xs.map ρ) = Hs.image (Sym2.map ρ) := by rw [cycleEdges_map, hce]
    rw [e1, tourCost_image _ ρ.injective, ← costp H]
    exact hHsMin _ (tourp H hH)
end
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
theorem exists_admissible_opt {n m k : ℕ} [NeZero m] [NeZero k] (hkm : k ≤ m)
    (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
    (hR : Independent G (Finset.univ.image (fun r : Fin k => ρ (.inr r))))
    (hT : ∃ H, IsTour G H) :
    ∃ ys, Admissible G (famN G w ρ) (ρ (.inr 0)) ys ∧
      ∀ H, IsTour G H → tourCost w (cycleEdges ys) ≤ tourCost w H := exists_admissible_opt_pf hkm G w ρ hR hT
theorem famN_card_le {n m k : ℕ} [NeZero m] [NeZero k] (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) : (famN G w ρ).card ≤ famBound m k := famN_card_le_pf G w ρ
end
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
def branch (p3 bt : Stmt) (p4 : Stmt → Stmt) (p5 : Stmt) : Stmt :=
  .seq (.nconst 250 3) (.seq (.nconst 251 0)
    (.ite (.nlt 0 250) (.emit 251) (.ite (.nlt 2 1) (.emit 251) (.seq p3 (.seq (p4 bt) p5)))))
def mainProg (p1 p2 p3 bt : Stmt) (p4 : Stmt → Stmt) (p5 : Stmt) : Stmt :=
  .seq p1 (.seq p2 (branch p3 bt p4 p5))
namespace Glue
theorem tour_length_le {n : ℕ} {G : SimpleGraph (Fin n)} {H : Finset (Sym2 (Fin n))}
    (h : IsTour G H) : 3 ≤ n := by
  obtain ⟨xs, h3, hnd, -, -, -⟩ := h
  have := hnd.length_le_card
  simp at this; omega
theorem card_of_equiv {n m k : ℕ} (ρ : Vertex m k ≃ Fin n) : m + k = n := by
  have := Fintype.card_congr ρ
  simpa using this
def rlist {n m k : ℕ} (ρ : Vertex m k ≃ Fin n) : List (Fin n) :=
  (List.finRange k).map (fun r => ρ (.inr r))
theorem rlist_nodup {n m k : ℕ} (ρ : Vertex m k ≃ Fin n) : (rlist ρ).Nodup := by
  unfold rlist
  refine List.Nodup.map ?_ (List.nodup_finRange k)
  intro a b h
  have := ρ.injective h
  simpa using this
theorem rlist_toFinset {n m k : ℕ} (ρ : Vertex m k ≃ Fin n) :
    (rlist ρ).toFinset = Finset.univ.image (fun r : Fin k => ρ (.inr r)) := by
  ext x; simp [rlist]
theorem rlist_length {n m k : ℕ} (ρ : Vertex m k ≃ Fin n) : (rlist ρ).length = k := by
  simp [rlist]
theorem image_card {n m k : ℕ} (ρ : Vertex m k ≃ Fin n) :
    (Finset.univ.image (fun r : Fin k => ρ (.inr r))).card = k := by
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h; have := ρ.injective h; simpa using this
theorem headline_of {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (hmis : IsMIS G (Finset.univ.image (fun r : Fin k => ρ (.inr r))))
    (ans : List ℕ) (hans : AnswerOutput G w ans) :
    HeadlineOutput G w (k :: ((List.finRange k).map (fun r => (ρ (.inr r) : ℕ)) ++ ans)) := by
  refine ⟨rlist ρ, ans, rlist_nodup ρ, ?_, ?_, ?_, hans⟩
  · rw [rlist_toFinset]; exact hmis.1
  · intro S hS
    have := hmis.2 S hS
    rw [image_card] at this; rw [rlist_length]; exact this
  · rw [rlist_length]; simp [rlist, List.map_map]
theorem answer_zero_small {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (hn : n < 3) :
    AnswerOutput G w [0] := by
  left; refine ⟨rfl, ?_⟩
  rintro ⟨H, hH⟩; have := tour_length_le hH; omega
theorem answer_zero_big {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (hmis : IsMIS G (Finset.univ.image (fun r : Fin k => ρ (.inr r))))
    (hmk : m < k) : AnswerOutput G w [0] := by
  left; refine ⟨rfl, ?_⟩
  apply no_tour_of_large_indep G _ hmis.1
  rw [image_card]; have := card_of_equiv ρ; omega
theorem tourList_length {n : ℕ} {G : SimpleGraph (Fin n)} {xs : List (Fin n)}
    (h : IsTourList G xs) : xs.length = n := by
  obtain ⟨-, hnd, hfin, -⟩ := h
  have h1 := List.toFinset_card_of_nodup hnd
  rw [hfin] at h1; simpa using h1.symm
theorem answer_of_dp {n m k : ℕ} [NeZero m] [NeZero k] (hkm : k ≤ m)
    (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
    (hmis : IsMIS G (Finset.univ.image (fun r : Fin k => ρ (.inr r))))
    (ans : List ℕ) (h : DPAnswer G w (famN G w ρ) (ρ (.inr 0)) ans) : AnswerOutput G w ans := by
  by_cases hT : ∃ H, IsTour G H
  · obtain ⟨ys, hys, hopt⟩ := exists_admissible_opt hkm G w ρ hmis.1 hT
    rcases h with ⟨-, hno⟩ | ⟨xs, rfl, hxs, hle⟩
    · exact absurd hys (hno ys)
    · right
      refine ⟨xs, rfl, tourList_length hxs, hxs.2.1, hxs.2.2.1, ?_⟩
      refine ⟨⟨xs, hxs.1, hxs.2.1, hxs.2.2.1, rfl, hxs.2.2.2⟩, fun H' hH' => ?_⟩
      exact (hle ys hys).trans (hopt H' hH')
  · rcases h with ⟨rfl, -⟩ | ⟨xs, rfl, hxs, -⟩
    · left; exact ⟨rfl, hT⟩
    · exact absurd ⟨_, ⟨xs, hxs.1, hxs.2.1, hxs.2.2.1, rfl, hxs.2.2.2⟩⟩ hT
theorem not_writes {lo hi a : ℕ} {As : List ℕ} (h1 : ¬ (lo ≤ a ∧ a < hi))
    (h2 : ∀ A ∈ As, ¬ InArr A a) : ¬ Writes lo hi As a := by
  rintro (h | ⟨A, hA, h⟩)
  · exact h1 h
  · exact h2 A hA h
theorem frame_scalar {σ σ' : HState} {lo hi a : ℕ} {As : List ℕ}
    (hf : Frame (Writes lo hi As) σ σ') (ha : (a < lo ∨ hi ≤ a) ∧ a < 1024) :
    σ'.nat a = σ.nat a := by
  apply hf; apply not_writes
  · omega
  · rintro A - ⟨i, rfl⟩; unfold arrAddr at ha; omega
theorem frame_arr {σ σ' : HState} {lo hi A i : ℕ} {As : List ℕ}
    (hf : Frame (Writes lo hi As) σ σ') (hhi : hi ≤ 1024) (hA : A < 64)
    (hAs : ∀ B ∈ As, B < 64) (hnot : A ∉ As) :
    σ'.arr A i = σ.arr A i := by
  simp only [arr_def]
  apply hf; apply not_writes
  · unfold arrAddr; omega
  · rintro B hB ⟨j, hj⟩
    rw [arrAddr_inj hA (hAs B hB)] at hj
    exact hnot (hj.1 ▸ hB)
theorem enc_frame {n m k : ℕ} {σ σ' : HState} {ρ : Vertex m k ≃ Fin n} {lo hi : ℕ} {As : List ℕ}
    (h : Enc σ ρ) (hf : Frame (Writes lo hi As) σ σ') (hlo : 3 ≤ lo) (hhi : hi ≤ 1024)
    (hAs : ∀ B ∈ As, 5 ≤ B ∧ B < 64) : Enc σ' ρ := by
  have hAs' : ∀ B ∈ As, B < 64 := fun B hB => (hAs B hB).2
  have n2 : (2:ℕ) ∉ As := fun h => by have := hAs 2 h; omega
  have n3 : (3:ℕ) ∉ As := fun h => by have := hAs 3 h; omega
  have n4 : (4:ℕ) ∉ As := fun h => by have := hAs 4 h; omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [frame_scalar hf (by omega)]; exact h0
  · rw [frame_scalar hf (by omega)]; exact h1
  · rw [frame_scalar hf (by omega)]; exact h2
  · intro l; rw [frame_arr hf hhi (by norm_num) hAs' n3]; exact h3 l
  · intro r; rw [frame_arr hf hhi (by norm_num) hAs' n2]; exact h4 r
  · intro l; rw [frame_arr hf hhi (by norm_num) hAs' n4]; exact h5 l
  · intro r; rw [frame_arr hf hhi (by norm_num) hAs' n4]; exact h6 r
theorem zero_frame {σ σ' : HState} {lo hi A : ℕ} {As : List ℕ} (h : ZeroArr σ A)
    (hf : Frame (Writes lo hi As) σ σ') (hhi : hi ≤ 1024) (hA : A < 64)
    (hAs : ∀ B ∈ As, B < 64) (hnot : A ∉ As) : ZeroArr σ' A := by
  intro i; rw [frame_arr hf hhi hA hAs hnot]; exact h i
theorem enc_setN {n m k : ℕ} {σ : HState} {ρ : Vertex m k ≃ Fin n} (h : Enc σ ρ) {x v : ℕ}
    (hx1 : 3 ≤ x) (hx2 : x < 1000) : Enc (σ.setN x v) ρ :=
  enc_frame (lo := x) (hi := x + 1) (As := []) h
    (by intro a ha; simp only [setN_nat]; rw [if_neg]; rintro rfl; exact ha (Or.inl ⟨le_rfl, by omega⟩))
    hx1 (by omega) (by simp)
theorem enc_tick {n m k : ℕ} {σ : HState} {ρ : Vertex m k ≃ Fin n} (h : Enc σ ρ) : Enc σ.tick ρ := h
theorem zero_setN {σ : HState} {A x v : ℕ} (h : ZeroArr σ A) (hx : x < 1024) :
    ZeroArr (σ.setN x v) A := by
  intro i; simp only [arr_def, setN_nat]; rw [if_neg (arrAddr_ne_var hx)]; exact h i
theorem mis_card_pos {n : ℕ} {G : SimpleGraph (Fin n)} {R : Finset (Fin n)} (h : IsMIS G R)
    (hn : 1 ≤ n) : 1 ≤ R.card := by
  have := h.2 {⟨0, hn⟩} (by intro x hx y hy; simp at hx hy; subst hx; subst hy; exact G.irrefl)
  simpa using this
end Glue
end
end PTSP
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
namespace Glue
theorem Mb_ge (n : ℕ) : 3 ≤ Mb n := by
  unfold Mb
  calc 3 ≤ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (8 * (n + 4) ^ 2) := Nat.pow_le_pow_right (by norm_num)
        (by have : 1 ≤ (n + 4) ^ 2 := Nat.one_le_pow _ _ (by omega); omega)
theorem pf_pos (n : ℕ) : 1 ≤ pf n := by
  unfold pf; have := Nat.one_le_two_pow (n := 30); have := Nat.one_le_pow 12 (n + 1) (by omega)
  nlinarith
theorem pf_ge_two (n : ℕ) : 2 ≤ pf n := by
  unfold pf
  have h := Nat.one_le_pow 12 (n + 1) (by omega)
  calc 2 ≤ 2 ^ 30 * 1 := by norm_num
    _ ≤ 2 ^ 30 * (n + 1) ^ 12 := Nat.mul_le_mul_left _ h
def budget (n k : ℕ) (z : ℝ) : ℝ :=
  pf n * ((2 : ℝ) ^ ((n + 1) / 2) + 2 * 3 ^ (n - k) +
    4 * n * ((2 : ℝ) ^ ((k : ℤ) - ((n - k : ℕ) : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ (n - k)) + 4)
theorem budget_extra_nonneg (n k : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    0 ≤ 2 * (3 : ℝ) ^ (n - k) +
      4 * n * ((2 : ℝ) ^ ((k : ℤ) - ((n - k : ℕ) : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ (n - k)) := by
  have hz0 : 0 < z := by linarith
  positivity
theorem arith_small (c P A E x : ℝ) (hc : c ≤ P * A + P) (hP : 2 ≤ P) (hE : 0 ≤ E) (hx : x ≤ 5) :
    c + x ≤ P * (A + E + 4) := by
  have : 0 ≤ P * E := mul_nonneg (by linarith) hE
  nlinarith
theorem arith_big (c P A T F Y N : ℝ)
    (hc : c ≤ P * A + P + 4 + P * T + P * (T + F) + P * (F + 1)) (hP : 2 ≤ P) (hF : F ≤ 2 * N * Y) :
    c ≤ P * (A + 2 * T + 4 * N * Y + 4) := by
  have h1 : P * F ≤ P * (2 * N * Y) := mul_le_mul_of_nonneg_left hF (by linarith)
  nlinarith
theorem exec_main {p1 p2 p3 bt : Stmt} {p4 : Stmt → Stmt} {p5 : Stmt}
    (h1 : Phase1Spec p1) (h2 : Phase2Spec p2) (h3 : Phase3Spec p3 bt) (h4 : Phase4Spec p4)
    (h5 : Phase5Spec p5) {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) :
    ∃ σ, Exec (ctxOf G w) (mainProg p1 p2 p3 bt p4 p5) HState.init σ ∧
      HeadlineOutput G w σ.out.reverse ∧
      ∃ R : Finset (Fin n), IsMIS G R ∧ ∀ z : ℝ, 1 ≤ z → (σ.clk : ℝ) ≤ budget n R.card z := by
  obtain ⟨σ1, e1, hp1, hc1⟩ := h1 G w HState.init rfl
  obtain ⟨σ2, e2, hp2, hc2⟩ := h2 G w σ1 hp1 σ1 rfl
  obtain ⟨m, k, ρ, henc, hmis, hout, hzero⟩ := hp2
  have hnmk := card_of_equiv ρ
  have hRk := image_card ρ
  set ctx := ctxOf G w with hctx
  have hM : ctx.M = Mb n := rfl
  have hM3 := Mb_ge n
  set σa := (σ2.setN 250 3).tick with hσa
  set σb := (σa.setN 251 0).tick with hσb
  have ea : Exec ctx (.nconst 250 3) σ2 σa := .nconst _ _ _ (by norm_num) (by rw [hM]; omega)
  have eb : Exec ctx (.nconst 251 0) σa σb := .nconst _ _ _ (by norm_num) (by rw [hM]; omega)
  have hencb : Enc σb ρ := enc_tick (enc_setN (enc_tick (enc_setN henc (by norm_num) (by norm_num)))
    (by norm_num) (by norm_num))
  have hzb : ∀ A, A < 64 → 10 ≤ A → ZeroArr σb A := fun A h1 h2 =>
    zero_setN (zero_setN (hzero A h1 h2) (by norm_num)) (by norm_num)
  have hb0 : σb.nat 0 = n := hencb.1
  have hb1 : σb.nat 1 = k := hencb.2.1
  have hb2 : σb.nat 2 = m := hencb.2.2.1
  have hb250 : σb.nat 250 = 3 := by simp [hσb, hσa]
  have hb251 : σb.nat 251 = 0 := by simp [hσb]
  have hbout : σb.out = σ2.out := rfl
  have hbclk : σb.clk = σ2.clk + 2 := rfl
  have hL : σ2.out.reverse = k :: (List.finRange k).map (fun r => (ρ (.inr r) : ℕ)) := hout
  have hσ2clk : (σ2.clk : ℝ) ≤ pf n * 2 ^ ((n + 1) / 2) + pf n := by
    have : σ2.clk ≤ pf n * 2 ^ ((n + 1) / 2) + pf n := by omega
    exact_mod_cast this
  have hpf : (1 : ℝ) ≤ pf n := by exact_mod_cast pf_pos n
  have hpf2 : (2 : ℝ) ≤ pf n := by
    exact_mod_cast pf_ge_two n
  have small : ∀ σ' : HState, σ'.clk = σ2.clk + 4 → ∀ z : ℝ, 1 ≤ z → (σ'.clk : ℝ) ≤ budget n k z := by
    intro σ' h z hz
    rw [h]; push_cast
    have := arith_small (σ2.clk : ℝ) (pf n) ((2 : ℝ) ^ ((n + 1) / 2)) _ 4 hσ2clk hpf2
      (budget_extra_nonneg n k z hz) (by norm_num)
    unfold budget; linarith
  by_cases hn3 : n < 3
  · let σc : HState := { σb.tick.tick with out := σb.tick.nat 251 :: σb.tick.out }
    have ec : Exec ctx (.emit 251) σb.tick σc := .emit _ _ (by norm_num)
    have eite : Exec ctx (.ite (.nlt 0 250) (.emit 251)
        (.ite (.nlt 2 1) (.emit 251) (.seq p3 (.seq (p4 bt) p5)))) σb σc :=
      .iteT _ _ _ _ _ (by simp [Cond.wf]) (by simp [Cond.eval, hb0, hb250]; omega) ec
    refine ⟨σc, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ ea (.seq _ _ _ _ _ eb eite))),
      ?_, ⟨_, hmis, ?_⟩⟩
    · have : σc.out = 0 :: σ2.out := by simp [σc, hb251, hbout]
      rw [this, List.reverse_cons, hL]
      exact headline_of G w ρ hmis [0] (answer_zero_small G w hn3)
    · rw [hRk]; exact small σc (by simp [σc, hbclk])
  by_cases hmk : m < k
  · let σc : HState := { σb.tick.tick.tick with out := σb.tick.tick.nat 251 :: σb.tick.tick.out }
    have ec : Exec ctx (.emit 251) σb.tick.tick σc := .emit _ _ (by norm_num)
    have eite2 : Exec ctx (.ite (.nlt 2 1) (.emit 251) (.seq p3 (.seq (p4 bt) p5))) σb.tick σc :=
      .iteT _ _ _ _ _ (by simp [Cond.wf]) (by simp [Cond.eval, hb1, hb2]; omega) ec
    have eite : Exec ctx (.ite (.nlt 0 250) (.emit 251)
        (.ite (.nlt 2 1) (.emit 251) (.seq p3 (.seq (p4 bt) p5)))) σb σc :=
      .iteF _ _ _ _ _ (by simp [Cond.wf]) (by simp [Cond.eval, hb0, hb250]; omega) eite2
    refine ⟨σc, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ ea (.seq _ _ _ _ _ eb eite))),
      ?_, ⟨_, hmis, ?_⟩⟩
    · have : σc.out = 0 :: σ2.out := by simp [σc, hb251, hbout]
      rw [this, List.reverse_cons, hL]
      exact headline_of G w ρ hmis [0] (answer_zero_big G w ρ hmis hmk)
    · rw [hRk]; refine fun z hz => ?_
      have h' : (σc.clk : ℝ) = σ2.clk + 5 := by simp [σc, hbclk]; ring
      rw [h']
      have := arith_small (σ2.clk : ℝ) (pf n) ((2 : ℝ) ^ ((n + 1) / 2)) _ 5 hσ2clk hpf2
        (budget_extra_nonneg n k z hz) (by norm_num)
      unfold budget; linarith
  · push Not at hn3 hmk
    have hk1 : 1 ≤ k := by rw [← hRk]; exact mis_card_pos hmis (by omega)
    have hm1 : 1 ≤ m := le_trans hk1 hmk
    have : NeZero m := ⟨by omega⟩
    have : NeZero k := ⟨by omega⟩
    set σ3 := σb.tick.tick with hσ3
    have henc3 : Enc σ3 ρ := hencb
    have hz3 : ∀ A, A < 64 → 10 ≤ A → ZeroArr σ3 A := hzb
    obtain ⟨σ4, e3, hpost3, hfr3, hout3, hc3⟩ := h3 G w ρ hk1 hmk σ3 henc3 hz3 σ3 rfl
    have henc4 : Enc σ4 ρ := enc_frame henc3 hfr3 (by norm_num) (by norm_num) (by simp)
    have hz4 : ∀ A, A < 64 → 15 ≤ A → ZeroArr σ4 A := fun A hA h15 =>
      zero_frame (hz3 A hA (by omega)) hfr3 (by norm_num) hA (by simp)
        (by simp; omega)
    obtain ⟨σ5, e4, hpost4, hfr4, hout4, hc4⟩ := h4 bt G w ρ hmk σ4 henc4 hpost3 hz4 σ4 rfl
    have henc5 : Enc σ5 ρ := enc_frame henc4 hfr4 (by norm_num) (by norm_num)
      (by intro B hB; simp [List.mem_range'] at hB; omega)
    have hz5 : ∀ A, A < 64 → 30 ≤ A → ZeroArr σ5 A := fun A hA h30 =>
      zero_frame (hz4 A hA (by omega)) hfr4 (by norm_num) hA
        (by intro B hB; simp [List.mem_range'] at hB; omega)
        (by simp [List.mem_range']; omega)
    obtain ⟨σ6, e5, ans, hout5, hdp, hc5⟩ := h5 G w ρ hmk (by omega) σ5 henc5 hpost4 hz5 σ5 rfl
    have eT : Exec ctx (.seq p3 (.seq (p4 bt) p5)) σ3 σ6 :=
      .seq _ _ _ _ _ e3 (.seq _ _ _ _ _ e4 e5)
    have eite2 : Exec ctx (.ite (.nlt 2 1) (.emit 251) (.seq p3 (.seq (p4 bt) p5))) σb.tick σ6 :=
      .iteF _ _ _ _ _ (by simp [Cond.wf]) (by simp [Cond.eval, hb1, hb2]; omega) eT
    have eite : Exec ctx (.ite (.nlt 0 250) (.emit 251)
        (.ite (.nlt 2 1) (.emit 251) (.seq p3 (.seq (p4 bt) p5)))) σb σ6 :=
      .iteF _ _ _ _ _ (by simp [Cond.wf]) (by simp [Cond.eval, hb0, hb250]; omega) eite2
    refine ⟨σ6, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ ea (.seq _ _ _ _ _ eb eite))),
      ?_, ⟨_, hmis, ?_⟩⟩
    · rw [hout5, List.reverse_append, List.reverse_reverse, hout4, hout3]
      have : σ3.out = σ2.out := rfl
      rw [this, hL]
      exact headline_of G w ρ hmis ans (answer_of_dp hmk G w ρ hmis ans hdp)
    · rw [hRk]
      intro z hz
      have hcard := famN_card_le G w ρ
      have hfb := famBound_le (m := m) hk1 z hz
      have hnk : n - k = m := by omega
      have hclk : σ6.clk ≤ pf n * 2 ^ ((n + 1) / 2) + pf n + 4 + pf n * 3 ^ m +
          pf n * (3 ^ m + famBound m k) + pf n * (famBound m k + 1) := by
        have : σ6.clk ≤ σ5.clk + pf n * (famBound m k + 1) :=
          le_trans hc5 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hcard 1)) _)
        have h3c : σ3.clk = σ2.clk + 4 := by simp [hσ3, hbclk]
        omega
      have hclkR : (σ6.clk : ℝ) ≤ pf n * 2 ^ ((n + 1) / 2) + pf n + 4 + pf n * 3 ^ m +
          pf n * (3 ^ m + famBound m k) + pf n * (famBound m k + 1) := by exact_mod_cast hclk
      unfold budget; rw [hnk]
      have hmn : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
      have hX : 0 ≤ (2 : ℝ) ^ ((k : ℤ) - ((m : ℕ) : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ m := by
        have hz0 : 0 < z := by linarith
        positivity
      have hfb' : (famBound m k : ℝ) ≤ 2 * n * ((2 : ℝ) ^ ((k : ℤ) - ((m : ℕ) : ℤ)) * z ^ (-(k : ℤ)) *
          (2 + z + z ^ 2) ^ m) := by
        calc (famBound m k : ℝ) ≤ _ := hfb
          _ = 2 * m * ((2 : ℝ) ^ ((k : ℤ) - ((m : ℕ) : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ m) := by ring
          _ ≤ _ := by gcongr
      have := arith_big _ _ _ _ _ _ _ hclkR hpf2 hfb'
      linarith
end Glue
end
end PTSP
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
namespace Glue
theorem graphInput_cast {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℚ) :
    graphInput G (fun e => (w e : ℝ)) =
      ⟨(graphInput G w).naturals, (graphInput G w).values.map (fun q : ℚ => (q : ℝ))⟩ := by
  simp only [graphInput, List.map_flatMap, List.map_map]
  congr 1
  congr 1; funext i; congr 1; funext j
  simp only [Function.comp]; split_ifs <;> simp
theorem size_Mb (n : ℕ) : (64 * Mb n + 4096).size ≤ 8 * (n + 4) ^ 2 + 8 := by
  rw [Nat.size_le]
  have h1 : 2 ^ 128 ≤ Mb n := by
    unfold Mb; apply Nat.pow_le_pow_right (by norm_num)
    have := Nat.pow_le_pow_left (show 4 ≤ n + 4 by omega) 2; omega
  rw [pow_add]; unfold Mb at h1 ⊢; omega
theorem scb_le (L B n : ℕ) :
    stepCostBound L B (Mb n) (Wb n) ≤ (2516 + 4 * L) ^ 3 * (n + 1) ^ 6 * (B + 1) ^ 3 := by
  unfold stepCostBound Wb
  have hs := size_Mb n
  set s := (64 * Mb n + 4096).size
  have hq : 1 ≤ (n + 1) ^ 2 * (B + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : (n + 4) ^ 2 ≤ 16 * (n + 1) ^ 2 := by
    have := Nat.pow_le_pow_left (show n + 4 ≤ 4 * (n + 1) by omega) 2
    calc (n + 4) ^ 2 ≤ (4 * (n + 1)) ^ 2 := this
      _ = 16 * (n + 1) ^ 2 := by ring
  have h2 : (n + 1) ≤ (n + 1) ^ 2 := by nlinarith
  have hb : 4 + 4 * L + 16 * s + 16 * (4 * n + 16 + 1) * (B + 1) ≤
      (2516 + 4 * L) * ((n + 1) ^ 2 * (B + 1)) := by
    have e1 : 4 + 4 * L ≤ (4 + 4 * L) * ((n + 1) ^ 2 * (B + 1)) := Nat.le_mul_of_pos_right _ hq
    have e2 : 16 * s ≤ 2176 * ((n + 1) ^ 2 * (B + 1)) := by
      have : 16 * s ≤ 2176 * (n + 1) ^ 2 := by nlinarith
      exact le_trans this (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega)))
    have e3 : 16 * (4 * n + 16 + 1) * (B + 1) ≤ 336 * ((n + 1) ^ 2 * (B + 1)) := by
      have : 16 * (4 * n + 16 + 1) ≤ 336 * (n + 1) ^ 2 := by nlinarith
      calc 16 * (4 * n + 16 + 1) * (B + 1) ≤ 336 * (n + 1) ^ 2 * (B + 1) := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    nlinarith
  calc (4 + 4 * L + 16 * s + 16 * (4 * n + 16 + 1) * (B + 1)) ^ 3
      ≤ ((2516 + 4 * L) * ((n + 1) ^ 2 * (B + 1))) ^ 3 := Nat.pow_le_pow_left hb 3
    _ = _ := by ring
theorem time_from_budget (n k : ℕ) (α γ z : ℝ) (hz : 1 ≤ z) (hγpos : 0 < γ) (hγsq : 2 ≤ γ ^ 2)
    (hX : (2 : ℝ) ^ ((k : ℤ) - ((n - k : ℕ) : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ (n - k) ≤ γ ^ n)
    (h3 : (3 : ℝ) ^ (n - k) ≤ γ ^ n) (t clk : ℕ) (ht : t ≤ 16 * clk + 16)
    (hclk : (clk : ℝ) ≤ budget n k z) : (t : ℝ) ≤ 2 ^ 38 * (n + 1) ^ 13 * γ ^ n := by
  have hγ1 : 1 ≤ γ := by nlinarith
  have hγn : 1 ≤ γ ^ n := one_le_pow₀ hγ1
  have h2 : (2 : ℝ) ^ ((n + 1) / 2) ≤ 2 * γ ^ n := by
    have ha : ((2 : ℝ) ^ ((n + 1) / 2)) ^ 2 ≤ 2 * (γ ^ n) ^ 2 := by
      calc ((2 : ℝ) ^ ((n + 1) / 2)) ^ 2 = (2 : ℝ) ^ ((n + 1) / 2 * 2) := by rw [← pow_mul]
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2 * 2 ^ n := by ring
        _ ≤ 2 * (γ ^ 2) ^ n := by gcongr
        _ = 2 * (γ ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 n]
    have hpos : 0 ≤ (2 : ℝ) ^ ((n + 1) / 2) := by positivity
    nlinarith
  have hpf : (pf n : ℝ) = 2 ^ 30 * (n + 1) ^ 12 := by unfold pf; push_cast; ring
  have hb : budget n k z ≤ 2 ^ 30 * (n + 1) ^ 12 * ((8 + 4 * n) * γ ^ n) := by
    unfold budget; rw [hpf]
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have : (2 : ℝ) ^ ((n + 1) / 2) + 2 * 3 ^ (n - k) +
        4 * n * ((2 : ℝ) ^ ((k : ℤ) - ((n - k : ℕ) : ℤ)) * z ^ (-(k : ℤ)) * (2 + z + z ^ 2) ^ (n - k)) + 4
        ≤ (8 + 4 * n) * γ ^ n := by
      have := mul_le_mul_of_nonneg_left hX (by positivity : (0:ℝ) ≤ 4 * n)
      nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have htR : (t : ℝ) ≤ 16 * clk + 16 := by exact_mod_cast ht
  have hn1 : (8 + 4 * (n : ℝ)) ≤ 8 * (n + 1) := by linarith
  have hpow : (0 : ℝ) ≤ (n + 1) ^ 12 := by positivity
  have hfin : 2 ^ 30 * ((n:ℝ) + 1) ^ 12 * ((8 + 4 * n) * γ ^ n) ≤ 2 ^ 33 * (n + 1) ^ 13 * γ ^ n := by
    have : ((8 + 4 * (n:ℝ)) * γ ^ n) ≤ 8 * (n + 1) * γ ^ n := by
      exact mul_le_mul_of_nonneg_right hn1 (by positivity)
    calc 2 ^ 30 * ((n:ℝ) + 1) ^ 12 * ((8 + 4 * n) * γ ^ n) ≤ 2 ^ 30 * ((n:ℝ) + 1) ^ 12 * (8 * (n + 1) * γ ^ n) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 ^ 33 * (n + 1) ^ 13 * γ ^ n := by ring
  have h13 : (1 : ℝ) ≤ 2 ^ 33 * (n + 1) ^ 13 * γ ^ n := by
    have : (1 : ℝ) ≤ (n + 1) ^ 13 := one_le_pow₀ (by linarith)
    have : (1 : ℝ) ≤ (n + 1) ^ 13 * γ ^ n := by nlinarith
    nlinarith
  nlinarith
end Glue
theorem main_of_specs (mkP : Stmt → RAM.Program) (hc1 : CompileReal mkP) (hc2 : CompileRat mkP)
    {p1 p2 p3 bt : Stmt} {p4 : Stmt → Stmt} {p5 : Stmt}
    (h1 : Phase1Spec p1) (h2 : Phase2Spec p2) (h3 : Phase3Spec p3 bt) (h4 : Phase4Spec p4)
    (h5 : Phase5Spec p5) :
    ∃ P : RAM.Program, ∀ α : ℝ, 3/7 < α → α ≤ 1/2 →
      ∃ γ : ℝ, GammaValue α γ ∧ 0 < γ ∧ γ < 2 ∧
      ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
      ∃ Cbit : ℝ, 0 < Cbit ∧ ∃ dbit ebit : ℕ,
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ), promised α G →
        ∃ t : ℕ, RAM.Halts P (graphInput G w) t ∧
          HeadlineOutput G w (RAM.run P (graphInput G w) t).out.reverse ∧
          (t : ℝ) ≤ C * (n+1)^d * γ^n) ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℚ), promised α G →
        ∃ t : ℕ, RAM.Halts P (graphInput G w) t ∧
          HeadlineOutput G (fun e => (w e : ℝ)) (RAM.run P (graphInput G w) t).out.reverse ∧
          (RAM.bitTime P (graphInput G w) t : ℝ) ≤
            Cbit * (n+1)^dbit * (RAM.inputBits (graphInput G w)+1)^ebit * γ^n) := by
  set P := mkP (mainProg p1 p2 p3 bt p4 p5) with hP
  refine ⟨P, fun α hα1 hα2 => ?_⟩
  obtain ⟨γ, z, hz, hγv, -, hγpos, hγ2, hγsq, hX, h3g⟩ := gamma_facts α hα1 hα2
  set L := P.length
  refine ⟨γ, hγv, hγpos, hγ2, 2 ^ 38, by positivity, 13,
    2 ^ 38 * ((2516 + 4 * L : ℕ) : ℝ) ^ 3, by positivity, 19, 3, ?_, ?_⟩
  · intro n G w hprom
    obtain ⟨σ, e, hh, R, hmis, hclk⟩ := Glue.exec_main h1 h2 h3 h4 h5 G w
    obtain ⟨t, ht, hhalt, hout⟩ := hc1 _ _ _ _ σ e
    refine ⟨t, hhalt, hout ▸ hh, ?_⟩
    obtain ⟨R0, hR0, hR0c⟩ := hprom
    have hk : α * n ≤ R.card := le_trans hR0c (by exact_mod_cast hmis.2 R0 hR0)
    have hkn : R.card ≤ n := by simpa using R.card_le_univ
    exact Glue.time_from_budget n R.card α γ z hz hγpos hγsq (hX n R.card hk hkn) (h3g n R.card hk hkn)
      t σ.clk ht (hclk z hz)
  · intro n G w hprom
    obtain ⟨σ, e, hh, R, hmis, hclk⟩ := Glue.exec_main h1 h2 h3 h4 h5 G (fun e => (w e : ℝ))
    have e' : Exec ⟨⟨(graphInput G w).naturals, (graphInput G w).values.map (fun q : ℚ => (q : ℝ))⟩,
        Mb n, Wb n⟩ (mainProg p1 p2 p3 bt p4 p5) HState.init σ := by
      have := e; unfold ctxOf at this; rwa [Glue.graphInput_cast] at this
    obtain ⟨t, ht, hhalt, hout, hbit⟩ := hc2 _ _ _ _ σ e'
    refine ⟨t, hhalt, hout ▸ hh, ?_⟩
    obtain ⟨R0, hR0, hR0c⟩ := hprom
    have hk : α * n ≤ R.card := le_trans hR0c (by exact_mod_cast hmis.2 R0 hR0)
    have hkn : R.card ≤ n := by simpa using R.card_le_univ
    have htime := Glue.time_from_budget n R.card α γ z hz hγpos hγsq (hX n R.card hk hkn)
      (h3g n R.card hk hkn) t σ.clk ht (hclk z hz)
    have hscb := Glue.scb_le L (RAM.inputBits (graphInput G w)) n
    have hbit' : RAM.bitTime P (graphInput G w) t ≤
        t * ((2516 + 4 * L) ^ 3 * (n + 1) ^ 6 * (RAM.inputBits (graphInput G w) + 1) ^ 3) :=
      le_trans hbit (Nat.mul_le_mul_left _ hscb)
    have hbitR : (RAM.bitTime P (graphInput G w) t : ℝ) ≤
        t * (((2516 + 4 * L : ℕ) : ℝ) ^ 3 * (n + 1) ^ 6 * (RAM.inputBits (graphInput G w) + 1) ^ 3) := by
      exact_mod_cast hbit'
    have hpos : (0 : ℝ) ≤ ((2516 + 4 * L : ℕ) : ℝ) ^ 3 * (n + 1) ^ 6 *
        (RAM.inputBits (graphInput G w) + 1) ^ 3 := by positivity
    calc (RAM.bitTime P (graphInput G w) t : ℝ)
        ≤ t * (((2516 + 4 * L : ℕ) : ℝ) ^ 3 * (n + 1) ^ 6 * (RAM.inputBits (graphInput G w) + 1) ^ 3) := hbitR
      _ ≤ (2 ^ 38 * (n + 1) ^ 13 * γ ^ n) *
          (((2516 + 4 * L : ℕ) : ℝ) ^ 3 * (n + 1) ^ 6 * (RAM.inputBits (graphInput G w) + 1) ^ 3) :=
          mul_le_mul_of_nonneg_right htime hpos
      _ = _ := by ring
end
end PTSP

end


