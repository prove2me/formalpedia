-- Prove2me | solution 1 for ConstTimeSurgeryHGP.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:57:43.370487+00:00
-- url     : https://prove2.me/submissions/ca818f22-36bb-45f0-a9c5-5d799c684559

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

open ConstTimeSurgeryHGP

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Prop7Aux

open BasedComplex

variable {A C : BasedComplex}

lemma cone_bd_mulVec (f : ChainMap A C) (b : A.Cell → ZMod 2) (y : C.Cell → ZMod 2) :
    (cone f).bd.mulVec (Sum.elim b y : (cone f).Cell → ZMod 2) =
      (Sum.elim (A.bd.mulVec b) (f.mat.mulVec b + C.bd.mulVec y) : (cone f).Cell → ZMod 2) := by
  show (Matrix.fromBlocks A.bd 0 f.mat C.bd).mulVec (Sum.elim b y) = _
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
    add_zero]

lemma elim_split (f : ChainMap A C) (z : (cone f).Cell → ZMod 2) :
    z = (Sum.elim (fun a => z (Sum.inl a)) (fun q => z (Sum.inr q)) : (cone f).Cell → ZMod 2) := by
  funext p; cases p <;> rfl

lemma inclVec_eq (f : ChainMap A C) (x : C.Cell → ZMod 2) :
    inclVec f x = (Sum.elim 0 x : (cone f).Cell → ZMod 2) := rfl

lemma chain_add {X : BasedComplex} {k : ℤ} {u v : X.Cell → ZMod 2} (hu : X.IsChain k u)
    (hv : X.IsChain k v) : X.IsChain k (u + v) := by
  intro p hp
  by_cases h : u p = 0
  · have : v p ≠ 0 := by simpa [h] using hp
    exact hv p this
  · exact hu p h

lemma chain_map (f : ChainMap A C) {k : ℤ} {b : A.Cell → ZMod 2} (hb : A.IsChain k b) :
    C.IsChain k (f.mat.mulVec b) := by
  intro q hq
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have h1 : f.mat q a ≠ 0 := left_ne_zero_of_mul ha
  have h2 : b a ≠ 0 := right_ne_zero_of_mul ha
  rw [f.mat_deg q a h1]
  exact hb a h2

lemma comm_mulVec (f : ChainMap A C) (b : A.Cell → ZMod 2) :
    C.bd.mulVec (f.mat.mulVec b) = f.mat.mulVec (A.bd.mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.comm]

lemma chain_eq_zero {X : BasedComplex} {k : ℤ} (hk : ∀ p, X.deg p ≠ k) (u : X.Cell → ZMod 2)
    (hu : X.IsChain k u) : u = 0 := by
  funext p
  by_contra h
  exact hk p (hu p h)

lemma two_add_self {X : Type} (u : X → ZMod 2) : u + u = 0 := by
  funext p; exact CharTwo.add_self_eq_zero (u p)

lemma sigma_bd_mulVec {t : ℕ} (G : Fin t → BasedComplex) (v : (sigmaComplex G).Cell → ZMod 2)
    (i : Fin t) (a : (G i).Cell) :
    (sigmaComplex G).bd.mulVec v ⟨i, a⟩ = (G i).bd.mulVec (fun b => v ⟨i, b⟩) a := by
  show (Matrix.blockDiagonal' fun j => (G j).bd).mulVec v ⟨i, a⟩ = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro j _ hj
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma sumMap_mulVec {t : ℕ} {G : Fin t → BasedComplex} (g : ∀ i, ChainMap (G i) C)
    (v : (sigmaComplex G).Cell → ZMod 2) :
    (sumMap g).mat.mulVec v = ∑ i, (g i).mat.mulVec (fun b => v ⟨i, b⟩) := by
  funext q
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
  show ∑ x : (Σ i, (G i).Cell), (g x.1).mat q x.2 * v x = _
  rw [Fintype.sum_sigma]

/-! ### Hamming weights -/

lemma wt_eq_sum {X : Type} [Fintype X] (x : X → ZMod 2) :
    wt x = ∑ a, if x a ≠ 0 then 1 else 0 := by
  unfold wt; rw [Finset.card_filter]

lemma wt_add_le {X : Type} [Fintype X] (u v : X → ZMod 2) : wt (u + v) ≤ wt u + wt v := by
  classical
  unfold wt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hp
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h
  push Not at h
  exact hp (by rw [h.1, h.2, add_zero])

lemma wt_sum_le {X ι : Type} [Fintype X] (s : Finset ι) (u : ι → X → ZMod 2) :
    wt (∑ i ∈ s, u i) ≤ ∑ i ∈ s, wt (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wt]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact le_trans (wt_add_le _ _) (Nat.add_le_add_left ih _)

lemma wt_zero_iff {X : Type} [Fintype X] (x : X → ZMod 2) : wt x = 0 ↔ x = 0 := by
  unfold wt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext a; by_contra ha; exact h (Finset.mem_univ a) ha
  · intro h a _ ha; exact ha (by rw [h]; rfl)

lemma wt_cone (f : ChainMap A C) (a : A.Cell → ZMod 2) (x : C.Cell → ZMod 2) :
    wt (Sum.elim a x : (cone f).Cell → ZMod 2) = wt a + wt x := by
  rw [wt_eq_sum, wt_eq_sum, wt_eq_sum]
  exact Fintype.sum_sum_type _

lemma wt_sigma {t : ℕ} (G : Fin t → BasedComplex) (v : (sigmaComplex G).Cell → ZMod 2) :
    wt v = ∑ i, wt (fun a => v ⟨i, a⟩) := by
  rw [wt_eq_sum]
  simp only [wt_eq_sum]
  exact Fintype.sum_sigma _

/-- With a 1-sparse degree-1 block, a chain map does not increase the weight of a 1-chain. -/
lemma wt_map_le {G : BasedComplex} (g : ChainMap G C) (hsp : BlockSparse g.mat 1 1 1)
    (b : G.Cell → ZMod 2) (hb : G.IsChain 1 b) :
    wt (g.mat.mulVec b) ≤ (supp b ∩ mappedCells g).card := by
  classical
  have hsub : (Finset.univ.filter fun q => g.mat.mulVec b q ≠ 0) ⊆
      (supp b ∩ mappedCells g).biUnion
        (fun e => Finset.univ.filter fun q => C.deg q = 1 ∧ g.mat q e ≠ 0) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    have h1 : g.mat q e ≠ 0 := left_ne_zero_of_mul he
    have h2 : b e ≠ 0 := right_ne_zero_of_mul he
    have hdeg : G.deg e = 1 := hb e h2
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨e, ⟨by simp [supp, h2], by simp [mappedCells, hdeg]; exact ⟨q, h1⟩⟩, ?_, h1⟩
    rw [g.mat_deg q e h1, hdeg]
  calc wt (g.mat.mulVec b) ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ supp b ∩ mappedCells g,
          (Finset.univ.filter fun q => C.deg q = 1 ∧ g.mat q e ≠ 0).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ e ∈ supp b ∩ mappedCells g, 1 := by
        refine Finset.sum_le_sum fun e he => ?_
        have hdeg : G.deg e = 1 := by
          simp only [mappedCells, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
            true_and] at he
          exact he.2.1
        exact hsp.2 e hdeg
    _ = (supp b ∩ mappedCells g).card := by rw [Finset.card_eq_sum_ones]

lemma wt_map_le' {G : BasedComplex} (g : ChainMap G C) (hsp : BlockSparse g.mat 1 1 1)
    (b : G.Cell → ZMod 2) (hb : G.IsChain 1 b) : wt (g.mat.mulVec b) ≤ wt b := by
  refine le_trans (wt_map_le g hsp b hb) (Finset.card_le_card ?_)
  intro e he
  exact (Finset.mem_inter.mp he).1

/-- The main estimate: if every boundary `∂ b` of a gadget 1-chain either has weight `≥ d` or is
the boundary of a 1-chain whose image has weight at most `|∂ b|`, then the cone has
1-systolic distance at least `d`. -/
lemma sysDist_ge {t : ℕ} (hC : IsTwoTerm C) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (h2 : ∀ i, (G i).HomologyVanishes 0) (d : ℕ)
    (H : ∀ i (b : (G i).Cell → ZMod 2), (G i).IsChain 1 b →
      d ≤ wt ((G i).bd.mulVec b) ∨
        ∃ b', (G i).IsChain 1 b' ∧ (G i).bd.mulVec b' = (G i).bd.mulVec b ∧
          wt ((g i).mat.mulVec b') ≤ wt ((G i).bd.mulVec b))
    (hd : (d : ℕ∞) ≤ C.sysDist 1) : (d : ℕ∞) ≤ (cone (sumMap g)).sysDist 1 := by
  classical
  have hCdeg : ∀ q, C.deg q = 1 ∨ C.deg q = 0 := by
    intro q; have := hC q
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  refine le_iInf₂ fun z hz => ?_
  obtain ⟨hzc, hznb⟩ := hz
  set a : (sigmaComplex G).Cell → ZMod 2 := fun p => z (Sum.inl p) with hadef
  set x : C.Cell → ZMod 2 := fun q => z (Sum.inr q) with hxdef
  have hzs := elim_split (sumMap g) z
  have hcyc := hzc.2
  rw [hzs, cone_bd_mulVec] at hcyc
  have hA : (sigmaComplex G).bd.mulVec a = 0 := by
    funext p; exact congrFun hcyc (Sum.inl p)
  have hB : (sumMap g).mat.mulVec a + C.bd.mulVec x = 0 := by
    funext q; exact congrFun hcyc (Sum.inr q)
  have ha_chain : (sigmaComplex G).IsChain 0 a := by
    intro p hp
    have := hzc.1 (Sum.inl p) hp
    change (sigmaComplex G).deg p + 1 = 1 at this
    omega
  have hx_chain : C.IsChain 1 x := fun q hq => hzc.1 (Sum.inr q) hq
  have hwtz : wt z = wt a + wt x :=
    (congrArg wt hzs).trans (wt_cone (sumMap g) a x)
  -- blocks of `a` are 0-cycles of the gadgets, hence boundaries
  have hai : ∀ i, (G i).IsCycle 0 (fun e => a ⟨i, e⟩) := by
    intro i
    refine ⟨fun e he => ha_chain ⟨i, e⟩ he, ?_⟩
    funext e
    rw [← sigma_bd_mulVec]
    exact congrFun hA ⟨i, e⟩
  choose b hb hab using fun i => h2 i _ (hai i)
  have hwta : wt a = ∑ i, wt (fun e => a ⟨i, e⟩) := wt_sigma G a
  by_cases hbig : ∃ i, d ≤ wt ((G i).bd.mulVec (b i))
  · obtain ⟨i, hi⟩ := hbig
    have h1 : wt ((G i).bd.mulVec (b i)) = wt (fun e => a ⟨i, e⟩) := by rw [← hab i]
    have h3 : wt (fun e => a ⟨i, e⟩) ≤ wt a := by
      rw [hwta]
      exact Finset.single_le_sum (f := fun j => wt (fun e => a ⟨j, e⟩))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hwtz]
    exact_mod_cast (show d ≤ wt a + wt x by omega)
  push Not at hbig
  have H' : ∀ i, ∃ b', (G i).IsChain 1 b' ∧ (G i).bd.mulVec b' = (G i).bd.mulVec (b i) ∧
      wt ((g i).mat.mulVec b') ≤ wt ((G i).bd.mulVec (b i)) := by
    intro i
    rcases H i (b i) (hb i) with h | h
    · exact absurd h (not_le.mpr (hbig i))
    · exact h
  choose b' hb' hbb' hwt' using H'
  let B : (sigmaComplex G).Cell → ZMod 2 := fun p => b' p.1 p.2
  have hB_chain : (sigmaComplex G).IsChain 1 B := fun p hp => hb' p.1 p.2 hp
  have hBa : (sigmaComplex G).bd.mulVec B = a := by
    funext ⟨i, e⟩
    rw [sigma_bd_mulVec]
    show (G i).bd.mulVec (b' i) e = a ⟨i, e⟩
    rw [hbb', ← hab i]
  -- the corrected cycle of `C`
  set x' : C.Cell → ZMod 2 := x + (sumMap g).mat.mulVec B with hx'def
  have hx'_cyc : C.IsCycle 1 x' := by
    refine ⟨chain_add hx_chain (chain_map _ hB_chain), ?_⟩
    rw [hx'def, Matrix.mulVec_add, comm_mulVec, hBa, add_comm]
    exact hB
  have hx'_nb : ¬ C.IsBoundary 1 x' := by
    rintro ⟨y, hy, hxy⟩
    have hy0 : y = 0 := chain_eq_zero (k := 1 + 1) (fun q => by have := hCdeg q; omega) y hy
    rw [hy0, Matrix.mulVec_zero] at hxy
    apply hznb
    refine ⟨Sum.elim B 0, ?_, ?_⟩
    · intro p hp
      cases p with
      | inl p => change (sigmaComplex G).deg p + 1 = 1 + 1; have := hB_chain p hp; omega
      | inr q => exact absurd rfl hp
    · rw [cone_bd_mulVec, Matrix.mulVec_zero, add_zero, hBa, hzs]
      congr 1
      have : (sumMap g).mat.mulVec B = x := by
        have h0 : x + (sumMap g).mat.mulVec B + (sumMap g).mat.mulVec B =
            (sumMap g).mat.mulVec B := by rw [← hx'def, hxy, zero_add]
        rw [add_assoc, two_add_self, add_zero] at h0
        exact h0.symm
      rw [this]
  have hdx' : (d : ℕ∞) ≤ wt x' := le_trans hd (iInf₂_le x' ⟨hx'_cyc, hx'_nb⟩)
  have hwx' : wt x' ≤ wt x + wt a := by
    calc wt x' ≤ wt x + wt ((sumMap g).mat.mulVec B) := wt_add_le _ _
      _ ≤ wt x + ∑ i, wt ((g i).mat.mulVec (b' i)) := by
          refine Nat.add_le_add_left ?_ _
          rw [sumMap_mulVec]
          exact wt_sum_le _ _
      _ ≤ wt x + ∑ i, wt (fun e => a ⟨i, e⟩) := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
          have := hwt' i
          rwa [← hab i] at this
      _ = wt x + wt a := by rw [hwta]
  rw [hwtz]
  have : wt x' ≤ wt a + wt x := by omega
  exact le_trans hdx' (by exact_mod_cast this)

/-- Complementing a 1-chain inside `G_1`. -/
lemma wt_add_ones {G : BasedComplex} (b : G.Cell → ZMod 2) (hb : G.IsChain 1 b) :
    wt b + wt (b + G.onesAt 1) = G.dimAt 1 := by
  classical
  rw [wt_eq_sum, wt_eq_sum, ← Finset.sum_add_distrib, BasedComplex.dimAt, Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : G.deg e = 1
  · simp only [Pi.add_apply, BasedComplex.onesAt, he, if_true]
    generalize b e = x
    fin_cases x <;> decide
  · have hbe : b e = 0 := by by_contra h; exact he (hb e h)
    simp [Pi.add_apply, BasedComplex.onesAt, he, hbe]


lemma zmod2_add_one_ne_zero_iff : ∀ x : ZMod 2, x + 1 ≠ 0 ↔ x = 0 := by decide

lemma mem_supp {X : Type} [Fintype X] (x : X → ZMod 2) (e : X) : e ∈ supp x ↔ x e ≠ 0 := by
  simp [supp]

/-- Complementing a 1-chain swaps its mapped cells with the unmapped ones. -/
lemma supp_add_ones_inter {G : BasedComplex} (g : ChainMap G C) (b : G.Cell → ZMod 2) :
    supp (b + G.onesAt 1) ∩ mappedCells g = mappedCells g \ supp b := by
  ext e
  rw [Finset.mem_inter, Finset.mem_sdiff, mem_supp, mem_supp]
  have hP : e ∈ mappedCells g ↔ G.deg e = 1 ∧ ∃ c, g.mat c e ≠ 0 := by simp [mappedCells]
  rw [hP]
  simp only [Pi.add_apply, BasedComplex.onesAt]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h2, h3⟩, ?_⟩
    rw [if_pos h2] at h1
    rw [not_not]
    exact (zmod2_add_one_ne_zero_iff _).mp h1
  · rintro ⟨⟨h2, h3⟩, h4⟩
    refine ⟨?_, h2, h3⟩
    rw [if_pos h2]
    rw [not_not] at h4
    exact (zmod2_add_one_ne_zero_iff _).mpr h4

end Prop7Aux

open Prop7Aux in
/-- Proposition 7 (arXiv:2603.02157v1, p. 24): with relative expansion `β_d(∂_{G[i],1}, P_i) ≥ 1`,
gadget conditions 2-3 and 1-sparse `g[i]_1`, the cone `cone(ḡ)` has 1-systolic distance at least
any `d ≤ d_1(C•)`. -/
theorem solution {C : BasedComplex} (hC : IsTwoTerm C) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (hG : ∀ i, IsThreeTerm (G i)) (d : ℕ)
    (hrel : ∀ i, RelExpansionAtLeastOne (G i) (mappedCells (g i)) d)
    (h2 : ∀ i, GadgetCond2 (G i)) (h3 : ∀ i, GadgetCond3 (g i) (c i))
    (hsp : ∀ i, BlockSparse (g i).mat 1 1 1) (hd : (d : ℕ∞) ≤ C.sysDist 1) :
    (d : ℕ∞) ≤ (cone (sumMap g)).sysDist 1 := by
  refine sysDist_ge hC g (fun i => (h2 i).1) d ?_ hd
  intro i b hb
  have hones_chain : (G i).IsChain 1 ((G i).onesAt 1) := by
    intro e he
    unfold BasedComplex.onesAt at he
    by_contra h
    exact he (if_neg h)
  have hones_cyc : (G i).bd.mulVec ((G i).onesAt 1) = 0 :=
    ((h3 i).2.1 ((G i).onesAt 1) hones_chain).mpr (Or.inr rfl)
  have hrel' := hrel i b hb
  by_cases hdb : d ≤ wt ((G i).bd.mulVec b)
  · exact Or.inl hdb
  right
  have hm : min (supp b ∩ mappedCells (g i)).card (mappedCells (g i) \ supp b).card ≤
      wt ((G i).bd.mulVec b) := by
    rcases min_choice d (min (supp b ∩ mappedCells (g i)).card
      (mappedCells (g i) \ supp b).card) with h | h
    · rw [h] at hrel'; exact absurd hrel' hdb
    · rwa [h] at hrel'
  by_cases hle : (supp b ∩ mappedCells (g i)).card ≤ (mappedCells (g i) \ supp b).card
  · refine ⟨b, hb, rfl, le_trans (wt_map_le (g i) (hsp i) b hb) ?_⟩
    rwa [min_eq_left hle] at hm
  · refine ⟨b + (G i).onesAt 1, chain_add hb hones_chain, ?_, ?_⟩
    · rw [Matrix.mulVec_add, hones_cyc, add_zero]
    · refine le_trans (wt_map_le (g i) (hsp i) _ (chain_add hb hones_chain)) ?_
      rw [supp_add_ones_inter]
      rwa [min_eq_right (le_of_lt (not_le.mp hle))] at hm
