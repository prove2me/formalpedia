-- Prove2me | Definitions.hex_39.hex_32.Def_OptCorrEqEFG_T5K_HBB
-- name    : OptCorrEqEFG_T5K_HBB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T05:29:47.215672+00:00
-- url     : https://prove2.me/theorems/3932e973-e789-50a0-bc5d-967adf34df16
-- title:
--   Theorem 5 proof library: gadget relations
-- statement:
--   Proof library for Theorem 5 of the mission (FIXP-completeness of computing a behavioral Nash equilibrium of an extensive-form game). This unit is one link of a chain of definition units that together hold the formal proof; it contains the gains of the players of the reduction game and the equilibrium relation of every gadget and multiplier player.
-- source:
--   Cheval, Horn, Paul, Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6.2 and Appendix H (Theorem 5, p. 54); hardness after Etessami-Yannakakis 2010, Theorem 18

import Definitions.hex_59.hex_73.Def_OptCorrEqEFG_T5K_HBW
section PK_Sol5_HB_GOK
set_option autoImplicit false
namespace OptCorrEqEFG.T5H
namespace HB
open FixpReciprocal
section
variable (I : BasicData)
theorem out_lt (hI : I.circ.WellFormed) (j : ℕ) (hj : j < nI I) : I.circ.out.getD j 0 < K I := by
  have hl : j < I.circ.out.length := by rw [hI.2.1]; exact hj
  rw [List.getD_eq_getElem _ _ hl]
  exact hI.2.2 _ (List.getElem_mem hl)
theorem t_GOK : ∀ g ∈ tGadgets I, GOK (npl I) g := by
  intro g hg
  simp only [tGadgets, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | ⟨i, hi, rfl | rfl⟩
  · simp [-Prod.forall, GOK, aff, Tv, npl, CB, OB]; omega
  · simp [-Prod.forall, GOK, aff, Tv, Cv, npl, CB, OB]; omega
  · simp [-Prod.forall, GOK, aff, Tv, Cv, npl, CB, OB]; omega
theorem y_GOK : ∀ g ∈ yGadgets I, GOK (npl I) g := by
  intro g hg
  simp only [yGadgets, List.mem_map, List.mem_range] at hg
  obtain ⟨j, hj, rfl⟩ := hg
  have hP : ∀ r < mR I, Yv I j + 1 ≠ Pv I r ∧ Pv I r < npl I := by
    intro r hr; simp [Yv, Pv, npl, CB, OB, TB]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [aff, Yv, npl, CB, OB, TB]; omega
  · simp [aff, Yv, npl, CB, OB, TB]; omega
  · simp [aff]
  · intro m hm
    simp only [aff, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hm
    rcases hm with (rfl | rfl) | ⟨r, hr, rfl⟩
    · simp [aff, Xv, Yv, npl, CB, OB, TB]; omega
    · simp
    · have := hP r hr; simp [aff, this.1, this.2]
  · intro m hm
    simp only [aff, List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm; simp [aff]
theorem o_GOK (hI : I.circ.WellFormed) : ∀ g ∈ outGadgets I, GOK (npl I) g := by
  intro g hg
  simp only [outGadgets, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨j, hj, hg⟩ := hg
  have ho := out_lt I hI j hj
  generalize I.circ.out.getD j 0 = o at ho hg
  have hOB : 4 * nI I ≤ OB I := by simp [OB, TB]; omega
  rcases hg with rfl | rfl | rfl
  · simp [-Prod.forall, GOK, aff, numV, Np, Nn, Mp, Mn, blk, npl, CB]; omega
  · simp [-Prod.forall, GOK, aff, denV, Mp, Mn, blk, npl, CB]; omega
  · simp [-Prod.forall, GOK, Xv, numV, denV, npl, CB]; omega
theorem all_GOK (hI : I.circ.WellFormed) : ∀ g ∈ allGadgets I, GOK (npl I) g := by
  intro g hg
  simp only [allGadgets, List.mem_append, List.mem_flatMap, List.mem_range] at hg
  rcases hg with ((h | h) | ⟨k, hk, h⟩) | h
  · exact t_GOK I g h
  · exact y_GOK I g h
  · exact wire_GOK I hI k hk g h
  · exact o_GOK I hI g h
end
end HB
end OptCorrEqEFG.T5H

end PK_Sol5_HB_GOK

section PK_Sol5_HB
set_option autoImplicit false
namespace OptCorrEqEFG.T5H
namespace HB
open FixpReciprocal
section
variable (I : BasicData)
theorem pMonos_owner : ∀ e ∈ pMonos I, ∃ r < mR I, e.owner = Pv I r := by
  intro e he
  simp only [pMonos, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at he
  obtain ⟨r, hr, ⟨j, _, rfl⟩ | rfl⟩ := he
  · exact ⟨r, hr, rfl⟩
  · exact ⟨r, hr, rfl⟩
theorem gain_split (q : ℕ → ℝ) (p : ℕ) :
    gain (hardSpec I) q p = ((allGadgets I).map (fun g => contrib q g p)).sum +
      (((pMonos I).filter (fun e => e.owner = p)).map (F q)).sum := by
  unfold gain hardSpec
  rw [List.filter_append, List.map_append, List.sum_append, List.filter_flatMap,
    List.map_flatMap, sum_flatMap']
  rfl
theorem pPart_zero (q : ℕ → ℝ) (p : ℕ) (hp : p ∈ owners (allGadgets I)) :
    (((pMonos I).filter (fun e => e.owner = p)).map (F q)).sum = 0 := by
  have : (pMonos I).filter (fun e => e.owner = p) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    obtain ⟨r, hr, hre⟩ := pMonos_owner I e he
    have := owners_notP I p hp
    simp only [decide_eq_true_eq, hre]
    simp only [Pv] at hre ⊢
    omega
  rw [this]; simp
theorem gadget_part (q : ℕ → ℝ) (g : Gadget) (hg : g ∈ allGadgets I) (p : ℕ)
    (hp : p = g.v ∨ p = g.w) :
    ((allGadgets I).map (fun g => contrib q g p)).sum = contrib q g p := by
  refine sum_unique (allGadgets I) (fun g => contrib q g p) (fun g => [g.v, g.w])
    (owners_nodup I) g hg p (by rcases hp with rfl | rfl <;> simp) ?_
  intro b _ hb
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  exact contrib_ne q b p hb.1 hb.2
theorem mem_owners {g : Gadget} (hg : g ∈ allGadgets I) : g.v ∈ owners (allGadgets I) ∧
    g.w ∈ owners (allGadgets I) := by
  unfold owners
  constructor <;> exact List.mem_flatMap.mpr ⟨g, hg, by simp⟩
theorem gain_w (q : ℕ → ℝ) (g : Gadget) (hg : g ∈ allGadgets I) (hvw : g.v ≠ g.w) :
    gain (hardSpec I) q g.w = q g.v * evalPoly q g.B - evalPoly q g.A := by
  rw [gain_split, gadget_part I q g hg g.w (Or.inr rfl),
    pPart_zero I q g.w (mem_owners I hg).2, contrib_w q g hvw, add_zero]
theorem gain_v (q : ℕ → ℝ) (g : Gadget) (hg : g ∈ allGadgets I) (hvw : g.v ≠ g.w) :
    gain (hardSpec I) q g.v = 1 - 2 * q g.w := by
  rw [gain_split, gadget_part I q g hg g.v (Or.inl rfl),
    pPart_zero I q g.v (mem_owners I hg).1, contrib_v q g hvw, add_zero]
theorem list_sum_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp
theorem row_sum (q : ℕ → ℝ) (r : ℕ) :
    ((((List.range (nI I)).map (fun j => (⟨Pv I r, 1, aE I r j / kap I, [Yv I j]⟩ : Mono))) ++
      ([⟨Pv I r, 1, -((List.range (nI I)).map (fun j => aE I r j * (Bq I + Rq I))).sum - bE I r,
        []⟩] : List Mono)).map (F q)).sum = pGain I q r := by
  rw [List.map_append, List.sum_append, List.map_map]
  have : (F q ∘ fun j => (⟨Pv I r, 1, aE I r j / kap I, [Yv I j]⟩ : Mono)) =
      fun j => ((aE I r j / kap I : ℚ) : ℝ) * q (Yv I j) := by
    funext j; simp [F]
  rw [this, list_sum_range, pGain]
  simp [F]
  ring
theorem gain_P (q : ℕ → ℝ) (r : ℕ) (hr : r < mR I) :
    gain (hardSpec I) q (Pv I r) = pGain I q r := by
  rw [gain_split]
  have h1 : ((allGadgets I).map (fun g => contrib q g (Pv I r))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    have hv := owners_notP I g.v (mem_owners I hg).1
    have hw := owners_notP I g.w (mem_owners I hg).2
    apply contrib_ne <;> simp only [Pv] <;> omega
  rw [h1, zero_add, pMonos, List.filter_flatMap, List.map_flatMap, sum_flatMap']
  rw [sum_unique (List.range (mR I)) _ (fun r' => [Pv I r'])
    (nodup_flatMap_range _ _ (fun _ _ => by simp) (fun i j hij _ x hx y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy; subst hx; subst hy
      simp only [Pv]; omega)) r (List.mem_range.mpr hr) (Pv I r) (by simp)]
  · rw [List.filter_eq_self.mpr]
    · exact row_sum I q r
    · intro e he
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with ⟨j, _, rfl⟩ | rfl <;> simp
  · intro r' _ hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    have : ((List.range (nI I)).map (fun j => (⟨Pv I r', 1, aE I r' j / kap I, [Yv I j]⟩ : Mono)) ++
        ([⟨Pv I r', 1, -((List.range (nI I)).map (fun j => aE I r' j * (Bq I + Rq I))).sum - bE I r',
          []⟩] : List Mono)).filter (fun e => e.owner = Pv I r) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with ⟨j, _, rfl⟩ | rfl <;> simp <;> exact fun h => hr' h.symm
    rw [this]; simp
end
end HB
open FixpReciprocal
open HB in
theorem hard_WF (I : BasicInst) : (hardSpec I.1).WF := by
  unfold MSpec.WF
  intro e he
  simp only [hardSpec, List.mem_append, List.mem_flatMap] at he ⊢
  rcases he with ⟨g, hg, he⟩ | he
  · exact GOK.monos (all_GOK I.1 I.2.wellFormed g hg) e he
  · simp only [pMonos, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨r, hr, ⟨j, hj, rfl⟩ | rfl⟩ := he
    · simp [movers, Pv, Yv, npl, CB, OB, TB]; omega
    · simp [movers, Pv, npl, CB, OB, TB]; omega
open HB in
theorem hard_rel (I : BasicInst) (q : ℕ → ℝ) (h01 : ∀ p, 0 ≤ q p ∧ q p ≤ 1)
    (hbr : ∀ p < (hardSpec I.1).np, (0 < gain (hardSpec I.1) q p → q p = 1) ∧
      (gain (hardSpec I.1) q p < 0 → q p = 0)) :
    (∀ g ∈ allGadgets I.1, GRel q g) ∧
    ∀ r < mR I.1, (0 < pGain I.1 q r → q (Pv I.1 r) = 1) ∧ (pGain I.1 q r < 0 → q (Pv I.1 r) = 0) := by
  constructor
  · intro g hg
    obtain ⟨hv, hw, hvw, _, _⟩ := all_GOK I.1 I.2.wellFormed g hg
    exact grel_of q g _ _ (gain_w I.1 q g hg hvw) (gain_v I.1 q g hg hvw) (hbr g.w hw)
      (hbr g.v hv)
  · intro r hr
    have hlt : Pv I.1 r < (hardSpec I.1).np := by
      show Pv I.1 r < npl I.1
      simp [Pv, npl, CB, OB, TB]; omega
    have := hbr (Pv I.1 r) hlt
    rw [gain_P I.1 q r hr] at this
    exact this
end OptCorrEqEFG.T5H

end PK_Sol5_HB


