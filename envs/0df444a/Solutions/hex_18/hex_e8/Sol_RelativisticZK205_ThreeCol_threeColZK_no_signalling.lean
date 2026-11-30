-- Prove2me | solution 1 for RelativisticZK205.ThreeCol.threeColZK_no_signalling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:24:31.949129+00:00
-- url     : https://prove2.me/submissions/dc257cc4-1ad2-4a68-a289-8f3c6773b5e7

import Mathlib
import Definitions.hex_76.hex_a4.Def_RelativisticZK205_ThreeCol_ThreeColZK

namespace RelativisticZK205.ThreeCol

theorem map_uniformOfFinset_eq_uniform {α β : Type} [Fintype β] [Nonempty β] [DecidableEq β]
    (S : Finset α) (hS : S.Nonempty) (f : α → β)
    (hcard : ∀ x : β, (S.filter fun a => f a = x).card * Fintype.card β = S.card) :
    (PMF.uniformOfFinset S hS).map f = PMF.uniformOfFintype β := by
  ext x
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFinset_apply, PMF.uniformOfFintype_apply]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [← hcard x]
  have hk : (S.filter fun a => f a = x).card ≠ 0 := by
    intro h0
    have := hcard x
    rw [h0, zero_mul] at this
    exact hS.card_pos.ne' this.symm
  push_cast
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by exact_mod_cast hk))
    (Or.inl (ENNReal.natCast_ne_top _)), mul_comm _ (Fintype.card β : ENNReal)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hk) (ENNReal.natCast_ne_top _), mul_one]

/-- Build a pattern from its four bits. -/
def mkPat (b00 b01 b10 b11 : Bool) : Bool → Bool → Bool := fun u v =>
  if u then (if v then b11 else b10) else (if v then b01 else b00)

theorem eq_mkPat (m : Bool → Bool → Bool) :
    m = mkPat (m false false) (m false true) (m true false) (m true true) := by
  funext u v; cases u <;> cases v <;> rfl

set_option maxRecDepth 100000 in
theorem colzk_card_aux : ∀ b00 b01 b10 b11 s : Bool, ValidPattern (mkPat b00 b01 b10 b11) →
    ∀ x : ColzkOut,
      ((colzkSolutions (mkPat b00 b01 b10 b11) s).filter (fun p => p.1 = x)).card * 9 =
        (colzkSolutions (mkPat b00 b01 b10 b11) s).card ∧
      ((colzkSolutions (mkPat b00 b01 b10 b11) s).filter (fun p => p.2 = x)).card * 9 =
        (colzkSolutions (mkPat b00 b01 b10 b11) s).card := by
  decide +kernel

theorem colzk_card (m : Bool → Bool → Bool) (s : Bool) (hm : ValidPattern m) (x : ColzkOut) :
    ((colzkSolutions m s).filter (fun p => p.1 = x)).card * 9 = (colzkSolutions m s).card ∧
    ((colzkSolutions m s).filter (fun p => p.2 = x)).card * 9 = (colzkSolutions m s).card := by
  rw [eq_mkPat m] at hm ⊢
  exact colzk_card_aux _ _ _ _ _ hm x

set_option maxRecDepth 100000 in
theorem univ_card_aux : ∀ x : ColzkOut,
    ((Finset.univ : Finset (ColzkOut × ColzkOut)).filter (fun p => p.1 = x)).card * 9 = 81 ∧
    ((Finset.univ : Finset (ColzkOut × ColzkOut)).filter (fun p => p.2 = x)).card * 9 = 81 := by
  decide +kernel

theorem card_colzkOut : Fintype.card ColzkOut = 9 := by decide

theorem threeColZK_fst (a b : ColzkIn) :
    (threeColZK a b).map Prod.fst = PMF.uniformOfFintype ColzkOut := by
  unfold threeColZK
  simp only
  split_ifs with hv
  · apply map_uniformOfFinset_eq_uniform
    intro x; rw [card_colzkOut]; exact (colzk_card _ _ hv x).1
  · apply map_uniformOfFinset_eq_uniform
    intro x; rw [card_colzkOut]; exact (univ_card_aux x).1

theorem threeColZK_snd (a b : ColzkIn) :
    (threeColZK a b).map Prod.snd = PMF.uniformOfFintype ColzkOut := by
  unfold threeColZK
  simp only
  split_ifs with hv
  · apply map_uniformOfFinset_eq_uniform
    intro x; rw [card_colzkOut]; exact (colzk_card _ _ hv x).2
  · apply map_uniformOfFinset_eq_uniform
    intro x; rw [card_colzkOut]; exact (univ_card_aux x).2

theorem threeColZK_ns' :
    (∀ a b : ColzkIn, (threeColZK a b).map Prod.fst = PMF.uniformOfFintype ColzkOut) ∧
    (∀ a b : ColzkIn, (threeColZK a b).map Prod.snd = PMF.uniformOfFintype ColzkOut) ∧
    IsNoSignalling threeColZK :=
  ⟨threeColZK_fst, threeColZK_snd,
    fun a b b' => by rw [threeColZK_fst, threeColZK_fst],
    fun a a' b => by rw [threeColZK_snd, threeColZK_snd]⟩

end RelativisticZK205.ThreeCol


open RelativisticZK205.ThreeCol in
theorem solution :
    (∀ a b : ColzkIn, (threeColZK a b).map Prod.fst = PMF.uniformOfFintype ColzkOut) ∧
    (∀ a b : ColzkIn, (threeColZK a b).map Prod.snd = PMF.uniformOfFintype ColzkOut) ∧
    IsNoSignalling threeColZK := threeColZK_ns'
