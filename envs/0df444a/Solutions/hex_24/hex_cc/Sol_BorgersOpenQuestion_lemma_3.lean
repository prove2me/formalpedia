-- Prove2me | solution 1 for BorgersOpenQuestion.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:32:24.183976+00:00
-- url     : https://prove2.me/submissions/8cb147a3-cd19-4a38-b8d2-e52a2b75e801

import Mathlib
import Definitions.hex_1f.hex_38.Def_ProcNetStab_IsWeakOrder
import Definitions.hex_31.hex_87.Def_BorgersOpenQuestion_Model
import Definitions.hex_3e.hex_50.Def_BorgersOpenQuestion_Dominance
import Definitions.hex_be.hex_16.Def_BorgersOpenQuestion_Implementation

universe u
open BorgersOpenQuestion

private lemma euPure {Z : Type*} [Fintype Z] [DecidableEq Z] (v : Z → ℝ) (z : Z) :
    expectedUtility v (dirac z) = v z := by
  classical
  simp [expectedUtility, dirac, Pi.single_apply, ite_mul]

private lemma euMax {Z : Type*} [Fintype Z] (v : Z → ℝ) (z : Z) (h : ∀ x, v x ≤ v z)
    (y : Lottery Z) : expectedUtility v y ≤ v z := by
  calc
    _ ≤ ∑ x, y.val x * v z := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (y.property.1 x)
    _ = _ := by rw [← Finset.sum_mul, y.property.2, one_mul]

private lemma topState {I Z : Type*} [Fintype Z] [DecidableEq Z] (z : Z) :
    ∃ θ ∈ unaDomain I Z ∩ strictDomain I Z, ∀ i x, θ i z x := by
  classical
  let e := Fintype.equivFin Z
  let r (x : Z) : ℕ := if x = z then Fintype.card Z else (e x).val
  have inj : Function.Injective r := by
    intro x y he
    by_cases hx : x = z <;> by_cases hy : y = z
    · exact hx.trans hy.symm
    · simp [r,hx,hy] at he
      exact False.elim ((e y).isLt.ne he.symm)
    · simp [r,hx,hy] at he
      exact False.elim ((e x).isLt.ne he)
    · exact e.injective (Fin.ext (by simpa [r,hx,hy] using he))
  let θ : I → Z → Z → Prop := fun _ x y => r y ≤ r x
  have weak : θ ∈ ordinalStates I Z := fun _ => ⟨fun _ _ => le_total _ _, fun _ _ _ h k => k.trans h⟩
  refine ⟨θ, ⟨⟨weak, fun _ _ _ _ => Iff.rfl⟩, weak, fun _ _ _ a b => inj (le_antisymm b a)⟩, ?_⟩
  intro _ x
  change r x ≤ r z
  by_cases hx : x = z
  · simp [hx]
  · simpa [r,hx] using (e x).isLt.le

private lemma pureCoord {I Z : Type*} [DecidableEq I] [Fintype Z] [DecidableEq Z]
    {S : I → Type*} {g : ((i : I) → S i) → Lottery Z} {s : (i : I) → S i}
    {z : Z} (h : g s = dirac z) (i : I) : s i ∈ Sz g i z :=
  ⟨s, by simpa using h⟩

private lemma survives {I Z : Type*} [DecidableEq I] [Fintype Z] [DecidableEq Z]
    {S : I → Type*} {g : ((i : I) → S i) → Lottery Z} {u : I → Z → ℝ} {z : Z}
    (htop : ∀ i x, u i x ≤ u i z) (k : ℕ) : ∀ i, Sz g i z ⊆ udk g u k i := by
  induction k with
  | zero => exact fun _ _ _ => trivial
  | succ k ih =>
    intro i a ha
    refine ⟨ih i ha, ?_⟩
    obtain ⟨s, hs⟩ := ha
    rintro ⟨b, hb⟩
    have H := hb s (fun j hj => ih j (by simpa [Function.update_of_ne hj] using pureCoord hs j))
    rw [hs, euPure] at H
    exact H.not_ge (euMax _ _ (htop i) _)

theorem solution {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (hI : 2 ≤ Fintype.card I) (hZ : 2 ≤ Fintype.card Z)
    (Θ : Set (I → Z → Z → Prop)) (Ω : Set (I → Z → ℝ)) (f : (I → Z → Z → Prop) → Z)
    (hprob : IsCardinalProblem Θ Ω) (hsurj : Set.SurjOn f Θ Set.univ)
    (hdomLower : unaDomain I Z ∩ strictDomain I Z ⊆ Θ) (hdomUpper : Θ ⊆ strictDomain I Z)
    {S : I → Type u} (hS : ∀ i, Finite (S i)) (g : ((i : I) → S i) → Lottery Z)
    (himpl : UDInfImplements Θ Ω f g) :
    ∀ z : Z, g '' Set.pi Set.univ (fun i => Sz g i z) = {dirac z} := by
  classical
  intro z
  obtain ⟨θ, hθ, hz⟩ := hsurj (Set.mem_univ z)
  obtain ⟨u, hu⟩ := hprob.2.2 θ hθ
  have hex : dirac z ∈ g '' UDInf g u := by rw [himpl θ hθ u hu, hz]; rfl
  obtain ⟨s, _, hs⟩ := hex
  obtain ⟨θ', hθ', htop⟩ := topState (I := I) z
  obtain ⟨v, hv⟩ := hprob.2.2 θ' (hdomLower hθ')
  have incl : Set.pi Set.univ (fun i => Sz g i z) ⊆ UDInf g v := by
    intro t ht i _
    have H := survives (g := g) (fun j x => (hv.2 z x j).mp (htop j x))
    exact Set.mem_iInter.mpr fun k => H (k+1) i (ht i trivial)
  have sub := Set.image_mono (f := g) incl
  rw [himpl θ' (hdomLower hθ') v hv] at sub
  have mem : dirac z ∈ g '' Set.pi Set.univ (fun i => Sz g i z) :=
    ⟨s, fun i _ => pureCoord hs i, hs⟩
  have eq : dirac z = dirac (f θ') := sub mem
  rw [← eq] at sub
  exact Set.Subset.antisymm sub (Set.singleton_subset_iff.mpr mem)
