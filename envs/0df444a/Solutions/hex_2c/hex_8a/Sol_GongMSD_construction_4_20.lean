-- Prove2me | solution 1 for GongMSD.construction_4_20
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:05:33.202134+00:00
-- url     : https://prove2.me/submissions/6847e402-8257-4341-9acd-86012f6e8bd6

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C420

abbrev F4 := BinField 2

theorem two_eq_zero : (2 : F4) = 0 := by
  have h11 : (1 : F4) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

theorem card_F4 : Fintype.card F4 = 4 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num

/-! ### A computable model of `F_4`: `k ↦ (k mod 2) + (k div 2) ω` -/

def madd (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

def mmul (a b : Fin 4) : Fin 4 :=
  ![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2]] a b

def emb (ω : F4) : Fin 4 → F4 := ![0, 1, ω, ω + 1]

theorem emb_add (ω : F4) (a b : Fin 4) : emb ω (madd a b) = emb ω a + emb ω b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [madd, emb] <;> grind

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

theorem emb_mul (a b : Fin 4) : emb ω (mmul a b) = emb ω a * emb ω b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [mmul, emb] <;> grind

theorem emb_inj : Function.Injective (emb ω) := by
  have h2 := two_eq_zero
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢ <;> grind

theorem emb_bij : Function.Bijective (emb ω) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj ω hω, by simp [card_F4]⟩

end


/-! ### The 21 canonical points and the rows in the model -/

def pts (i : Fin 21) : Fin 3 → Fin 4 :=
  if h : i.val < 16 then ![1, ⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩]
  else if h' : i.val < 20 then ![0, 1, ⟨i.val - 16, by omega⟩] else ![0, 0, 1]

def canonM (k : Fin 3 → Fin 4) : Prop :=
  k 0 = 1 ∨ (k 0 = 0 ∧ k 1 = 1) ∨ (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 1)

instance (k : Fin 3 → Fin 4) : Decidable (canonM k) := by unfold canonM; infer_instance

theorem pts_canon : ∀ i, canonM (pts i) := by decide

theorem pts_inj : Function.Injective pts := by decide

theorem pts_surj : ∀ k : Fin 3 → Fin 4, canonM k → ∃ i, pts i = k := by decide

def mpow3 (a : Fin 4) : Fin 4 := mmul a (mmul a a)

/-- the rows of (4.20) in the model (`2` is `ω`) -/
def rowm : Fin 7 → (Fin 3 → Fin 4) → Fin 4 :=
  ![fun k => mmul (k 0) (madd (mpow3 (k 2)) (mmul 2 (mpow3 (k 1)))),
    fun k => mmul (k 1) (madd (mpow3 (k 0)) (mmul 2 (mpow3 (k 2)))),
    fun k => mmul (k 2) (madd (mpow3 (k 1)) (mmul 2 (mpow3 (k 0)))),
    fun k => mmul (mmul (k 0) (k 1)) (mmul (k 2) (k 2)),
    fun k => k 0, fun k => k 1, fun k => k 2]

def msum (f : Fin 21 → Fin 4) : Fin 4 := (List.finRange 21).foldr (fun i acc => madd (f i) acc) 0

set_option maxRecDepth 100000 in
theorem threeOrth_model : ∀ a b c : Fin 7,
    msum (fun i => mmul (mmul (rowm a (pts i)) (rowm b (pts i))) (rowm c (pts i))) =
      if a = b ∧ b = c ∧ a.val < 4 then 1 else 0 := by
  decide +kernel


/-! ### Bridge between the model and `F_4` -/

theorem canon_of (ω : F4) (k : Fin 3 → Fin 4) (hk : canonM k) :
    IsCanonProj (fun j => emb ω (k j)) := by
  rcases hk with h | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
  · left; simp [h, emb]
  · right; left; simp [h0, h1, emb]
  · right; right; simp [h0, h1, h2, emb]

def ptF (ω : F4) (i : Fin 21) : {v : Fin 3 → F4 // IsCanonProj v} :=
  ⟨fun j => emb ω (pts i j), canon_of ω (pts i) (pts_canon i)⟩

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

theorem ptF_bij : Function.Bijective (ptF ω) := by
  constructor
  · intro i j h
    apply pts_inj
    funext k
    have := congrArg (fun v : {v : Fin 3 → F4 // IsCanonProj v} => v.1 k) h
    exact emb_inj ω hω this
  · rintro ⟨v, hv⟩
    choose k hk using fun j => (emb_bij ω hω).2 (v j)
    have h1 : ∀ j, v j = 1 ↔ k j = 1 := fun j => by
      rw [← hk j]; exact ⟨fun h => emb_inj ω hω (h.trans rfl), fun h => by rw [h]; rfl⟩
    have h0 : ∀ j, v j = 0 ↔ k j = 0 := fun j => by
      rw [← hk j]; exact ⟨fun h => emb_inj ω hω (h.trans rfl), fun h => by rw [h]; rfl⟩
    have hc : canonM k := by
      unfold IsCanonProj at hv; unfold canonM
      simpa only [h1, h0] using hv
    obtain ⟨i, hi⟩ := pts_surj k hc
    refine ⟨i, Subtype.ext ?_⟩
    funext j
    simp [ptF, hi, hk]

theorem row_ptF (a : Fin 7) (i : Fin 21) : mat420 ω a (ptF ω i) = emb ω (rowm a (pts i)) := by
  have e2 : emb ω 2 = ω := rfl
  fin_cases a
  · show emb ω (pts i 0) * (emb ω (pts i 2) ^ 3 + ω * emb ω (pts i 1) ^ 3) =
      emb ω (mmul (pts i 0) (madd (mpow3 (pts i 2)) (mmul 2 (mpow3 (pts i 1)))))
    simp only [mpow3, emb_mul ω hω, emb_add ω, e2]; ring
  · show emb ω (pts i 1) * (emb ω (pts i 0) ^ 3 + ω * emb ω (pts i 2) ^ 3) =
      emb ω (mmul (pts i 1) (madd (mpow3 (pts i 0)) (mmul 2 (mpow3 (pts i 2)))))
    simp only [mpow3, emb_mul ω hω, emb_add ω, e2]; ring
  · show emb ω (pts i 2) * (emb ω (pts i 1) ^ 3 + ω * emb ω (pts i 0) ^ 3) =
      emb ω (mmul (pts i 2) (madd (mpow3 (pts i 1)) (mmul 2 (mpow3 (pts i 0)))))
    simp only [mpow3, emb_mul ω hω, emb_add ω, e2]; ring
  · show emb ω (pts i 0) * emb ω (pts i 1) * emb ω (pts i 2) ^ 2 =
      emb ω (mmul (mmul (pts i 0) (pts i 1)) (mmul (pts i 2) (pts i 2)))
    simp only [emb_mul ω hω]; ring
  · rfl
  · rfl
  · rfl

end

theorem emb_foldr (ω : F4) (f : Fin 21 → Fin 4) (l : List (Fin 21)) :
    emb ω (l.foldr (fun i acc => madd (f i) acc) 0) = (l.map fun i => emb ω (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.foldr_cons, emb_add, ih]

theorem emb_msum (ω : F4) (f : Fin 21 → Fin 4) : emb ω (msum f) = ∑ i, emb ω (f i) := by
  rw [msum, emb_foldr, Fin.sum_univ_def]

open Classical in
theorem threeOrth (ω : F4) (hω : ω ^ 2 = ω + 1) : ThreeOrth (mat420 ω) 4 := by
  intro a b c
  have hs := (ptF_bij ω hω).sum_comp (fun v => mat420 ω a v * mat420 ω b v * mat420 ω c v)
  rw [← hs]
  simp only [row_ptF ω hω, ← emb_mul ω hω]
  rw [← emb_msum ω, threeOrth_model]
  split_ifs <;> rfl


/-! ### Full rank -/

theorem omega_facts (ω : F4) (hω : ω ^ 2 = ω + 1) : ω ≠ 0 ∧ ω + 1 ≠ 0 := by
  constructor
  · intro h; rw [h] at hω; simp at hω
  · intro h
    have h' : ω = 1 := by
      have := eq_neg_of_add_eq_zero_left h; rwa [CharTwo.neg_eq] at this
    rw [h'] at hω; norm_num at hω
    exact one_ne_zero (hω.trans two_eq_zero)

theorem xgen (ω : F4) (hω : ω ^ 2 = ω + 1) : IsXGenerator (mat420 ω) 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ (i : Fin 21) (V : Fin 7 → Fin 4), (fun a => rowm a (pts i)) = V →
      ∑ a, g a * emb ω (V a) = 0 := by
    intro i V hV
    have := congrFun hg (ptF ω i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row_ptF ω hω] at this
    rw [← hV]; exact this
  have e0 := ev 0 ![0, 0, 0, 0, 1, 0, 0] (by decide)
  have e16 := ev 16 ![0, 0, 0, 0, 0, 1, 0] (by decide)
  have e20 := ev 20 ![0, 0, 0, 0, 0, 0, 1] (by decide)
  have e4 := ev 4 ![2, 1, 0, 0, 1, 1, 0] (by decide)
  have e17 := ev 17 ![0, 2, 1, 0, 0, 1, 1] (by decide)
  have e1 := ev 1 ![1, 0, 2, 0, 1, 0, 1] (by decide)
  have e8 := ev 8 ![2, 2, 0, 0, 1, 2, 0] (by decide)
  have e5 := ev 5 ![3, 3, 3, 1, 1, 1, 1] (by decide)
  simp [Fin.sum_univ_seven, emb] at e0 e16 e20 e4 e17 e1 e8 e5
  have h2 := two_eq_zero
  obtain ⟨hω0, hω1⟩ := omega_facts ω hω
  intro i
  fin_cases i <;> simp <;> grind


/-! ### Z-distance -/

theorem orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem zdist_eq {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (L S : Submodule F (ι → F)) (d : ℕ)
    (hlow : ∀ v : ι → F, IsOrthTo v S → ¬ IsOrthTo v L → d ≤ hammingNorm v)
    (v : ι → F) (h1 : IsOrthTo v S) (h2 : ¬ IsOrthTo v L) (h3 : hammingNorm v ≤ d) :
    zDistanceOf L S = d := by
  apply le_antisymm
  · exact iInf_le_of_le v (iInf_le_of_le h1 (iInf_le_of_le h2 (by exact_mod_cast h3)))
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast hlow w a b

theorem two_supp {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F] (i0 : ι) (v : ι → F)
    (h : hammingNorm v ≤ 2) : ∃ i j : ι, ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  classical
  set s := Finset.univ.filter (fun i => v i ≠ 0) with hs
  have hc : s.card ≤ 2 := by
    have : hammingNorm v = s.card := by rw [hammingNorm]
    omega
  have key : ∀ k, k ∉ s → v k = 0 := by
    intro k hk; simpa [hs] using hk
  interval_cases hcs : s.card
  · rw [Finset.card_eq_zero] at hcs
    exact ⟨i0, i0, fun k _ _ => key k (by simp [hcs])⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcs
    exact ⟨a, a, fun k hk _ => key k (by simp [ha, hk])⟩
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hcs
    exact ⟨a, b, fun k hk hk' => key k (by simp [hab, hk, hk'])⟩

set_option maxRecDepth 100000 in
theorem indep_model : ∀ i i' : Fin 21, i ≠ i' → ∀ α β : Fin 4,
    (∀ j : Fin 3, madd (mmul α (pts i j)) (mmul β (pts i' j)) = 0) → α = 0 ∧ β = 0 := by
  decide +kernel

theorem single_model : ∀ i : Fin 21, ∀ α : Fin 4, (∀ j : Fin 3, mmul α (pts i j) = 0) → α = 0 := by
  decide

theorem model_sum3 : ∀ a : Fin 7, madd (madd (rowm a (pts 0)) (rowm a (pts 4))) (rowm a (pts 16)) =
    ![2, 1, 0, 0, 0, 0, 0] a := by
  decide

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

open Classical in
theorem low (v : {v : Fin 3 → F4 // IsCanonProj v} → F4)
    (hS : IsOrthTo v (stabSpace (mat420 ω) 4)) (hL : ¬ IsOrthTo v (rowSpace (mat420 ω))) :
    3 ≤ hammingNorm v := by
  have hcoord : ∀ j : Fin 3, ∑ u, v u * u.1 j = 0 := by
    intro j
    have := hS (mat420 ω (⟨j.val + 4, by omega⟩ : Fin 7)) (Submodule.subset_span ⟨_, by simp, rfl⟩)
    fin_cases j <;> simpa [dotProduct, mat420] using this
  by_contra hlt
  push Not at hlt
  obtain ⟨p, q, hpq⟩ := two_supp (ptF ω 0) v (by omega)
  obtain ⟨i, rfl⟩ := (ptF_bij ω hω).2 p
  obtain ⟨i', rfl⟩ := (ptF_bij ω hω).2 q
  obtain ⟨α, hα⟩ := (emb_bij ω hω).2 (v (ptF ω i))
  obtain ⟨β, hβ⟩ := (emb_bij ω hω).2 (v (ptF ω i'))
  have hv0 : v = 0 := by
    by_cases hii : i = i'
    · subst hii
      have hz : ∀ j : Fin 3, mmul α (pts i j) = 0 := by
        intro j
        have := hcoord j
        rw [Fintype.sum_eq_single (ptF ω i) (fun u hu => by rw [hpq u hu hu, zero_mul])] at this
        apply emb_inj ω hω
        rw [emb_mul ω hω, hα]; exact this
      have := single_model i α hz
      funext u
      by_cases hu : u = ptF ω i
      · rw [hu, ← hα, this]; rfl
      · exact hpq u hu hu
    · have hne : ptF ω i ≠ ptF ω i' := fun h => hii ((ptF_bij ω hω).1 h)
      have hz : ∀ j : Fin 3, madd (mmul α (pts i j)) (mmul β (pts i' j)) = 0 := by
        intro j
        have := hcoord j
        rw [Fintype.sum_eq_add (ptF ω i) (ptF ω i') hne
          (fun u hu => by rw [hpq u hu.1 hu.2, zero_mul])] at this
        apply emb_inj ω hω
        rw [emb_add ω, emb_mul ω hω, emb_mul ω hω, hα, hβ]; exact this
      obtain ⟨h1, h2⟩ := indep_model i i' hii α β hz
      funext u
      by_cases hu : u = ptF ω i
      · rw [hu, ← hα, h1]; rfl
      · by_cases hu' : u = ptF ω i'
        · rw [hu', ← hβ, h2]; rfl
        · exact hpq u hu hu'
  apply hL
  rw [hv0]; intro w _; simp

end


section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)

/-- the weight-3 witness on the points `(1:0:0), (1:1:0), (0:1:0)` -/
noncomputable def v0 : {v : Fin 3 → F4 // IsCanonProj v} → F4 := fun u =>
  if (Equiv.ofBijective (ptF ω) (ptF_bij ω hω)).symm u ∈ ({0, 4, 16} : Finset (Fin 21)) then 1 else 0

open Classical in
theorem dot_v0 (g : {v : Fin 3 → F4 // IsCanonProj v} → F4) :
    v0 ω hω ⬝ᵥ g = g (ptF ω 0) + g (ptF ω 4) + g (ptF ω 16) := by
  unfold dotProduct
  rw [← (ptF_bij ω hω).sum_comp (fun u => v0 ω hω u * g u)]
  have hsymm : ∀ i, (Equiv.ofBijective (ptF ω) (ptF_bij ω hω)).symm (ptF ω i) = i := fun i =>
    (Equiv.ofBijective (ptF ω) (ptF_bij ω hω)).symm_apply_apply i
  simp only [v0, hsymm, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

include hω

open Classical in
theorem zdist : zDistance (mat420 ω) 4 = 3 := by
  unfold zDistance
  have hrow : ∀ a, v0 ω hω ⬝ᵥ mat420 ω a = emb ω (![2, 1, 0, 0, 0, 0, 0] a) := by
    intro a
    rw [dot_v0, row_ptF ω hω, row_ptF ω hω, row_ptF ω hω, ← emb_add ω, ← emb_add ω, model_sum3]
  refine zdist_eq _ _ 3 (low ω hω) (v0 ω hω) ?_ ?_ ?_
  · unfold stabSpace; rw [orth_span]; rintro _ ⟨a, ha, rfl⟩
    rw [hrow]
    fin_cases a <;> simp at ha ⊢ <;> rfl
  · intro h
    have := h (mat420 ω 0) (Submodule.subset_span ⟨0, rfl⟩)
    rw [hrow] at this
    exact (omega_facts ω hω).1 this
  · unfold hammingNorm
    have hsub : (Finset.univ.filter fun u => v0 ω hω u ≠ 0) ⊆
        ({0, 4, 16} : Finset (Fin 21)).image (ptF ω) := by
      intro u hu
      have hu' : v0 ω hω u ≠ 0 := by simpa using hu
      rw [Finset.mem_image]
      refine ⟨(Equiv.ofBijective (ptF ω) (ptF_bij ω hω)).symm u, ?_, ?_⟩
      · by_contra hc; exact hu' (by simp [v0, hc])
      · exact (Equiv.ofBijective (ptF ω) (ptF_bij ω hω)).apply_symm_apply u
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    decide

end

end A19C420

open A19C420 in
open Classical in
theorem solution (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    IsXGenerator (mat420 ω) 4 ∧ ThreeOrth (mat420 ω) 4 ∧ zDistance (mat420 ω) 4 = 3 :=
  ⟨xgen ω hω, threeOrth ω hω, zdist ω hω⟩
