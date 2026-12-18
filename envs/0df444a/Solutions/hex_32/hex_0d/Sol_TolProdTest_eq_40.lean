-- Prove2me | solution 1 for TolProdTest.eq_40
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:26:00.785592+00:00
-- url     : https://prove2.me/submissions/bc57c8bd-3f38-4afc-8899-e0526f38772f

import Mathlib
import Definitions.hex_32.hex_a2.Def_TolProdTest_fprod
import Definitions.hex_ff.hex_43.Def_TolProdTest_zk

set_option autoImplicit false
open Matrix
open scoped ComplexOrder

namespace LQ
open TolProdTest

variable {d : ℕ}

def sw (u : Fin 2 → Fin d) : Fin 2 → Fin d := fun j => u (Equiv.swap 0 1 j)

lemma sw_sw (u : Fin 2 → Fin d) : sw (sw u) = u := by
  funext j; simp [sw]

lemma eq_sw_iff (u v : Fin 2 → Fin d) : u = sw v ↔ v = sw u := by
  constructor
  · rintro rfl; exact (sw_sw v).symm
  · rintro rfl; exact (sw_sw u).symm

noncomputable def sgnB (e : Bool) : ℂ := if e then -1 else 1

noncomputable def loc (e : Bool) (u v : Fin 2 → Fin d) : ℂ :=
  ((if u = v then 1 else 0) + sgnB e * (if u = sw v then 1 else 0)) / 2

lemma loc_symm (e : Bool) (u v : Fin 2 → Fin d) : loc e u v = loc e v u := by
  unfold loc
  simp only [eq_sw_iff u v]
  by_cases h : u = v
  · subst h; simp
  · have h' : ¬ v = u := fun h'' => h h''.symm
    simp [h, h']

lemma loc_star (e : Bool) (u v : Fin 2 → Fin d) : star (loc e u v) = loc e u v := by
  unfold loc sgnB
  cases e <;> split_ifs <;> simp

lemma loc_add (u v : Fin 2 → Fin d) :
    loc false u v + loc true u v = if u = v then 1 else 0 := by
  unfold loc sgnB
  simp only [Bool.false_eq_true, if_true, if_false]
  split_ifs <;> ring

lemma ite_sw (u w : Fin 2 → Fin d) :
    (if u = sw w then (1 : ℂ) else 0) = if w = sw u then 1 else 0 := by
  simp only [eq_sw_iff u w]

lemma loc_mul_sum (e e' : Bool) (u v : Fin 2 → Fin d) :
    ∑ w, loc e u w * loc e' w v = if e = e' then loc e u v else 0 := by
  unfold loc
  have h1 : ∀ w : Fin 2 → Fin d,
      ((if u = w then (1:ℂ) else 0) + sgnB e * (if u = sw w then 1 else 0)) / 2 *
        (((if w = v then (1:ℂ) else 0) + sgnB e' * (if w = sw v then 1 else 0)) / 2) =
      ((if u = w then (if w = v then (1:ℂ) else 0) else 0)
        + sgnB e' * (if u = w then (if w = sw v then (1:ℂ) else 0) else 0)
        + sgnB e * (if w = sw u then (if w = v then (1:ℂ) else 0) else 0)
        + sgnB e * sgnB e' * (if w = sw u then (if w = sw v then (1:ℂ) else 0) else 0)) / 4 := by
    intro w
    rw [ite_sw u w]
    split_ifs <;> first | contradiction | ring
  simp only [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 : (sw u = sw v) ↔ u = v := by
    constructor
    · intro h; have := congrArg sw h; simpa [sw_sw] using this
    · rintro rfl; rfl
  have h3 : (sw u = v) ↔ u = sw v := by
    rw [eq_sw_iff u v, eq_comm]
  simp only [h2, h3]
  cases e <;> cases e' <;> simp only [sgnB, Bool.false_eq_true, if_true, if_false] <;>
    split_ifs <;> first | contradiction | ring


noncomputable def piE {S : Type} [Fintype S] (d : ℕ) (ε : S → Bool) :
    Matrix (Fin 2 → S → Fin d) (Fin 2 → S → Fin d) ℂ :=
  Matrix.of fun x y => ∏ i, loc (ε i) (fun j => x j i) (fun j => y j i)

variable {S : Type} [Fintype S] [DecidableEq S]

lemma sum_prod_split (F : S → (Fin 2 → Fin d) → ℂ) :
    ∑ y : Fin 2 → S → Fin d, ∏ i, F i (fun j => y j i) = ∏ i, ∑ w, F i w := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piComm fun (_ : Fin 2) (_ : S) => Fin d) _ _ (fun y => rfl)

lemma piE_mul_apply (ε ε' : S → Bool) (x z : Fin 2 → S → Fin d) :
    (piE d ε * piE d ε') x z = if ε = ε' then piE d ε x z else 0 := by
  simp only [piE, mul_apply, of_apply, ← Finset.prod_mul_distrib]
  have key : (∑ y : Fin 2 → S → Fin d, ∏ i, (loc (ε i) (fun j => x j i) (fun j => y j i) *
      loc (ε' i) (fun j => y j i) (fun j => z j i))) =
      ∏ i, ∑ w, loc (ε i) (fun j => x j i) w * loc (ε' i) w (fun j => z j i) :=
    sum_prod_split (fun i w => loc (ε i) (fun j => x j i) w * loc (ε' i) w (fun j => z j i))
  rw [key]
  simp only [loc_mul_sum]
  by_cases h : ε = ε'
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, ε i ≠ ε' i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simp [h]

lemma piE_mul (ε ε' : S → Bool) :
    piE d ε * piE d ε' = if ε = ε' then piE d ε else 0 := by
  ext x z
  rw [piE_mul_apply]
  split_ifs <;> simp

lemma piE_conjTranspose (ε : S → Bool) : (piE d ε)ᴴ = piE d ε := by
  ext x y
  simp only [conjTranspose_apply, piE, of_apply, star_prod, loc_star]
  exact Finset.prod_congr rfl (fun i _ => loc_symm _ _ _)

lemma piE_posSemidef (ε : S → Bool) : (piE d ε).PosSemidef := by
  have h : piE d ε = (piE d ε)ᴴ * piE d ε := by
    rw [piE_conjTranspose, piE_mul, if_pos rfl]
  rw [h]; exact posSemidef_conjTranspose_mul_self _

lemma sum_piE : ∑ ε : S → Bool, piE d ε = 1 := by
  ext x y
  simp only [Matrix.sum_apply, piE, of_apply]
  rw [← Fintype.prod_sum (fun i e => loc e (fun j => x j i) (fun j => y j i))]
  simp only [Fintype.sum_bool, add_comm (loc true _ _), loc_add]
  rw [Finset.prod_boole, one_apply]
  congr 1
  apply propext
  constructor
  · intro h; funext j i; exact congrFun (h i (Finset.mem_univ i)) j
  · rintro rfl i _; rfl

noncomputable def sgnP (e : Bool) (s : Equiv.Perm (Fin 2)) : ℂ :=
  if e = true ∧ s ≠ 1 then -1 else 1

lemma perm2_cases (s : Equiv.Perm (Fin 2)) : s = 1 ∨ s = Equiv.swap 0 1 := by
  revert s; decide

lemma loc_perm (s : Equiv.Perm (Fin 2)) (u v : Fin 2 → Fin d) :
    (if u = (fun j => v (s.symm j)) then (1:ℂ) else 0) = ∑ e, sgnP e s * loc e u v := by
  rcases perm2_cases s with rfl | rfl
  · simp only [Fintype.sum_bool, sgnP]
    rw [show (fun j => v ((1 : Equiv.Perm (Fin 2)).symm j)) = v from rfl, ← loc_add]
    simp; ring
  · simp only [Fintype.sum_bool, sgnP]
    rw [show (fun j => v ((Equiv.swap (0 : Fin 2) 1).symm j)) = sw v from by
      funext j; simp [sw]]
    have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
    simp only [hne, ne_eq, not_false_eq_true, and_true, if_true, Bool.false_eq_true, and_false,
      if_false, loc, sgnB]
    split_ifs <;> ring

lemma regPermOp_eq (τ : S → Equiv.Perm (Fin 2)) :
    regPermOp d τ = ∑ ε : S → Bool, (∏ i, sgnP (ε i) (τ i)) • piE d ε := by
  ext x y
  simp only [regPermOp, Matrix.sum_apply, Matrix.smul_apply, piE, of_apply, smul_eq_mul]
  have h1 : (x = fun j i => y ((τ i).symm j) i) ↔
      ∀ i ∈ (Finset.univ : Finset S), (fun j => x j i) = (fun j => y ((τ i).symm j) i) := by
    constructor
    · rintro rfl i _; rfl
    · intro h; funext j i; exact congrFun (h i (Finset.mem_univ i)) j
  rw [show (if x = (fun j i => y ((τ i).symm j) i) then (1:ℂ) else 0) =
      ∏ i, (if (fun j => x j i) = (fun j => y ((τ i).symm j) i) then (1:ℂ) else 0) from by
    by_cases hx : x = (fun j i => y ((τ i).symm j) i)
    · rw [if_pos hx]; symm
      exact Finset.prod_eq_one (fun i hi => if_pos (h1.mp hx i hi))
    · rw [if_neg hx]; symm
      have : ¬ ∀ i ∈ (Finset.univ : Finset S),
          (fun j => x j i) = (fun j => y ((τ i).symm j) i) := fun h => hx (h1.mpr h)
      push_neg at this
      obtain ⟨i, hi, hne⟩ := this
      exact Finset.prod_eq_zero hi (if_neg hne)]
  have hloc : ∀ i, (if (fun j => x j i) = (fun j => y ((τ i).symm j) i) then (1:ℂ) else 0) =
      ∑ e, sgnP e (τ i) * loc e (fun j => x j i) (fun j => y j i) :=
    fun i => loc_perm (τ i) (fun j => x j i) (fun j => y j i)
  simp only [hloc]
  rw [Fintype.prod_sum]
  simp only [← Finset.prod_mul_distrib]


lemma sum_perm2 (f : Equiv.Perm (Fin 2) → ℂ) : ∑ s, f s = f 1 + f (Equiv.swap 0 1) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} from by decide]
  rw [Finset.sum_pair (by decide)]

/-- the 0/1 coefficient of `piE ε` in `symProjOn d C T 2` -/
noncomputable def chiR {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (T : Finset ι)
    (ε : S → Bool) : ℝ :=
  if ∀ c ∈ T, Even (Finset.univ.filter fun i => C i = c ∧ ε i = true).card then 1 else 0

lemma coeff_eq {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (T : Finset ι)
    (ε : S → Bool) :
    ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ σ : ι → Equiv.Perm (Fin 2), ∏ i, sgnP (ε i) (if C i ∈ T then σ (C i) else 1) =
      (chiR C T ε : ℂ) := by
  have h1 : ∀ σ : ι → Equiv.Perm (Fin 2),
      ∏ i, sgnP (ε i) (if C i ∈ T then σ (C i) else 1) =
      ∏ c, ∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then σ c else 1) := by
    intro σ
    rw [← Finset.prod_fiberwise Finset.univ C]
    refine Finset.prod_congr rfl (fun c _ => Finset.prod_congr rfl (fun i hi => ?_))
    rw [(Finset.mem_filter.mp hi).2]
  simp only [h1]
  rw [← Fintype.prod_sum (fun c s => ∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then s else 1))]
  simp only [sum_perm2]
  have hsw : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
  have h2 : ∀ c : ι, (∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then (1 : Equiv.Perm (Fin 2)) else 1)) +
      (∏ i ∈ Finset.univ.filter (fun i => C i = c),
        sgnP (ε i) (if c ∈ T then Equiv.swap 0 1 else 1)) =
      2 * (if c ∈ T → Even (Finset.univ.filter fun i => C i = c ∧ ε i = true).card
        then 1 else 0) := by
    intro c
    by_cases hc : c ∈ T
    · simp only [hc, if_true, true_implies]
      have e1 : ∏ i ∈ Finset.univ.filter (fun i => C i = c), sgnP (ε i) 1 = 1 :=
        Finset.prod_eq_one (fun i _ => by simp [sgnP])
      have e2 : ∏ i ∈ Finset.univ.filter (fun i => C i = c), sgnP (ε i) (Equiv.swap 0 1) =
          (-1) ^ (Finset.univ.filter fun i => C i = c ∧ ε i = true).card := by
        simp only [sgnP, hsw, ne_eq, not_false_eq_true, and_true]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
          Finset.filter_filter]
      rw [e1, e2]
      split_ifs with he
      · rw [he.neg_one_pow]; ring
      · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; ring
    · simp only [hc, if_false, false_implies, if_true]
      rw [Finset.prod_eq_one (fun i _ => by simp [sgnP])]
      ring
  simp only [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul, Finset.prod_boole]
  simp only [chiR, Finset.mem_univ, true_implies]
  split_ifs <;> simp

lemma symProjOn_eq {ι : Type} [Fintype ι] [DecidableEq ι] (C : S → ι) (T : Finset ι) :
    symProjOn d C T 2 = ∑ ε : S → Bool, (chiR C T ε : ℂ) • piE d ε := by
  unfold symProjOn
  simp only [regPermOp_eq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ε _ => ?_)
  rw [← Finset.sum_smul, ← Finset.mul_sum, ← coeff_eq C T ε]
  norm_num

/-- products of diagonal combinations -/
lemma diag_mul (α β : (S → Bool) → ℂ) :
    (∑ ε, α ε • piE d ε) * (∑ ε, β ε • piE d ε) = ∑ ε, (α ε * β ε) • piE d ε := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, piE_mul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma diag_posSemidef (r : (S → Bool) → ℝ) (hr : ∀ ε, 0 ≤ r ε) :
    (∑ ε, (r ε : ℂ) • piE d ε).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro ε _
  exact (piE_posSemidef ε).smul (by exact_mod_cast hr ε)

end LQ

namespace LQ
open TolProdTest
variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

lemma chiR_id (T : Finset S) (ε : S → Bool) :
    chiR (id : S → S) T ε = if ∀ i ∈ T, ε i = false then 1 else 0 := by
  unfold chiR
  have h : ∀ i, (Finset.univ.filter fun j => id j = i ∧ ε j = true).card =
      if ε i = true then 1 else 0 := by
    intro i
    by_cases hi : ε i = true
    · rw [if_pos hi, Finset.card_eq_one]; exact ⟨i, by ext j; simp; rintro rfl; exact hi⟩
    · rw [if_neg hi, Finset.card_eq_zero]; ext j; simp; rintro rfl; simpa using hi
  simp only [h]
  congr 1
  apply propext
  constructor
  · intro H i hi; have := H i hi; split_ifs at this with h1
    · simp at this
    · simpa using h1
  · intro H i hi; simp [H i hi]


end LQ

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- the two-copy vector `w ⊗ w` -/
def twoVec (w : (S → Fin d) → ℂ) : (Fin 2 → S → Fin d) → ℂ := fun x => ∏ j, w (x j)

/-- the all-symmetric projector -/
noncomputable abbrev Q0 (d : ℕ) (S : Type) [Fintype S] : Matrix (Fin 2 → S → Fin d) (Fin 2 → S → Fin d) ℂ :=
  piE d (fun _ : S => false)

lemma qk_two : qk S d 2 = Q0 d S := by
  unfold qk symProjBlocks
  rw [symProjOn_eq]
  have h : ∀ ε : S → Bool, (chiR (id : S → S) Finset.univ ε : ℂ) =
      if ε = (fun _ => false) then 1 else 0 := by
    intro ε
    rw [chiR_id]
    simp only [Finset.mem_univ, true_implies]
    by_cases hε : ε = fun _ => false
    · subst hε; simp
    · rw [if_neg hε]
      have : ¬ ∀ s, ε s = false := fun h' => hε (funext h')
      rw [if_neg this]; simp
  simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma zk_eq (w : (S → Fin d) → ℂ) :
    zk (Matrix.vecMulVec w (star w)) 2 = (star (twoVec w) ⬝ᵥ (Q0 d S *ᵥ twoVec w)).re := by
  unfold zk zkC
  rw [show symProjBlocks d (id : S → S) 2 = qk S d 2 from rfl, qk_two]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec,
    ShadowTomography.UpperBound.tensorPow, Matrix.vecMulVec_apply, twoVec, Pi.star_apply,
    Finset.mul_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [star_prod]; ring

/-- `0 ≤ ⟨X|Q0|X⟩ ≤ ⟨X|X⟩` -/
lemma Q0_bounds (X : (Fin 2 → S → Fin d) → ℂ) :
    0 ≤ (star X ⬝ᵥ (Q0 d S *ᵥ X)).re ∧
      (star X ⬝ᵥ (Q0 d S *ᵥ X)).re ≤ (star X ⬝ᵥ X).re := by
  refine ⟨(piE_posSemidef _).re_dotProduct_nonneg X, ?_⟩
  have hsum := sum_piE (d := d) (S := S)
  have hrest : (1 - Q0 d S).PosSemidef := by
    rw [← hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ : S => false))]
    simp only [add_sub_cancel_right]
    exact Matrix.posSemidef_sum _ (fun ε _ => piE_posSemidef ε)
  have h2 : 0 ≤ (star X ⬝ᵥ ((1 - Q0 d S) *ᵥ X)).re := hrest.re_dotProduct_nonneg X
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.one_mulVec] at h2
  linarith

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

/-- splitting the two-copy basis at a site -/
def sp2 (s₀ : S) : (Fin 2 → S → Fin d) ≃ (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d) where
  toFun x := (fun j => x j s₀, fun j s => x j s.1)
  invFun p := fun j => (Equiv.funSplitAt s₀ (Fin d)).symm (p.1 j, p.2 j)
  left_inv x := by
    funext j s
    by_cases h : s = s₀
    · subst h; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [Equiv.funSplitAt, Equiv.piSplitAt, h]
  right_inv p := by
    obtain ⟨α, x'⟩ := p
    simp only [Prod.mk.injEq]
    constructor
    · funext j; simp [Equiv.funSplitAt, Equiv.piSplitAt]
    · funext j s; simp [Equiv.funSplitAt, Equiv.piSplitAt, s.2]

lemma sp2_symm_apply (s₀ : S) (α : Fin 2 → Fin d) (x' : Fin 2 → {s // s ≠ s₀} → Fin d)
    (j : Fin 2) : (sp2 s₀).symm (α, x') j = (Equiv.funSplitAt s₀ (Fin d)).symm (α j, x' j) := rfl

lemma Q0_split (s₀ : S) (α β : Fin 2 → Fin d) (x' y' : Fin 2 → {s // s ≠ s₀} → Fin d) :
    Q0 d S ((sp2 s₀).symm (α, x')) ((sp2 s₀).symm (β, y')) =
      loc false α β * Q0 d {s // s ≠ s₀} x' y' := by
  simp only [Q0, piE, Matrix.of_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ s₀]
  congr 1
  · congr 1 <;> funext j <;> simp [sp2_symm_apply, Equiv.funSplitAt, Equiv.piSplitAt]
  · refine Finset.prod_congr rfl (fun s _ => ?_)
    congr 1 <;> funext j <;> simp [sp2_symm_apply, Equiv.funSplitAt, Equiv.piSplitAt, s.2]

lemma qf_split (s₀ : S) (X : (Fin 2 → S → Fin d) → ℂ) :
    star X ⬝ᵥ (Q0 d S *ᵥ X) =
      ∑ α : Fin 2 → Fin d, ∑ x' : Fin 2 → {s // s ≠ s₀} → Fin d,
        ∑ β : Fin 2 → Fin d, ∑ y' : Fin 2 → {s // s ≠ s₀} → Fin d,
          star (X ((sp2 s₀).symm (α, x'))) * (loc false α β * Q0 d {s // s ≠ s₀} x' y') *
            X ((sp2 s₀).symm (β, y')) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← (sp2 s₀).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun x' _ => ?_))
  rw [← (sp2 s₀).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun y' _ => ?_))
  rw [Q0_split]; ring

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

section decomp
variable (s₀ : S) (w : (S → Fin d) → ℂ) (U : Matrix (Fin d) (Fin d) ℂ)

/-- the branch vectors `w_i(y) = Σ_a conj(U a i) w(a, y)` -/
noncomputable def wi (i : Fin d) : ({s // s ≠ s₀} → Fin d) → ℂ := fun y =>
  ∑ a, star (U a i) * w ((Equiv.funSplitAt s₀ (Fin d)).symm (a, y))

/-- the two-copy branch vectors -/
noncomputable def Wf (f : Fin 2 → Fin d) : (Fin 2 → {s // s ≠ s₀} → Fin d) → ℂ := fun x' =>
  ∏ j, wi s₀ w U (f j) (x' j)

variable {s₀ w U}

lemma w_expand (hU : U * Uᴴ = 1) (a : Fin d) (y : {s // s ≠ s₀} → Fin d) :
    w ((Equiv.funSplitAt s₀ (Fin d)).symm (a, y)) = ∑ i, U a i * wi s₀ w U i y := by
  simp only [wi, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h : ∀ b : Fin d, ∑ i, U a i * star (U b i) = if a = b then 1 else 0 := by
    intro b
    have := congrFun (congrFun hU a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    exact this
  simp only [← Finset.sum_mul, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

lemma twoVec_expand (hU : U * Uᴴ = 1) (α : Fin 2 → Fin d) (x' : Fin 2 → {s // s ≠ s₀} → Fin d) :
    twoVec w ((sp2 s₀).symm (α, x')) =
      ∑ f : Fin 2 → Fin d, (∏ j, U (α j) (f j)) * Wf s₀ w U f x' := by
  simp only [twoVec, sp2_symm_apply, w_expand hU, Wf]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma A_orth (hU : Uᴴ * U = 1) (f h : Fin 2 → Fin d) :
    ∑ α : Fin 2 → Fin d, star (∏ j, U (α j) (f j)) * ∏ j, U (α j) (h j) =
      if f = h then 1 else 0 := by
  have hUU : ∀ i k : Fin d, ∑ a, star (U a i) * U a k = if i = k then 1 else 0 := by
    intro i k
    have := congrFun (congrFun hU i) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    exact this
  have h1 : ∀ α : Fin 2 → Fin d, star (∏ j, U (α j) (f j)) * ∏ j, U (α j) (h j) =
      ∏ j, (star (U (α j) (f j)) * U (α j) (h j)) := by
    intro α; rw [star_prod, ← Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun j a => star (U a (f j)) * U a (h j))]
  simp only [hUU]
  rw [Finset.prod_boole]
  congr 1
  apply propext
  simp only [Finset.mem_univ, true_implies]
  exact ⟨fun hh => funext hh, fun hh j => by rw [hh]⟩

lemma loc_sum (α : Fin 2 → Fin d) (G : (Fin 2 → Fin d) → ℂ) :
    ∑ β, loc false α β * G β = (G α + G (sw α)) / 2 := by
  have h : ∀ β, loc false α β * G β =
      ((if β = α then G β else 0) + (if β = sw α then G β else 0)) / 2 := by
    intro β
    unfold loc sgnB
    simp only [Bool.false_eq_true, if_false, one_mul, eq_sw_iff α β]
    by_cases h1 : β = α
    · subst h1; split_ifs <;> ring
    · have h1' : ¬ α = β := fun h => h1 h.symm
      split_ifs <;> first | ring | (exfalso; tauto)
  simp only [h, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

/-- the first-site form factor -/
lemma ell_eq (hU : Uᴴ * U = 1) (f g : Fin 2 → Fin d) :
    ∑ α : Fin 2 → Fin d, ∑ β : Fin 2 → Fin d,
      star (∏ j, U (α j) (f j)) * loc false α β * ∏ j, U (β j) (g j) =
      ((if f = g then 1 else 0) + (if f = fun j => g (Equiv.swap 0 1 j) then 1 else 0)) / 2 := by
  have h1 : ∀ α : Fin 2 → Fin d, ∑ β : Fin 2 → Fin d,
      star (∏ j, U (α j) (f j)) * loc false α β * ∏ j, U (β j) (g j) =
      star (∏ j, U (α j) (f j)) * ((∏ j, U (α j) (g j)) +
        ∏ j, U (α j) (g (Equiv.swap 0 1 j))) / 2 := by
    intro α
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [loc_sum α (fun β => ∏ j, U (β j) (g j))]
    have : ∏ j, U (sw α j) (g j) = ∏ j, U (α j) (g (Equiv.swap 0 1 j)) := by
      simp only [sw]
      exact Fintype.prod_equiv (Equiv.swap 0 1) _ _ (fun j => by simp)
    rw [this]; ring
  simp only [h1, mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [A_orth hU f g, A_orth hU f (fun j => g (Equiv.swap 0 1 j))]



lemma sum_comm3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (T : A → B → C → ℂ) :
    ∑ a, ∑ b, ∑ c, T a b c = ∑ b, ∑ c, ∑ a, T a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]

lemma bilin {P F : Type} [Fintype P] [Fintype F] (c : F → P → ℂ) (M : P → P → ℂ) :
    ∑ p, ∑ q, star (∑ f, c f p) * M p q * ∑ g, c g q =
      ∑ f, ∑ g, ∑ p, ∑ q, star (c f p) * M p q * c g q := by
  calc ∑ p, ∑ q, star (∑ f, c f p) * M p q * ∑ g, c g q
      = ∑ p, ∑ q, ∑ g, ∑ f, star (c f p) * M p q * c g q := by
        simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
    _ = ∑ p, ∑ q, ∑ f, ∑ g, star (c f p) * M p q * c g q :=
        Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => Finset.sum_comm))
    _ = ∑ p, ∑ f, ∑ g, ∑ q, star (c f p) * M p q * c g q :=
        Finset.sum_congr rfl (fun p _ => sum_comm3 (fun q f g => star (c f p) * M p q * c g q))
    _ = _ := sum_comm3 (fun p f g => ∑ q, star (c f p) * M p q * c g q)

lemma qf_split' (X : (Fin 2 → S → Fin d) → ℂ) :
    star X ⬝ᵥ (Q0 d S *ᵥ X) =
      ∑ p : (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d),
        ∑ q : (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d),
          star (X ((sp2 s₀).symm p)) * (loc false p.1 q.1 * Q0 d {s // s ≠ s₀} p.2 q.2) *
            X ((sp2 s₀).symm q) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← (sp2 s₀).symm.sum_comp]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← (sp2 s₀).symm.sum_comp]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  obtain ⟨α, x'⟩ := p
  obtain ⟨β, y'⟩ := q
  rw [Q0_split]; ring

/-- the exact first-SWAP identity -/
lemma main_id (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    star (twoVec w) ⬝ᵥ (Q0 d S *ᵥ twoVec w) =
      ∑ f : Fin 2 → Fin d, ∑ g : Fin 2 → Fin d,
        ((if f = g then 1 else 0) + (if f = fun j => g (Equiv.swap 0 1 j) then 1 else 0)) / 2 *
          (star (Wf s₀ w U f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w U g)) := by
  rw [qf_split' (s₀ := s₀)]
  have hexp : ∀ p : (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d),
      twoVec w ((sp2 s₀).symm p) = ∑ f : Fin 2 → Fin d, (∏ j, U (p.1 j) (f j)) * Wf s₀ w U f p.2 := by
    intro p; obtain ⟨α, x'⟩ := p; exact twoVec_expand hU1 α x'
  simp only [hexp]
  have hb := bilin (fun f (p : (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d)) =>
      (∏ j, U (p.1 j) (f j)) * Wf s₀ w U f p.2)
    (fun p q => loc false p.1 q.1 * Q0 d {s // s ≠ s₀} p.2 q.2)
  beta_reduce at hb
  rw [hb]
  refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun g _ => ?_))
  rw [← ell_eq hU2 f g]
  have hG : star (Wf s₀ w U f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w U g) =
      ∑ x' : Fin 2 → {s // s ≠ s₀} → Fin d, ∑ y' : Fin 2 → {s // s ≠ s₀} → Fin d,
        star (Wf s₀ w U f x') * Q0 d {s // s ≠ s₀} x' y' * Wf s₀ w U g y' := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x' _ => Finset.sum_congr rfl (fun y' _ => ?_))
    ring
  rw [hG, Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [Finset.sum_mul]
  have h2 : ∀ x' : Fin 2 → {s // s ≠ s₀} → Fin d,
      ∑ q : (Fin 2 → Fin d) × (Fin 2 → {s // s ≠ s₀} → Fin d),
        star ((∏ j, U (α j) (f j)) * Wf s₀ w U f x') *
          (loc false α q.1 * Q0 d {s // s ≠ s₀} x' q.2) *
          ((∏ j, U (q.1 j) (g j)) * Wf s₀ w U g q.2) =
      ∑ β : Fin 2 → Fin d, ∑ y' : Fin 2 → {s // s ≠ s₀} → Fin d,
        (star (∏ j, U (α j) (f j)) * loc false α β * ∏ j, U (β j) (g j)) *
          (star (Wf s₀ w U f x') * Q0 d {s // s ≠ s₀} x' y' * Wf s₀ w U g y') := by
    intro x'
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun y' _ => ?_))
    rw [star_mul]; ring
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [Finset.mul_sum]

end decomp

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

section bound
variable (s₀ : S) (w : (S → Fin d) → ℂ)

noncomputable def Mw : Matrix (Fin d) ({s // s ≠ s₀} → Fin d) ℂ :=
  fun a y => w ((Equiv.funSplitAt s₀ (Fin d)).symm (a, y))

lemma Kw_psd : (Mw s₀ w * (Mw s₀ w)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _

noncomputable def Uw : Matrix (Fin d) (Fin d) ℂ := ((Kw_psd s₀ w).1.eigenvectorUnitary : _)

noncomputable def lam : Fin d → ℝ := (Kw_psd s₀ w).1.eigenvalues

variable {s₀ w}

lemma Uw_mul_star : Uw s₀ w * (Uw s₀ w)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp ((Kw_psd s₀ w).1.eigenvectorUnitary).2

lemma star_mul_Uw : (Uw s₀ w)ᴴ * Uw s₀ w = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp ((Kw_psd s₀ w).1.eigenvectorUnitary).2

lemma diag_eq : (Uw s₀ w)ᴴ * (Mw s₀ w * (Mw s₀ w)ᴴ) * Uw s₀ w =
    Matrix.diagonal (fun i => ((lam s₀ w i : ℝ) : ℂ)) := by
  have h := (Kw_psd s₀ w).1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  conv_lhs => rw [h]
  simp only [Uw, lam, ← Matrix.star_eq_conjTranspose]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp
    ((Kw_psd s₀ w).1.eigenvectorUnitary).2, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mem_unitaryGroup_iff'.mp ((Kw_psd s₀ w).1.eigenvectorUnitary).2, Matrix.mul_one]
  rfl

lemma lam_nonneg (i : Fin d) : 0 ≤ lam s₀ w i := (Kw_psd s₀ w).eigenvalues_nonneg i

lemma wi_eq (i : Fin d) (y : {s // s ≠ s₀} → Fin d) :
    wi s₀ w (Uw s₀ w) i y = ((Uw s₀ w)ᴴ * Mw s₀ w) i y := by
  simp [wi, Mw, Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma innerW (i j : Fin d) :
    ∑ y, star (wi s₀ w (Uw s₀ w) i y) * wi s₀ w (Uw s₀ w) j y =
      if i = j then ((lam s₀ w i : ℝ) : ℂ) else 0 := by
  have h := congrFun (congrFun (diag_eq (s₀ := s₀) (w := w)) j) i
  have e : ((Uw s₀ w)ᴴ * (Mw s₀ w * (Mw s₀ w)ᴴ) * Uw s₀ w) =
      ((Uw s₀ w)ᴴ * Mw s₀ w) * ((Uw s₀ w)ᴴ * Mw s₀ w)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_apply, Matrix.diagonal_apply] at h
  simp only [Matrix.conjTranspose_apply] at h
  simp only [wi_eq]
  rw [show (∑ y, star (((Uw s₀ w)ᴴ * Mw s₀ w) i y) * ((Uw s₀ w)ᴴ * Mw s₀ w) j y) =
      ∑ y, ((Uw s₀ w)ᴴ * Mw s₀ w) j y * star (((Uw s₀ w)ᴴ * Mw s₀ w) i y) from
    Finset.sum_congr rfl (fun y _ => mul_comm _ _), h]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg (Ne.symm hij), if_neg hij]



lemma sum_lam : ∑ i, lam s₀ w i = ∑ x, ‖w x‖ ^ 2 := by
  have h1 : ((∑ i, lam s₀ w i : ℝ) : ℂ) = (Mw s₀ w * (Mw s₀ w)ᴴ).trace := by
    have := congrArg Matrix.trace (diag_eq (s₀ := s₀) (w := w))
    rw [Matrix.trace_diagonal] at this
    push_cast
    rw [← this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Uw_mul_star, Matrix.one_mul]
  have h2 : (Mw s₀ w * (Mw s₀ w)ᴴ).trace = ((∑ x, ‖w x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Mw]
    rw [Complex.ofReal_sum, ← (Equiv.funSplitAt s₀ (Fin d)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  exact_mod_cast h1.trans h2

end bound

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def swf (f : Fin 2 → Fin d) : Fin 2 → Fin d := fun j => f (Equiv.swap 0 1 j)

lemma swf_swf (f : Fin 2 → Fin d) : swf (swf f) = f := by
  funext j; simp [swf]

def swE : (Fin 2 → Fin d) ≃ (Fin 2 → Fin d) := ⟨swf, swf, swf_swf, swf_swf⟩

lemma swf_const (f : Fin 2 → Fin d) (h : f 0 = f 1) : swf f = f := by
  funext j; fin_cases j <;> simp [swf, h]

lemma sum_pairs (F : (Fin 2 → Fin d) → ℝ) :
    ∑ f, F f = ∑ a : Fin d, ∑ b : Fin d, F ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => Fin d).symm.sum_comp, Fintype.sum_prod_type]
  rfl

section bound2
variable {s₀ : S} {w : (S → Fin d) → ℂ}

lemma innerWf (f g : Fin 2 → Fin d) :
    ∑ x', star (Wf s₀ w (Uw s₀ w) f x') * Wf s₀ w (Uw s₀ w) g x' =
      ∏ j, (if f j = g j then ((lam s₀ w (f j) : ℝ) : ℂ) else 0) := by
  simp only [Wf, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j y => star (wi s₀ w (Uw s₀ w) (f j) y) *
    wi s₀ w (Uw s₀ w) (g j) y)]
  exact Finset.prod_congr rfl (fun j _ => innerW (f j) (g j))

/-- the symmetrized vectors -/
noncomputable def Sv (s₀ : S) (w : (S → Fin d) → ℂ) (f : Fin 2 → Fin d) :
    (Fin 2 → {s // s ≠ s₀} → Fin d) → ℂ :=
  (1 / 2 : ℂ) • (Wf s₀ w (Uw s₀ w) f + Wf s₀ w (Uw s₀ w) (swf f))

lemma quad_Sv (f : Fin 2 → Fin d) (M : Matrix (Fin 2 → {s // s ≠ s₀} → Fin d)
    (Fin 2 → {s // s ≠ s₀} → Fin d) ℂ) :
    star (Sv s₀ w f) ⬝ᵥ (M *ᵥ Sv s₀ w f) =
      (1 / 4 : ℂ) * (star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (M *ᵥ Wf s₀ w (Uw s₀ w) f) +
        star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (M *ᵥ Wf s₀ w (Uw s₀ w) (swf f)) +
        star (Wf s₀ w (Uw s₀ w) (swf f)) ⬝ᵥ (M *ᵥ Wf s₀ w (Uw s₀ w) f) +
        star (Wf s₀ w (Uw s₀ w) (swf f)) ⬝ᵥ (M *ᵥ Wf s₀ w (Uw s₀ w) (swf f))) := by
  unfold Sv
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, star_add,
    Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_eq_mul]
  have : star (1 / 2 : ℂ) = 1 / 2 := by simp
  rw [this]; ring

end bound2

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

section bound3
variable {s₀ : S} {w : (S → Fin d) → ℂ}

lemma Wf_const (a : Fin d) : Wf s₀ w (Uw s₀ w) ![a, a] = twoVec (wi s₀ w (Uw s₀ w) a) := by
  funext x'
  simp only [Wf, twoVec]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  fin_cases j <;> rfl

lemma per_f_bound (f : Fin 2 → Fin d) :
    (star (Sv s₀ w f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Sv s₀ w f)).re ≤
      if f 0 = f 1 then
        (star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w (Uw s₀ w) f)).re
      else lam s₀ w (f 0) * lam s₀ w (f 1) / 2 := by
  by_cases h : f 0 = f 1
  · rw [if_pos h]
    have hs : Sv s₀ w f = Wf s₀ w (Uw s₀ w) f := by
      unfold Sv; rw [swf_const f h]
      funext x'; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [hs]
  · rw [if_neg h]
    have hb := (Q0_bounds (Sv s₀ w f)).2
    have hq := quad_Sv (s₀ := s₀) (w := w) f 1
    simp only [Matrix.one_mulVec] at hq
    rw [hq] at hb
    have e1 : star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ Wf s₀ w (Uw s₀ w) f =
        ∏ j, (if f j = f j then ((lam s₀ w (f j) : ℝ) : ℂ) else 0) := innerWf f f
    have e2 : star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ Wf s₀ w (Uw s₀ w) (swf f) =
        ∏ j, (if f j = swf f j then ((lam s₀ w (f j) : ℝ) : ℂ) else 0) := innerWf f (swf f)
    have e3 : star (Wf s₀ w (Uw s₀ w) (swf f)) ⬝ᵥ Wf s₀ w (Uw s₀ w) f =
        ∏ j, (if swf f j = f j then ((lam s₀ w (swf f j) : ℝ) : ℂ) else 0) := innerWf (swf f) f
    have e4 : star (Wf s₀ w (Uw s₀ w) (swf f)) ⬝ᵥ Wf s₀ w (Uw s₀ w) (swf f) =
        ∏ j, (if swf f j = swf f j then ((lam s₀ w (swf f j) : ℝ) : ℂ) else 0) :=
      innerWf (swf f) (swf f)
    rw [e1, e2, e3, e4] at hb
    simp only [Fin.prod_univ_two, swf, Equiv.swap_apply_left, Equiv.swap_apply_right,
      if_true, h, Ne.symm h, if_false, mul_zero, zero_mul, add_zero] at hb
    have : ((1 / 4 : ℂ) * (((lam s₀ w (f 0) : ℝ) : ℂ) * ((lam s₀ w (f 1) : ℝ) : ℂ) +
        ((lam s₀ w (f 1) : ℝ) : ℂ) * ((lam s₀ w (f 0) : ℝ) : ℂ))).re =
        lam s₀ w (f 0) * lam s₀ w (f 1) / 2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    linarith

end bound3

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

section bound4
variable {s₀ : S} {w : (S → Fin d) → ℂ}

noncomputable def Gq (s₀ : S) (w : (S → Fin d) → ℂ) (f g : Fin 2 → Fin d) : ℂ :=
  star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w (Uw s₀ w) g)

lemma Gq_def (f g : Fin 2 → Fin d) : Gq s₀ w f g =
    star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w (Uw s₀ w) g) := rfl

lemma step_bound :
    (star (twoVec w) ⬝ᵥ (Q0 d S *ᵥ twoVec w)).re ≤
      ∑ i, (star (twoVec (wi s₀ w (Uw s₀ w) i)) ⬝ᵥ
        (Q0 d {s // s ≠ s₀} *ᵥ twoVec (wi s₀ w (Uw s₀ w) i))).re +
      ((∑ i, lam s₀ w i) ^ 2 - ∑ i, lam s₀ w i ^ 2) / 2 := by
  rw [main_id (s₀ := s₀) (w := w) (U := Uw s₀ w) (Uw_mul_star (s₀ := s₀) (w := w))
    (star_mul_Uw (s₀ := s₀) (w := w))]
  simp only [← Gq_def]
  -- row sums
  have hrow : ∀ f : Fin 2 → Fin d, ∑ g : Fin 2 → Fin d,
      ((if f = g then 1 else 0) + (if f = fun j => g (Equiv.swap 0 1 j) then 1 else 0)) / 2 * Gq s₀ w f g
      = (Gq s₀ w f f + Gq s₀ w f (swf f)) / 2 := by
    intro f
    have hc : ∀ g : Fin 2 → Fin d, (f = fun j => g (Equiv.swap 0 1 j)) ↔ (g = swf f) := by
      intro g
      constructor
      · intro h; rw [h]; funext j; simp [swf]
      · intro h; rw [h]; funext j; simp [swf]
    simp only [hc, add_div, add_mul, Finset.sum_add_distrib, ite_div, ite_mul, zero_div, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  simp only [hrow]
  -- symmetrization
  have hsym : ∑ f : Fin 2 → Fin d, (Gq s₀ w f f + Gq s₀ w f (swf f)) / 2 =
      ∑ f : Fin 2 → Fin d, star (Sv s₀ w f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Sv s₀ w f) := by
    simp only [quad_Sv, ← Gq_def]
    have r1 : ∑ f : Fin 2 → Fin d, Gq s₀ w (swf f) f = ∑ f : Fin 2 → Fin d, Gq s₀ w f (swf f) :=
      Fintype.sum_equiv swE _ _ (fun f => by simp only [swE, Equiv.coe_fn_mk, swf_swf])
    have r2 : ∑ f : Fin 2 → Fin d, Gq s₀ w (swf f) (swf f) = ∑ f : Fin 2 → Fin d, Gq s₀ w f f :=
      Fintype.sum_equiv swE _ _ (fun f => rfl)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      r1, r2, ← Finset.sum_div, Finset.sum_add_distrib]
    ring
  rw [hsym, Complex.re_sum]
  -- per-f bound and summation
  calc ∑ f : Fin 2 → Fin d, (star (Sv s₀ w f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Sv s₀ w f)).re
      ≤ ∑ f : Fin 2 → Fin d, (if f 0 = f 1 then
          (star (Wf s₀ w (Uw s₀ w) f) ⬝ᵥ (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w (Uw s₀ w) f)).re
          else lam s₀ w (f 0) * lam s₀ w (f 1) / 2) :=
        Finset.sum_le_sum (fun f _ => per_f_bound f)
    _ = _ := by
        rw [sum_pairs]
        have hsplit : ∀ a b : Fin d, (if (![a, b] : Fin 2 → Fin d) 0 = ![a, b] 1 then
            (star (Wf s₀ w (Uw s₀ w) ![a, b]) ⬝ᵥ
              (Q0 d {s // s ≠ s₀} *ᵥ Wf s₀ w (Uw s₀ w) ![a, b])).re
            else lam s₀ w ((![a, b] : Fin 2 → Fin d) 0) * lam s₀ w ((![a, b] : Fin 2 → Fin d) 1) / 2) =
            (if a = b then (star (twoVec (wi s₀ w (Uw s₀ w) a)) ⬝ᵥ
              (Q0 d {s // s ≠ s₀} *ᵥ twoVec (wi s₀ w (Uw s₀ w) a))).re - lam s₀ w a * lam s₀ w a / 2
              else 0) + lam s₀ w a * lam s₀ w b / 2 := by
          intro a b
          show (if a = b then _ else lam s₀ w a * lam s₀ w b / 2) = _
          by_cases hab : a = b
          · subst hab; rw [if_pos rfl, if_pos rfl, Wf_const]; ring
          · rw [if_neg hab, if_neg hab, zero_add]
        refine (Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hsplit a b))).trans ?_
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [Finset.sum_sub_distrib]
        have h1 : ∑ a : Fin d, ∑ b : Fin d, lam s₀ w a * lam s₀ w b / 2 = (∑ i, lam s₀ w i) ^ 2 / 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_div]
        have h2 : ∑ a : Fin d, lam s₀ w a * lam s₀ w a / 2 = (∑ i, lam s₀ w i ^ 2) / 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          ring
        rw [h1, h2]
        ring

end bound4

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ}

/-- value of the quadratic form of `|w⟩⟨w|` at a vector `P` -/
lemma val_eq {X : Type} [Fintype X] (w P : X → ℂ) :
    (star P ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ P)).re = ‖∑ y, star (w y) * P y‖ ^ 2 := by
  have h : star P ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ P) =
      star (∑ y, star (w y) * P y) * (∑ y, star (w y) * P y) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul,
      star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  rw [h, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re _

/-- Cauchy–Schwarz -/
lemma cs {X : Type} [Fintype X] (a b : X → ℂ) :
    ‖∑ y, star (a y) * b y‖ ^ 2 ≤ (∑ y, ‖a y‖ ^ 2) * (∑ y, ‖b y‖ ^ 2) := by
  have h1 : ‖∑ y, star (a y) * b y‖ ≤ ∑ y, ‖a y‖ * ‖b y‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖a y‖) (fun y => ‖b y‖)
  have h0 : 0 ≤ ‖∑ y, star (a y) * b y‖ := norm_nonneg _
  calc ‖∑ y, star (a y) * b y‖ ^ 2 ≤ (∑ y, ‖a y‖ * ‖b y‖) ^ 2 := by gcongr
    _ ≤ _ := h2

variable {S : Type} [Fintype S] [DecidableEq S]

lemma prodVec_norm (π : S → Fin d → ℂ) (hπ : ∀ i, IsUnitVec (π i)) :
    ∑ y, ‖prodVec π y‖ ^ 2 = 1 := by
  simp only [prodVec, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i a => ‖π i a‖ ^ 2)]
  exact Finset.prod_eq_one (fun i _ => hπ i)


lemma val_le (w : (S → Fin d) → ℂ) (π : S → Fin d → ℂ) (hπ : ∀ i, IsUnitVec (π i)) :
    (star (prodVec π) ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ prodVec π)).re ≤ ∑ x, ‖w x‖ ^ 2 := by
  rw [val_eq]
  have := cs w (prodVec π)
  rw [prodVec_norm π hπ, mul_one] at this
  exact this

lemma fprod_bdd (w : (S → Fin d) → ℂ) :
    BddAbove {r : ℝ | ∃ π : S → Fin d → ℂ, (∀ i, IsUnitVec (π i)) ∧
      r = (star (prodVec π) ⬝ᵥ (Matrix.vecMulVec w (star w) *ᵥ prodVec π)).re} := by
  refine ⟨∑ x, ‖w x‖ ^ 2, ?_⟩
  rintro r ⟨π, hπ, rfl⟩
  exact val_le w π hπ

lemma fprod_nonneg (w : (S → Fin d) → ℂ) : 0 ≤ fprod (Matrix.vecMulVec w (star w)) := by
  unfold fprod
  apply Real.sSup_nonneg
  rintro r ⟨π, hπ, rfl⟩
  rw [val_eq]; positivity

lemma fprod_le_norm (w : (S → Fin d) → ℂ) :
    fprod (Matrix.vecMulVec w (star w)) ≤ ∑ x, ‖w x‖ ^ 2 := by
  unfold fprod
  apply Real.sSup_le
  · rintro r ⟨π, hπ, rfl⟩
    exact val_le w π hπ
  · positivity

lemma le_fprod (w : (S → Fin d) → ℂ) (π : S → Fin d → ℂ) (hπ : ∀ i, IsUnitVec (π i)) :
    ‖∑ y, star (w y) * prodVec π y‖ ^ 2 ≤ fprod (Matrix.vecMulVec w (star w)) := by
  unfold fprod
  refine le_csSup (fprod_bdd w) ⟨π, hπ, ?_⟩
  rw [val_eq]

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ}

/-- the elementary inequality behind the induction step -/
lemma elem (lam x : Fin d → ℝ) (ω : ℝ) (hl : ∀ i, 0 ≤ lam i) (hx0 : ∀ i, 0 ≤ x i)
    (hxl : ∀ i, x i ≤ lam i) (hxw : ∀ i, x i ≤ ω) :
    ∑ i, lam i ^ 2 + 2 * ∑ i, x i ^ 2 ≤ (∑ i, lam i) ^ 2 + 2 * ω ^ 2 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp; positivity
  obtain ⟨i₁, -, hmax⟩ := Finset.exists_max_image Finset.univ lam
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
  set t := ∑ i, lam i with ht
  have hω0 : 0 ≤ ω := (hx0 i₁).trans (hxw i₁)
  have hsq_le : ∀ (s : Finset (Fin d)) (a : Fin d → ℝ), (∀ i, 0 ≤ a i) →
      ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
    intro s a ha
    rw [sq (∑ i ∈ s, a i), Finset.sum_mul]
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => ha j) hi) (ha i)
  have hl1t : lam i₁ ≤ t := Finset.single_le_sum (fun j _ => hl j) (Finset.mem_univ i₁)
  by_cases hbig : t / 2 ≤ lam i₁
  · have e1 : ∑ i, lam i ^ 2 = lam i₁ ^ 2 + ∑ i ∈ Finset.univ.erase i₁, lam i ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
    have e2 : ∑ i, x i ^ 2 = x i₁ ^ 2 + ∑ i ∈ Finset.univ.erase i₁, x i ^ 2 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
    have e3 : t = lam i₁ + ∑ i ∈ Finset.univ.erase i₁, lam i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₁)).symm
    have h1 := hsq_le (Finset.univ.erase i₁) lam hl
    have h2 : ∑ i ∈ Finset.univ.erase i₁, x i ^ 2 ≤ ∑ i ∈ Finset.univ.erase i₁, lam i ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (hx0 i) (hxl i) 2)
    have h3 : x i₁ ^ 2 ≤ ω ^ 2 := pow_le_pow_left₀ (hx0 i₁) (hxw i₁) 2
    set r := ∑ i ∈ Finset.univ.erase i₁, lam i
    have hr : r = t - lam i₁ := by linarith
    rw [hr] at h1
    rw [e1, e2]
    nlinarith
  · push_neg at hbig
    have h1 : ∑ i, lam i ^ 2 ≤ lam i₁ * t := by
      rw [ht, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [sq]; exact mul_le_mul_of_nonneg_right (hmax i (Finset.mem_univ i)) (hl i)
    have h2 : ∑ i, x i ^ 2 ≤ ω * t := by
      rw [ht, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [sq]
      calc x i * x i ≤ ω * x i := mul_le_mul_of_nonneg_right (hxw i) (hx0 i)
        _ ≤ ω * lam i := mul_le_mul_of_nonneg_left (hxl i) hω0
    have ht0 : 0 ≤ t := Finset.sum_nonneg (fun i _ => hl i)
    nlinarith [sq_nonneg (t - 2 * ω)]

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ} {S : Type} [Fintype S] [DecidableEq S]

lemma norm_wi (s₀ : S) (w : (S → Fin d) → ℂ) (i : Fin d) :
    ∑ y, ‖wi s₀ w (Uw s₀ w) i y‖ ^ 2 = lam s₀ w i := by
  have h := innerW (s₀ := s₀) (w := w) i i
  rw [if_pos rfl] at h
  have h2 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2] at h
  exact_mod_cast h

/-- branch-overlap constraint -/
lemma branch_overlap (s₀ : S) (w : (S → Fin d) → ℂ) (i : Fin d) :
    fprod (Matrix.vecMulVec (wi s₀ w (Uw s₀ w) i) (star (wi s₀ w (Uw s₀ w) i))) ≤
      fprod (Matrix.vecMulVec w (star w)) := by
  conv_lhs => unfold fprod
  apply Real.sSup_le _ (fprod_nonneg w)
  rintro r ⟨π', hπ', rfl⟩
  rw [val_eq]
  -- the extended product state
  let π : S → Fin d → ℂ := fun s => if h : s = s₀ then (fun a => Uw s₀ w a i) else π' ⟨s, h⟩
  have hπ : ∀ s, IsUnitVec (π s) := by
    intro s
    by_cases h : s = s₀
    · have hU := congrFun (congrFun (star_mul_Uw (s₀ := s₀) (w := w)) i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, if_true] at hU
      have : ∑ a, ‖Uw s₀ w a i‖ ^ 2 = 1 := by
        have h2 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          intro z
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [h2] at hU
        exact_mod_cast hU
      unfold IsUnitVec; simp only [π, dif_pos h]; exact this
    · unfold IsUnitVec; simp only [π, dif_neg h]; exact hπ' ⟨s, h⟩
  have key : ∑ y, star (w y) * prodVec π y =
      ∑ y, star (wi s₀ w (Uw s₀ w) i y) * prodVec π' y := by
    rw [← (Equiv.funSplitAt s₀ (Fin d)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [wi, star_sum, star_mul, star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun a _ => ?_))
    have hp : prodVec π ((Equiv.funSplitAt s₀ (Fin d)).symm (a, y)) =
        Uw s₀ w a i * prodVec π' y := by
      unfold prodVec
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ s₀]
      congr 1
      · simp [π, Equiv.funSplitAt, Equiv.piSplitAt]
      · refine Finset.prod_congr rfl (fun s _ => ?_)
        simp [π, Equiv.funSplitAt, Equiv.piSplitAt, s.2]
    rw [hp]; ring
  rw [← key]
  exact le_fprod w π hπ

/-- `Z(w) ≤ ‖w‖⁴` -/
lemma Z_le (w : (S → Fin d) → ℂ) :
    (star (twoVec w) ⬝ᵥ (Q0 d S *ᵥ twoVec w)).re ≤ (∑ x, ‖w x‖ ^ 2) ^ 2 := by
  refine (Q0_bounds (twoVec w)).2.trans (le_of_eq ?_)
  have h2 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [dotProduct, Pi.star_apply, twoVec, star_prod, ← Finset.prod_mul_distrib, h2]
  rw [← Fintype.prod_sum (fun (_ : Fin 2) (z : S → Fin d) => ((‖w z‖ ^ 2 : ℝ) : ℂ))]
  rw [Fin.prod_univ_two, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

end E40

namespace E40
open TolProdTest LQ

variable {d : ℕ}

theorem main_ineq (k : ℕ) : ∀ (S : Type) [Fintype S] [DecidableEq S], Fintype.card S = k →
    ∀ w : (S → Fin d) → ℂ,
      3 * zk (Matrix.vecMulVec w (star w)) 2 ≤
        2 * (∑ x, ‖w x‖ ^ 2) ^ 2 + fprod (Matrix.vecMulVec w (star w)) ^ 2 := by
  induction k with
  | zero =>
    intro S _ _ hS w
    haveI : IsEmpty S := Fintype.card_eq_zero_iff.mp hS
    rw [zk_eq]
    have hZ := Z_le w
    -- the overlap with the empty product state is the full norm
    have hF : ∑ x, ‖w x‖ ^ 2 ≤ fprod (Matrix.vecMulVec w (star w)) := by
      have h := le_fprod w (fun s => isEmptyElim s) (fun s => isEmptyElim s)
      have hp : ∀ y : S → Fin d, prodVec (fun s : S => (isEmptyElim s : Fin d → ℂ)) y = 1 := by
        intro y; unfold prodVec; exact Finset.prod_of_isEmpty _
      simp only [hp, mul_one] at h
      haveI : Unique (S → Fin d) := Pi.uniqueOfIsEmpty _
      rw [Fintype.sum_unique, norm_star] at h
      rw [Fintype.sum_unique]
      exact h
    have ht0 : 0 ≤ ∑ x, ‖w x‖ ^ 2 := by positivity
    nlinarith
  | succ k ih =>
    intro S _ _ hS w
    have hne : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨s₀⟩ := hne
    have hcard : Fintype.card {s // s ≠ s₀} = k := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hS]; rfl
    have IH := ih {s // s ≠ s₀} hcard
    -- branch data
    have hZ' : ∀ i, 3 * (star (twoVec (wi s₀ w (Uw s₀ w) i)) ⬝ᵥ
        (Q0 d {s // s ≠ s₀} *ᵥ twoVec (wi s₀ w (Uw s₀ w) i))).re ≤
        2 * lam s₀ w i ^ 2 +
          fprod (Matrix.vecMulVec (wi s₀ w (Uw s₀ w) i) (star (wi s₀ w (Uw s₀ w) i))) ^ 2 := by
      intro i
      have := IH (wi s₀ w (Uw s₀ w) i)
      rw [zk_eq, norm_wi] at this
      exact this
    have hstep := step_bound (s₀ := s₀) (w := w)
    have helem := elem (lam s₀ w)
      (fun i => fprod (Matrix.vecMulVec (wi s₀ w (Uw s₀ w) i) (star (wi s₀ w (Uw s₀ w) i))))
      (fprod (Matrix.vecMulVec w (star w))) (lam_nonneg (s₀ := s₀) (w := w))
      (fun i => fprod_nonneg _)
      (fun i => (fprod_le_norm _).trans (le_of_eq (norm_wi s₀ w i)))
      (fun i => branch_overlap s₀ w i)
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hZ' i)
    rw [← Finset.mul_sum] at hsum
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [zk_eq, ← sum_lam (s₀ := s₀) (w := w)]
    nlinarith

end E40

open TolProdTest in
theorem solution {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (hd : 2 ≤ d)
    (v : (S → Fin d) → ℂ) (hv : IsUnitVec v) :
    (1 - fprod (Matrix.vecMulVec v (star v)) ^ 2) / 3 ≤ 1 - zk (Matrix.vecMulVec v (star v)) 2 := by
  have h := E40.main_ineq (Fintype.card S) S rfl v
  unfold IsUnitVec at hv
  rw [hv] at h
  linarith
