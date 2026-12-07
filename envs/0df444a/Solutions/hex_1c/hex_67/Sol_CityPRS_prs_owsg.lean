-- Prove2me | solution 1 for CityPRS.prs_owsg
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:31:41.576079+00:00
-- url     : https://prove2.me/submissions/aea686c9-9571-4d63-bdb8-031827a5ea3a

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS

open scoped BigOperators Matrix ComplexOrder

namespace CityPRS

lemma permOp_mul' (t d : ℕ) (σ τ : Equiv.Perm (Fin t)) :
    permOp t d σ * permOp t d τ = permOp t d (τ * σ) := by
  ext x z
  simp only [permOp, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (z ∘ τ)]
  · rw [if_pos rfl]; rfl
  · intro b _ hb; simp [hb]
  · simp

lemma permOp_conjTranspose' (t d : ℕ) (σ : Equiv.Perm (Fin t)) :
    (permOp t d σ)ᴴ = permOp t d σ⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permOp]
  have : (y = x ∘ σ) ↔ (x = y ∘ ⇑σ⁻¹) := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  by_cases h : y = x ∘ σ
  · rw [if_pos h, if_pos (this.mp h)]; simp
  · rw [if_neg h, if_neg ((not_congr this).mp h)]; simp

lemma symProj_conjTranspose' (t d : ℕ) : (symProj t d)ᴴ = symProj t d := by
  unfold symProj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [permOp_conjTranspose']
  congr 1
  · simp
  · exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun _ => rfl)

lemma symProj_mul_self' (t d : ℕ) : symProj t d * symProj t d = symProj t d := by
  unfold symProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  simp only [Finset.mul_sum, permOp_mul']
  have h : ∀ σ : Equiv.Perm (Fin t), ∑ τ : Equiv.Perm (Fin t), permOp t d (τ * σ)
      = ∑ ρ : Equiv.Perm (Fin t), permOp t d ρ := fun σ =>
    Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun _ => rfl)
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  field_simp

/-- multiset of values -/
def msetOf {t d : ℕ} (x : Fin t → Fin d) : Sym (Fin d) t :=
  ⟨Finset.univ.val.map x, by simp⟩

lemma msetOf_comp {t d : ℕ} (x : Fin t → Fin d) (e : Equiv.Perm (Fin t)) :
    msetOf (x ∘ e) = msetOf x := by
  apply Subtype.ext
  simp only [msetOf]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma msetOf_eq_iff {t d : ℕ} (x y : Fin t → Fin d) :
    msetOf x = msetOf y → ∃ e : Equiv.Perm (Fin t), x = y ∘ e := by
  intro h
  have hc : ∀ c, Fintype.card {a // x a = c} = Fintype.card {a // y a = c} := by
    intro c
    have := congrArg (fun s : Sym (Fin d) t => Multiset.count c s.val) h
    simp only [msetOf, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [Finset.card, Finset.filter_val]
    convert this using 3 <;> simp [eq_comm]
  refine ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)), ?_⟩
  funext a
  exact (Equiv.ofFiberEquiv_map _ a).symm

lemma msetOf_surj {t d : ℕ} : Function.Surjective (msetOf (t := t) (d := d)) := by
  rintro ⟨s, hs⟩
  induction s using Quotient.inductionOn with
  | h l =>
    have hl : l.length = t := by simpa using hs
    refine ⟨fun i => l.get (Fin.cast hl.symm i), ?_⟩
    apply Subtype.ext
    simp only [msetOf, Fin.univ_val_map]
    have : (List.ofFn fun i => l.get (Fin.cast hl.symm i)) = l := by
      subst hl; simp
    rw [this]; rfl

lemma card_orbits (t d : ℕ) :
    letI := (arrowAction : MulAction (Equiv.Perm (Fin t)) (Fin t → Fin d))
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin t)) (Fin t → Fin d)) =
      (d + t - 1).choose t := by
  let _ := (arrowAction : MulAction (Equiv.Perm (Fin t)) (Fin t → Fin d))
  have : Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin t)) (Fin t → Fin d)) =
      Nat.card (Sym (Fin d) t) := by
    apply Nat.card_congr
    refine Equiv.ofBijective (Quotient.lift msetOf ?_) ⟨?_, ?_⟩
    · rintro a b ⟨g, rfl⟩
      exact msetOf_comp b _
    · intro p q
      induction p using Quotient.inductionOn with | h x => ?_
      induction q using Quotient.inductionOn with | h y => ?_
      intro hxy
      obtain ⟨e, he⟩ := msetOf_eq_iff x y hxy
      apply Quotient.sound
      refine ⟨e⁻¹, ?_⟩
      rw [he]; rfl
    · intro s
      obtain ⟨x, rfl⟩ := msetOf_surj s
      exact ⟨Quotient.mk _ x, rfl⟩
  rw [this, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]


lemma sum_fix (t d : ℕ) : ∑ σ : Equiv.Perm (Fin t),
    (Finset.univ.filter (fun x : Fin t → Fin d => x = x ∘ σ)).card =
      (d + t - 1).choose t * t.factorial := by
  classical
  let _ := (arrowAction : MulAction (Equiv.Perm (Fin t)) (Fin t → Fin d))
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin t)) (Fin t → Fin d)
  rw [← Nat.card_eq_fintype_card (α := MulAction.orbitRel.Quotient _ _), card_orbits,
    Fintype.card_perm, Fintype.card_fin] at hB
  rw [← hB]
  apply Fintype.sum_congr; intro σ
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight ?_
  intro x
  rw [MulAction.mem_fixedBy]
  change x = x ∘ σ ↔ x ∘ ⇑σ⁻¹ = x
  constructor
  · intro h; funext i
    have := congrFun h (σ⁻¹ i); simp at this; simpa using this
  · intro h; funext i
    have := congrFun h (σ i); simpa using this

lemma trace_permOp (t d : ℕ) (σ : Equiv.Perm (Fin t)) :
    (permOp t d σ).trace = ((Finset.univ.filter (fun x : Fin t → Fin d => x = x ∘ σ)).card : ℂ) := by
  simp [Matrix.trace, permOp]

lemma trace_symProj (t d : ℕ) : (symProj t d).trace = ((d + t - 1).choose t : ℂ) := by
  unfold symProj
  rw [Matrix.trace_smul, Matrix.trace_sum]
  simp only [trace_permOp]
  rw [← Nat.cast_sum, sum_fix, smul_eq_mul, Nat.cast_mul]
  have : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  field_simp

lemma symProj_posSemidef (t d : ℕ) : (symProj t d).PosSemidef := by
  have h : symProj t d = (symProj t d)ᴴ * symProj t d := by
    rw [symProj_conjTranspose', symProj_mul_self']
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma choose_ne_zero' (t d : ℕ) (hd : 0 < d) : (((d + t - 1).choose t : ℕ) : ℂ) ≠ 0 := by
  have : 0 < (d + t - 1).choose t := Nat.choose_pos (by omega)
  exact_mod_cast this.ne'

lemma haar_psd (t d : ℕ) : (haar t d).PosSemidef := by
  unfold haar
  apply (symProj_posSemidef t d).smul
  apply inv_nonneg.mpr
  exact_mod_cast Nat.zero_le _

lemma haar_trace (t d : ℕ) (hd : 0 < d) : (haar t d).trace = 1 := by
  unfold haar
  rw [Matrix.trace_smul, trace_symProj, smul_eq_mul]
  exact inv_mul_cancel₀ (choose_ne_zero' t d hd)

lemma init_eq_imp_fix {t d : ℕ} (σ : Equiv.Perm (Fin (t + 1))) (x : Fin (t + 1) → Fin d)
    (h : Fin.init x = Fin.init (x ∘ σ)) : x = x ∘ σ := by
  have hs : ∑ i, ((x (σ i) : ℕ)) = ∑ i, (x i : ℕ) :=
    Equiv.sum_comp σ (fun i => (x i : ℕ))
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun i => (x i : ℕ))] at hs
  have hi : ∀ i : Fin t, x (Fin.castSucc i) = x (σ (Fin.castSucc i)) := fun i => congrFun h i
  have hsum : ∑ i : Fin t, ((x (σ (Fin.castSucc i)) : ℕ)) = ∑ i : Fin t, (x (Fin.castSucc i) : ℕ) :=
    Finset.sum_congr rfl (fun i _ => by rw [hi i])
  rw [hsum] at hs
  have hl : x (σ (Fin.last t)) = x (Fin.last t) := Fin.ext (by omega)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hl.symm
  · exact hi j

lemma trace_onLast_permOp {t d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) (σ : Equiv.Perm (Fin (t + 1))) :
    (onLast (t := t) P * permOp (t + 1) d σ).trace =
      ∑ x : Fin (t + 1) → Fin d, if x = x ∘ σ then P (x (Fin.last t)) (x (Fin.last t)) else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, onLast, permOp, mul_ite, mul_one,
    mul_zero]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (x ∘ σ)]
  · rw [if_pos rfl]
    by_cases h : x = x ∘ σ
    · rw [if_pos h, ← h, if_pos rfl, one_mul]
    · rw [if_neg h]
      have : ¬ Fin.init x = Fin.init (x ∘ σ) := fun h' => h (init_eq_imp_fix σ x h')
      rw [if_neg this, zero_mul]
  · intro b _ hb; rw [if_neg hb]
  · simp

/-- swap relabelling -/
def relab {t d : ℕ} (a b : Fin d) : (Fin t → Fin d) ≃ (Fin t → Fin d) where
  toFun x := Equiv.swap a b ∘ x
  invFun x := Equiv.swap a b ∘ x
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

lemma count_const {t d : ℕ} (σ : Equiv.Perm (Fin (t + 1))) (a b : Fin d) :
    (∑ x : Fin (t + 1) → Fin d, if x = x ∘ σ ∧ x (Fin.last t) = a then (1 : ℂ) else 0) =
    ∑ x : Fin (t + 1) → Fin d, if x = x ∘ σ ∧ x (Fin.last t) = b then (1 : ℂ) else 0 := by
  apply Fintype.sum_equiv (relab a b)
  intro x
  have h1 : (relab a b x = relab a b x ∘ σ) ↔ x = x ∘ σ := by
    simp only [relab, Equiv.coe_fn_mk]
    constructor
    · intro h; funext i; have := congrFun h i; simpa using this
    · intro h; funext i; exact congrArg (Equiv.swap a b) (congrFun h i)
  have h2 : (relab a b x (Fin.last t) = b) ↔ x (Fin.last t) = a := by
    simp only [relab, Equiv.coe_fn_mk, Function.comp_apply]
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  simp only [h1, h2]

lemma trace_onLast_permOp' {t d : ℕ} (hd : 0 < d) (P : Matrix (Fin d) (Fin d) ℂ)
    (σ : Equiv.Perm (Fin (t + 1))) :
    (onLast (t := t) P * permOp (t + 1) d σ).trace * d = P.trace * (permOp (t + 1) d σ).trace := by
  set a0 : Fin d := ⟨0, hd⟩
  set N := ∑ x : Fin (t + 1) → Fin d, if x = x ∘ σ ∧ x (Fin.last t) = a0 then (1 : ℂ) else 0
  have hN : ∀ a, (∑ x : Fin (t + 1) → Fin d, if x = x ∘ σ ∧ x (Fin.last t) = a then (1 : ℂ) else 0)
      = N := fun a => count_const σ a a0
  have e1 : (onLast (t := t) P * permOp (t + 1) d σ).trace = P.trace * N := by
    rw [trace_onLast_permOp, Matrix.trace, Finset.sum_mul]
    have : ∀ a : Fin d, Matrix.diag P a * N = ∑ x : Fin (t + 1) → Fin d,
        Matrix.diag P a * (if x = x ∘ σ ∧ x (Fin.last t) = a then (1 : ℂ) else 0) := by
      intro a; rw [← hN a, Finset.mul_sum]
    simp_rw [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : x = x ∘ σ
    · rw [if_pos h]
      have hh : ∀ a, (x = x ∘ σ ∧ x (Fin.last t) = a) ↔ x (Fin.last t) = a := fun a => and_iff_right h
      simp only [hh, mul_ite, mul_one, mul_zero, Matrix.diag]
      rw [Finset.sum_ite_eq]; simp
    · simp only [h, false_and, if_false, mul_zero, Finset.sum_const_zero]
  have e2 : (permOp (t + 1) d σ).trace = d * N := by
    simp only [Matrix.trace, Matrix.diag, permOp]
    have : ∀ x : Fin (t + 1) → Fin d, (if x = x ∘ σ then (1 : ℂ) else 0) =
        ∑ a : Fin d, if x = x ∘ σ ∧ x (Fin.last t) = a then (1 : ℂ) else 0 := by
      intro x
      by_cases h : x = x ∘ σ
      · rw [if_pos h]
        have hh : ∀ a, (x = x ∘ σ ∧ x (Fin.last t) = a) ↔ x (Fin.last t) = a :=
          fun a => and_iff_right h
        simp only [hh]
        rw [Finset.sum_ite_eq]; simp
      · simp only [h, false_and, if_false, Finset.sum_const_zero]
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [hN]
    simp
  rw [e1, e2]; ring

lemma trace_onLast_haar_mul {t d : ℕ} (hd : 0 < d) (P : Matrix (Fin d) (Fin d) ℂ) :
    (onLast (t := t) P * haar (t + 1) d).trace * d = P.trace * (haar (t + 1) d).trace := by
  unfold haar symProj
  simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  rw [mul_assoc, mul_assoc, Finset.sum_mul]
  simp_rw [trace_onLast_permOp' hd]
  rw [← Finset.mul_sum]
  ring

lemma haar_marginal' (t d : ℕ) (hd : 0 < d) (P : Matrix (Fin d) (Fin d) ℂ) :
    (onLast (t := t) P * haar (t + 1) d).trace = P.trace / d := by
  have h := trace_onLast_haar_mul (t := t) hd P
  rw [haar_trace (t + 1) d hd, mul_one] at h
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← h]; field_simp

/-- split off the last copy -/
def splitE (t d : ℕ) : (Fin (t + 1) → Fin d) ≃ (Fin t → Fin d) × Fin d where
  toFun x := (Fin.init x, x (Fin.last t))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by simp

lemma sum_split {t d : ℕ} (f : (Fin (t + 1) → Fin d) → ℂ) :
    ∑ x, f x = ∑ u : Fin t → Fin d, ∑ a : Fin d, f (Fin.snoc u a) := by
  rw [← (splitE t d).symm.sum_comp, Fintype.sum_prod_type]; rfl

/-- `A ⊗ B` on `t + 1` copies -/
def kr {t d : ℕ} (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (t + 1) → Fin d) (Fin (t + 1) → Fin d) ℂ :=
  fun x y => A (Fin.init x) (Fin.init y) * B (x (Fin.last t)) (y (Fin.last t))

lemma kr_eq {t d : ℕ} (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) :
    kr A B = (Matrix.kronecker A B).submatrix (splitE t d) (splitE t d) := by
  ext x y; simp [kr, splitE, Matrix.kroneckerMap_apply]

lemma kr_psd {t d : ℕ} {A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ} {B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (kr A B).PosSemidef := by
  rw [kr_eq]; exact (hA.kronecker hB).submatrix _

lemma kr_sum_left {t d : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (B : Matrix (Fin d) (Fin d) ℂ) : kr (∑ i ∈ s, A i) B = ∑ i ∈ s, kr (A i) B := by
  ext x y; simp [kr, Matrix.sum_apply, Finset.sum_mul]

lemma kr_sub_left {t d : ℕ} (A A' : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (B : Matrix (Fin d) (Fin d) ℂ) : kr (A - A') B = kr A B - kr A' B := by
  ext x y; simp [kr, sub_mul]

lemma kr_sub_right {t d : ℕ} (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (B C : Matrix (Fin d) (Fin d) ℂ) : kr A (B - C) = kr A B - kr A C := by
  ext x y; simp [kr, mul_sub]

lemma kr_one_one {t d : ℕ} : kr (1 : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) 1 = 1 := by
  ext x y
  simp only [kr, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    have : ¬ (Fin.init x = Fin.init y ∧ x (Fin.last t) = y (Fin.last t)) := by
      rintro ⟨h1, h2⟩
      apply h
      have := (splitE t d).injective (a₁ := x) (a₂ := y) (by simp [splitE, h1, h2])
      exact this
    by_cases h1 : Fin.init x = Fin.init y
    · rw [if_pos h1, if_neg (fun h2 => this ⟨h1, h2⟩)]; simp
    · rw [if_neg h1]; simp

lemma onLast_eq {t d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) : onLast (t := t) P = kr 1 P := by
  ext x y; simp [onLast, kr, Matrix.one_apply]

lemma invTest_eq {K : Type} [Fintype K] {d t : ℕ} (G : StateGen K d)
    (M : K → Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) :
    invTest G M = ∑ k', kr (M k') (Matrix.vecMulVec (G.φ k') (star (G.φ k'))) := by
  ext x y; simp [invTest, kr, Matrix.sum_apply, Matrix.vecMulVec_apply]

lemma tens_succ {t d : ℕ} (φ : Fin d → ℂ) (x : Fin (t + 1) → Fin d) :
    tens (t := t + 1) φ x = tens (t := t) φ (Fin.init x) * φ (x (Fin.last t)) := by
  simp only [tens]; rw [Fin.prod_univ_castSucc]; rfl

lemma ip_tens_kr {t d : ℕ} (φ : Fin d → ℂ) (A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    ip (tens (t := t + 1) φ) (kr A B *ᵥ tens φ) =
      ip (tens (t := t) φ) (A *ᵥ tens φ) * ip φ (B *ᵥ φ) := by
  simp only [ip, Matrix.mulVec, dotProduct, tens_succ, kr]
  rw [sum_split]
  simp only [Fin.init_snoc, Fin.snoc_last]
  simp_rw [sum_split (fun x => _ * _), Fin.init_snoc, Fin.snoc_last]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro a _
  rw [star_mul', mul_mul_mul_comm, Finset.sum_mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro b _
  ring

lemma ip_sum_mulVec {ι n : Type*} [Fintype n] (s : Finset ι) (u : n → ℂ)
    (A : ι → Matrix n n ℂ) : ip u ((∑ i ∈ s, A i) *ᵥ u) = ∑ i ∈ s, ip u (A i *ᵥ u) := by
  rw [Matrix.sum_mulVec]
  simp only [ip, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma ip_vecMulVec {d : ℕ} (φ ψ : Fin d → ℂ) :
    ip ψ (Matrix.vecMulVec φ (star φ) *ᵥ ψ) = (Complex.normSq (ip φ ψ) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [ip, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, map_sum,
    map_mul, Complex.star_def, Complex.conj_conj]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  ring

lemma ip_comm_mul {d : ℕ} (φ : Fin d → ℂ) : ∑ a, φ a * star (φ a) = ip φ φ := by
  simp only [ip]; apply Finset.sum_congr rfl; intro a _; ring

lemma trace_vecMulVec {d : ℕ} (φ : Fin d → ℂ) (hφ : IsUnitVec φ) :
    (Matrix.vecMulVec φ (star φ)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [ip_comm_mul]; exact hφ

lemma proj_psd {d : ℕ} (φ : Fin d → ℂ) (hφ : IsUnitVec φ) :
    (1 - Matrix.vecMulVec φ (star φ)).PosSemidef := by
  set Q := 1 - Matrix.vecMulVec φ (star φ)
  have hH : Qᴴ = Q := by
    simp [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_vecMulVec]
  have hdot : star φ ⬝ᵥ φ = 1 := by
    simpa [ip, IsUnitVec, dotProduct] using hφ
  have hI : Q * Q = Q := by
    simp only [Q, sub_mul, mul_sub, one_mul, mul_one, Matrix.vecMulVec_mul_vecMulVec, hdot,
      one_smul]
    abel
  have : Q = Qᴴ * Q := by rw [hH, hI]
  rw [this]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma trace_mul_haar_nonneg {t d : ℕ} {A : Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ}
    (hA : A.PosSemidef) : 0 ≤ (A * haar t d).trace := by
  have hS : symProj t d = (symProj t d)ᴴ * symProj t d := by
    rw [symProj_conjTranspose', symProj_mul_self']
  unfold haar
  rw [Matrix.mul_smul, Matrix.trace_smul, hS, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  rw [smul_eq_mul]
  apply mul_nonneg
  · apply inv_nonneg.mpr; exact_mod_cast Nat.zero_le _
  · have := (hA.mul_mul_conjTranspose_same (symProj t d)).trace_nonneg
    exact this

lemma one_sub_povm_psd {K : Type} [Fintype K] {n : Type*} [Fintype n] [DecidableEq n]
    (M : K → Matrix n n ℂ) (hM : IsPOVM M) (k : K) : (1 - M k).PosSemidef := by
  classical
  rw [← hM.2, ← Finset.sum_erase_eq_sub (Finset.mem_univ k)]
  exact Matrix.posSemidef_sum _ (fun i _ => hM.1 i)

theorem prs_owsg' {K : Type} [Fintype K] {d t : ℕ} (hd : 0 < d) (G : StateGen K d)
    (hG : G.IsValid) (M : K → Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) (hM : IsPOVM M) :
    IsEffect (invTest G M) ∧
      owsgAdv G t M ≤ prsAdv G (t + 1) (invTest G M) + (Fintype.card K : ℝ) / d := by
  have hPSD : (invTest G M).PosSemidef := by
    rw [invTest_eq]
    exact Matrix.posSemidef_sum _
      (fun k _ => kr_psd (hM.1 k) (Matrix.posSemidef_vecMulVec_self_star _))
  have hOne : 1 - invTest G M =
      ∑ k', kr (M k') (1 - Matrix.vecMulVec (G.φ k') (star (G.φ k'))) := by
    rw [invTest_eq]
    simp only [kr_sub_right, Finset.sum_sub_distrib]
    rw [← kr_sum_left, hM.2, kr_one_one]
  refine ⟨⟨hPSD, ?_⟩, ?_⟩
  · rw [hOne]; exact Matrix.posSemidef_sum _ (fun k _ => kr_psd (hM.1 k) (proj_psd _ (hG k)))
  set R := avg (fun k => ip (tens (G.φ k)) (invTest G M *ᵥ tens (G.φ k))) with hRdef
  set I := (invTest G M * haar (t + 1) d).trace with hIdef
  have hR : owsgAdv G t M = R.re := by
    simp only [hRdef, avg, owsgAdv, avgR, invTest_eq, ip_sum_mulVec, ip_tens_kr, ip_vecMulVec]
    have : ((Fintype.card K : ℂ))⁻¹ = (((Fintype.card K : ℝ))⁻¹ : ℝ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; apply Finset.sum_congr rfl; intro k _
    rw [Complex.re_sum]; apply Finset.sum_congr rfl; intro k' _
    rw [Complex.re_mul_ofReal]
  have hterm : ∀ k', ((kr (M k') (Matrix.vecMulVec (G.φ k') (star (G.φ k')))) *
      haar (t + 1) d).trace.re ≤ 1 / d := by
    intro k'
    have h1 : 0 ≤ (kr (1 - M k') (Matrix.vecMulVec (G.φ k') (star (G.φ k'))) *
        haar (t + 1) d).trace :=
      trace_mul_haar_nonneg (kr_psd (one_sub_povm_psd M hM k')
        (Matrix.posSemidef_vecMulVec_self_star _))
    rw [kr_sub_left, Matrix.sub_mul, Matrix.trace_sub, ← onLast_eq, haar_marginal' t d hd,
      trace_vecMulVec _ (hG k'), sub_nonneg] at h1
    have := (Complex.le_def.mp h1).1
    simpa using this
  have hI : I.re ≤ (Fintype.card K : ℝ) / d := by
    simp only [hIdef, invTest_eq, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    calc _ ≤ ∑ _k' : K, (1 / d : ℝ) := Finset.sum_le_sum (fun k' _ => hterm k')
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hP : prsAdv G (t + 1) (invTest G M) = ‖R - I‖ := rfl
  rw [hR, hP]
  have : R.re = (R - I).re + I.re := by simp
  rw [this]
  exact add_le_add (Complex.re_le_norm _) hI

end CityPRS

open CityPRS in
theorem solution {K : Type} [Fintype K] {d t : ℕ} (hd : 0 < d) (G : StateGen K d)
    (hG : G.IsValid) (M : K → Matrix (Fin t → Fin d) (Fin t → Fin d) ℂ) (hM : IsPOVM M) :
    IsEffect (invTest G M) ∧
      owsgAdv G t M ≤ prsAdv G (t + 1) (invTest G M) + (Fintype.card K : ℝ) / d :=
  prs_owsg' hd G hG M hM

#print axioms solution
