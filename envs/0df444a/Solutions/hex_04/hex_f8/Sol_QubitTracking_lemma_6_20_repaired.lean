-- Prove2me | solution 1 for QubitTracking.lemma_6_20_repaired
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T14:06:01.962832+00:00
-- url     : https://prove2.me/submissions/3473273c-5a42-4c78-9a3d-8b4e4ff381e7

import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv
import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Theorems.hex_e8.hex_79.Thm_QubitTracking_lemma_6_16

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.C

open QubitTracking

/-! ### Matrices: locality, unitarity -/

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The split of a bit assignment into the wires of `w` and the others. -/
noncomputable def splitE {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w) :
    Bits ι ≃ Bits (Fin k) × ({i : ι // ∀ j, w j ≠ i} → ZMod 2) := by
  classical
  refine
    { toFun := fun f => (f ∘ w, fun i => f i.1)
      invFun := fun p i => if h : ∀ j, w j ≠ i then p.2 ⟨i, h⟩
        else Function.extend w p.1 (fun _ => 0) i
      left_inv := ?_
      right_inv := ?_ }
  · intro f
    funext i
    by_cases h : ∀ j, w j ≠ i
    · simp [h]
    · simp only [dif_neg h]
      push Not at h
      obtain ⟨j, rfl⟩ := h
      rw [hw.extend_apply]
      rfl
  · intro p
    refine Prod.ext ?_ ?_
    · funext j
      have h : ¬ ∀ j', w j' ≠ w j := fun h => h j rfl
      simp only [Function.comp_apply, dif_neg h, hw.extend_apply]
    · funext i
      simp only [dif_pos i.2, Subtype.coe_eta]

lemma splitE_apply {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w) (f : Bits ι) :
    splitE w hw f = (f ∘ w, fun i => f i.1) := rfl

open Kronecker in
lemma onWires_eq_kron {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    [DecidableEq ({i : ι // ∀ j, w j ≠ i} → ZMod 2)]
    (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    onWires w U = (U ⊗ₖ (1 : Matrix ({i : ι // ∀ j, w j ≠ i} → ZMod 2)
      ({i : ι // ∀ j, w j ≠ i} → ZMod 2) ℂ)).submatrix (splitE w hw) (splitE w hw) := by
  ext f g
  rw [Matrix.submatrix_apply, splitE_apply, splitE_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  unfold onWires
  have h : (∀ i, (∀ j, w j ≠ i) → f i = g i) ↔
      (fun i : {i : ι // ∀ j, w j ≠ i} => f i.1) = (fun i => g i.1) := by
    constructor
    · intro h
      funext i
      exact h i.1 i.2
    · intro h i hi
      exact congrFun h ⟨i, hi⟩
  by_cases hc : ∀ i, (∀ j, w j ≠ i) → f i = g i
  · rw [if_pos hc, if_pos (h.1 hc), mul_one]
  · rw [if_neg hc, if_neg (fun e => hc (h.2 e)), mul_zero]

open Kronecker in
lemma onWires_unitary {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    (U : Matrix.unitaryGroup (Bits (Fin k)) ℂ) :
    onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff', onWires_eq_kron w hw, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    mul_one]
  have h := Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [Matrix.star_eq_conjTranspose] at h
  rw [h, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The permutation matrix of `τ` (`|g⟩ ↦ |τ g⟩`). -/
def permM {α : Type*} [DecidableEq α] (τ : α → α) : Matrix α α ℂ :=
  fun f g => if f = τ g then 1 else 0

lemma permM_unitary {α : Type*} [Fintype α] [DecidableEq α] (τ : α → α)
    (hτ : Function.Injective τ) : permM τ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_apply, permM]
  rw [Finset.sum_eq_single (τ a)]
  · simp [hτ.eq_iff]
  · intro c _ hc
    simp [hc]
  · simp

lemma permM_mulVec {α : Type*} [Fintype α] [DecidableEq α] (τ : α → α)
    (hτ : Function.Injective τ) (ψ : α → ℂ) (h : α) : (permM τ *ᵥ ψ) (τ h) = ψ h := by
  unfold Matrix.mulVec dotProduct permM
  rw [Finset.sum_eq_single h]
  · simp
  · intro c _ hc
    dsimp only
    rw [if_neg (fun e => hc (hτ e).symm), zero_mul]
  · simp

variable {κ : Type} {inLen outLen : κ → ℕ}

lemma queryMat_eq_permM {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) :
    ∃ τ : Bits ι → Bits ι, Function.Involutive τ ∧ queryMat h inp out = permM τ ∧
      (∀ g j, τ g (out j) = g (out j) + h (g ∘ inp) j) ∧
      (∀ g i, (∀ j, out j ≠ i) → τ g i = g i) := by
  classical
  have hout : Function.Injective out := fun x y e =>
    Sum.inr_injective (hw (a₁ := Sum.inr x) (a₂ := Sum.inr y) e)
  have hio : ∀ i j, out j ≠ inp i := fun i j e => by
    have := hw (a₁ := Sum.inr j) (a₂ := Sum.inl i) e
    cases this
  set τ : Bits ι → Bits ι := fun g i => g i + Function.extend out (h (g ∘ inp)) 0 i with hτ
  have h1 : ∀ g j, τ g (out j) = g (out j) + h (g ∘ inp) j := fun g j => by
    simp only [hτ, hout.extend_apply]
  have h2 : ∀ g i, (∀ j, out j ≠ i) → τ g i = g i := fun g i hi => by
    simp only [hτ]
    rw [Function.extend_apply' _ _ _ (by rintro ⟨j, e⟩; exact hi j e)]
    simp
  have hinp : ∀ g, τ g ∘ inp = g ∘ inp := fun g => by
    funext i
    exact h2 g (inp i) (hio i)
  refine ⟨τ, ?_, ?_, h1, h2⟩
  · intro g
    funext i
    have e : τ (τ g) i = τ g i + Function.extend out (h (g ∘ inp)) 0 i := by
      show τ g i + Function.extend out (h (τ g ∘ inp)) 0 i = _
      rw [hinp]
    rw [e]
    show g i + Function.extend out (h (g ∘ inp)) 0 i + Function.extend out (h (g ∘ inp)) 0 i = g i
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · ext f g
    unfold queryMat permM
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hoff, hon⟩
      funext i
      by_cases hi : ∀ j, out j ≠ i
      · rw [h2 g i hi, hoff i hi]
      · push Not at hi
        obtain ⟨j, rfl⟩ := hi
        rw [h1, hon]
    · rintro rfl
      exact ⟨fun i hi => h2 g i hi, h1 g⟩

lemma gate_mat_unitary (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (hg : g.WellFormed) : g.mat orc ∈ Matrix.unitaryGroup (Bits ι) ℂ := by
  cases g with
  | one c U => exact onWires_unitary _ (fun a b _ => Subsingleton.elim a b) U
  | two c₁ c₂ U =>
    refine onWires_unitary _ ?_ U
    intro a b e
    have hne : c₁ ≠ c₂ := hg
    fin_cases a <;> fin_cases b <;> simp [pairWires] at e ⊢
    · exact hne e
    · exact hne e.symm
  | query k inp out =>
    obtain ⟨τ, hτ, e, _⟩ := queryMat_eq_permM (orc k) inp out hg
    show queryMat (orc k) inp out ∈ _
    rw [e]
    exact permM_unitary τ hτ.injective

section Keeps

variable {α β : Type*} [Fintype α] [DecidableEq α] (K : α → β)

end Keeps

lemma foldl_mul_acc {β α : Type*} [Monoid β] (F : α → β) (l : List α) (acc : β) :
    l.foldl (fun acc x => F x * acc) acc = l.foldl (fun acc x => F x * acc) 1 * acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (F a * acc), ih (F a), mul_assoc]

lemma circMat_cons (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (gs : List (Gate ι κ inLen outLen)) :
    circMat orc (g :: gs) = circMat orc gs * g.mat orc := by
  unfold circMat
  rw [List.foldl_cons, mul_one, foldl_mul_acc (fun g : Gate ι κ inLen outLen => g.mat orc)]

/-! ### Circuits that act as permutations of the basis -/

/-- `M` sends the amplitude at `h` to `Φ h`. -/
def Acts {α : Type*} [Fintype α] (M : Matrix α α ℂ) (Φ : α ≃ α) : Prop :=
  ∀ (ψ : α → ℂ) (h : α), (M *ᵥ ψ) (Φ h) = ψ h

/-- The permutation unitary of an involution on `k` qubits. -/
def permU {k : ℕ} (σ : Bits (Fin k) → Bits (Fin k)) (hσ : Function.Involutive σ) :
    Matrix.unitaryGroup (Bits (Fin k)) ℂ :=
  ⟨permM σ, permM_unitary σ hσ.injective⟩

def notF (v : Bits (Fin 1)) : Bits (Fin 1) := fun i => v i + 1

lemma notF_inv : Function.Involutive notF := fun v => by
  funext i
  simp only [notF, add_assoc, CharTwo.add_self_eq_zero, add_zero]

def cnotF (v : Bits (Fin 2)) : Bits (Fin 2) := ![v 0, v 1 + v 0]

lemma cnotF_inv : Function.Involutive cnotF := fun v => by
  funext i
  fin_cases i <;> simp [cnotF, add_assoc, CharTwo.add_self_eq_zero]

def notG (c : ι) : Gate ι κ inLen outLen := .one c (permU notF notF_inv)

def cnotG (c t : ι) : Gate ι κ inLen outLen := .two c t (permU cnotF cnotF_inv)

lemma not_mat (orc : OracleAssign κ inLen outLen) (c : ι) :
    ∃ σ : Bits ι ≃ Bits ι, Acts ((notG c : Gate ι κ inLen outLen).mat orc) σ ∧
      ∀ g, σ g = Function.update g c (g c + 1) := by
  have hinv : Function.Involutive (fun g : Bits ι => Function.update g c (g c + 1)) := by
    intro g
    simp [add_assoc, CharTwo.add_self_eq_zero]
  refine ⟨hinv.toPerm _, ?_, fun g => rfl⟩
  have e : (notG c : Gate ι κ inLen outLen).mat orc =
      permM (fun g : Bits ι => Function.update g c (g c + 1)) := by
    ext f g
    show onWires (fun _ : Fin 1 => c) (permM notF) f g = _
    unfold onWires permM
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      dsimp only
      by_cases hi : i = c
      · subst hi
        rw [Function.update_self]
        exact congrFun h2 0
      · rw [Function.update_of_ne hi]
        exact h1 i (fun _ e => hi e.symm)
    · rintro rfl
      refine ⟨fun i hi => ?_, ?_⟩
      all_goals dsimp only
      · rw [Function.update_of_ne (fun e => hi 0 e.symm)]
      · funext j
        simp [notF]
  intro ψ h
  rw [e]
  exact permM_mulVec _ hinv.injective ψ h

lemma cnot_mat (orc : OracleAssign κ inLen outLen) (c t : ι) (hct : c ≠ t) :
    ∃ σ : Bits ι ≃ Bits ι, Acts ((cnotG c t : Gate ι κ inLen outLen).mat orc) σ ∧
      ∀ g, σ g = Function.update g t (g t + g c) := by
  have hinv : Function.Involutive (fun g : Bits ι => Function.update g t (g t + g c)) := by
    intro g
    simp [Function.update_of_ne hct, add_assoc, CharTwo.add_self_eq_zero]
  refine ⟨hinv.toPerm _, ?_, fun g => rfl⟩
  have e : (cnotG c t : Gate ι κ inLen outLen).mat orc =
      permM (fun g : Bits ι => Function.update g t (g t + g c)) := by
    ext f g
    show onWires (pairWires c t) (permM cnotF) f g = _
    unfold onWires permM
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      dsimp only
      by_cases hit : i = t
      · subst hit
        rw [Function.update_self]
        have := congrFun h2 1
        simpa [cnotF, pairWires] using this
      · rw [Function.update_of_ne hit]
        by_cases hic : i = c
        · subst hic
          have := congrFun h2 0
          simpa [cnotF, pairWires] using this
        · refine h1 i (fun j e => ?_)
          fin_cases j <;> simp [pairWires] at e
          · exact hic e.symm
          · exact hit e.symm
    · rintro rfl
      refine ⟨fun i hi => ?_, ?_⟩
      all_goals dsimp only
      · have : i ≠ t := fun e => hi 1 (by simp [pairWires, e])
        rw [Function.update_of_ne this]
      · funext j
        fin_cases j <;> simp [cnotF, pairWires, Function.update_of_ne hct]
  intro ψ h
  rw [e]
  exact permM_mulVec _ hinv.injective ψ h

end Generic

/-! ### The anchor state -/

section Anchor

variable {n : ℕ} (U : GL (Fin (n + n + n)) (ZMod 2)) (u' v' : Bits (Fin n))

end Anchor

/-! ### The adversary -/

section Adv

variable (n m : ℕ)

/-! #### The initial state -/

variable (on : Bool) (ω : GSample n n m m)

/-! #### The action of `𝒜⁰_M` -/

/-! #### The action of `𝒜¹_M`, `𝒜²_M` -/

end Adv

/-! #### The adversary wins whenever it does not abort -/

section Win

variable (n m : ℕ) (ω : GSample n n m m)

end Win

/-! ### The extractor cannot do better than `2^{-n}` -/

section Extract

variable (n m : ℕ) (E : BBExt n n m m n)

end Extract

/-! ### The disproof -/

end QubitTracking.Dev.C

namespace QubitTracking

open QubitTracking.Dev.C

end QubitTracking
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

section blk
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d)

end blk

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

section
variable (nh ne ns : ℕ) (hd : nh + ne + ns = d) (hd' : ns + ne + nh = d)

end

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.F45

variable {d : ℕ}

end QubitTracking.Dev.F45
end

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713BCore

section Norm

variable {β : Type} [Fintype β]

/-- A matrix preserving the norm of every vector. -/
def Iso (M : Matrix β β ℂ) : Prop := ∀ ψ, normSq (M *ᵥ ψ) = normSq ψ

end Norm

section Run

variable {β : Type} [Fintype β] {γ : Type}

end Run

section Local

variable {ι : Type}

/-- `M` acts only on the wires in `T`. -/
structure Loc (T : ι → Prop) (M : Matrix (Bits ι) (Bits ι) ℂ) : Prop where
  supp : ∀ f g, M f g ≠ 0 → ∀ i, ¬ T i → f i = g i
  inv : ∀ f g f' g', (∀ i, ¬ T i → f i = g i) → (∀ i, ¬ T i → f' i = g' i) →
    (∀ i, T i → f' i = f i) → (∀ i, T i → g' i = g i) → M f g = M f' g'

variable [Fintype ι] [DecidableEq ι]

lemma Loc.commute {T₁ T₂ : ι → Prop} {A B : Matrix (Bits ι) (Bits ι) ℂ}
    (hA : Loc T₁ A) (hB : Loc T₂ B) (hd : ∀ i, T₁ i → ¬ T₂ i) : A * B = B * A := by
  classical
  ext f h
  rw [mul_apply, mul_apply]
  by_cases hfh : ∀ i, ¬ T₁ i → ¬ T₂ i → f i = h i
  swap
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro g _
      by_contra hne
      refine hfh (fun i h1 h2 => ?_)
      rw [hB.supp _ _ (left_ne_zero_of_mul hne) i h2, hA.supp _ _ (right_ne_zero_of_mul hne) i h1]
    · intro g _
      by_contra hne
      refine hfh (fun i h1 h2 => ?_)
      rw [hA.supp _ _ (left_ne_zero_of_mul hne) i h1, hB.supp _ _ (right_ne_zero_of_mul hne) i h2]
  · set g₁ : Bits ι := fun i => if T₁ i then h i else f i with hg₁
    set g₂ : Bits ι := fun i => if T₂ i then h i else f i with hg₂
    rw [Finset.sum_eq_single g₁, Finset.sum_eq_single g₂]
    · have e1 : A f g₁ = A g₂ h := by
        refine hA.inv _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · simp [hg₁, hi]
        · by_cases h2 : T₂ i
          · simp [hg₂, h2]
          · simp [hg₂, h2, hfh i hi h2]
        · simp [hg₂, hd i hi]
        · simp [hg₁, hi]
      have e2 : B g₁ h = B f g₂ := by
        refine hB.inv _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · by_cases h1 : T₁ i
          · simp [hg₁, h1]
          · simp [hg₁, h1, hfh i h1 hi]
        · simp [hg₂, hi]
        · have : ¬ T₁ i := fun h1 => hd i h1 hi
          simp [hg₁, this]
        · simp [hg₂, hi]
      rw [e1, e2, mul_comm]
    · intro g _ hg
      by_contra hne
      apply hg
      funext i
      by_cases h2 : T₂ i
      · have h1 : ¬ T₁ i := fun h1 => hd i h1 h2
        simp only [hg₂, if_pos h2]
        exact hA.supp _ _ (right_ne_zero_of_mul hne) i h1
      · simp only [hg₂, if_neg h2]
        exact (hB.supp _ _ (left_ne_zero_of_mul hne) i h2).symm
    · simp
    · intro g _ hg
      by_contra hne
      apply hg
      funext i
      by_cases h1 : T₁ i
      · simp only [hg₁, if_pos h1]
        exact hB.supp _ _ (right_ne_zero_of_mul hne) i (hd i h1)
      · simp only [hg₁, if_neg h1]
        exact (hA.supp _ _ (left_ne_zero_of_mul hne) i h1).symm
    · simp

end Local

section Gates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma onWires_loc {k : ℕ} (w : Fin k → ι) (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    Loc (fun i => ∃ j, w j = i) (onWires w U) := by
  constructor
  · intro f g h i hi
    unfold onWires at h
    split_ifs at h with hc
    · exact hc i (fun j hj => hi ⟨j, hj⟩)
    · exact absurd rfl h
  · intro f g f' g' h h' hf hg
    have e1 : f' ∘ w = f ∘ w := funext (fun j => hf _ ⟨j, rfl⟩)
    have e2 : g' ∘ w = g ∘ w := funext (fun j => hg _ ⟨j, rfl⟩)
    unfold onWires
    rw [if_pos (fun i hi => h i (fun ⟨j, hj⟩ => hi j hj)),
      if_pos (fun i hi => h' i (fun ⟨j, hj⟩ => hi j hj)), e1, e2]

lemma iso_of_conjTranspose_mul (M : Matrix ι ι ℂ) (h : Mᴴ * M = 1) : Iso M := by
  intro ψ
  have key : ∀ φ : ι → ℂ, (normSq φ : ℂ) = star φ ⬝ᵥ φ := by
    intro φ
    simp [normSq, dotProduct, Complex.normSq_eq_conj_mul_self]
  have : (normSq (M *ᵥ ψ) : ℂ) = (normSq ψ : ℂ) := by
    rw [key, key, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]
  exact_mod_cast this

/-- The basis-state permutation of a query. -/
def tau {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (f : Bits ι) : Bits ι :=
  f + fun i => ∑ j, if out j = i then h (f ∘ inp) j else 0

lemma tau_off {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (f : Bits ι) (i : ι) (hi : ∀ j, out j ≠ i) : tau h inp out f i = f i := by
  simp [tau, hi]

lemma tau_out {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (hout : Function.Injective out) (f : Bits ι) (j : Fin c) :
    tau h inp out f (out j) = f (out j) + h (f ∘ inp) j := by
  simp [tau, hout.eq_iff]

lemma tau_inp {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (hw : Function.Injective (Sum.elim inp out)) (f : Bits ι) : tau h inp out f ∘ inp = f ∘ inp := by
  funext j
  refine tau_off h inp out f (inp j) (fun j' hj' => ?_)
  have := @hw (Sum.inr j') (Sum.inl j) hj'
  simp at this

lemma tau_tau {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι) (out : Fin c → ι)
    (hw : Function.Injective (Sum.elim inp out)) (f : Bits ι) :
    tau h inp out (tau h inp out f) = f := by
  have e := tau_inp h inp out hw f
  funext i
  show tau h inp out f i + (∑ j, if out j = i then h (tau h inp out f ∘ inp) j else 0) = f i
  rw [e]
  show f i + (∑ j, if out j = i then h (f ∘ inp) j else 0) +
    (∑ j, if out j = i then h (f ∘ inp) j else 0) = f i
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma queryMat_mulVec {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) (ψ : Bits ι → ℂ) :
    queryMat h inp out *ᵥ ψ = fun f => ψ (tau h inp out f) := by
  classical
  have hout : Function.Injective out := fun x y hxy => by
    have := @hw (Sum.inr x) (Sum.inr y) hxy
    simpa using this
  have char : ∀ f g : Bits ι, ((∀ i, (∀ j, out j ≠ i) → f i = g i) ∧
      (∀ j, f (out j) = g (out j) + h (g ∘ inp) j)) ↔ g = tau h inp out f := by
    intro f g
    constructor
    · rintro ⟨h1, h2⟩
      have : f = tau h inp out g := by
        funext i
        by_cases hi : ∃ j, out j = i
        · obtain ⟨j, rfl⟩ := hi
          rw [tau_out h inp out hout]; exact h2 j
        · have hi' : ∀ j, out j ≠ i := fun j hj => hi ⟨j, hj⟩
          rw [tau_off h inp out g i hi']; exact h1 i hi'
      rw [this, tau_tau h inp out hw]
    · rintro rfl
      refine ⟨fun i hi => (tau_off h inp out f i hi).symm, fun j => ?_⟩
      rw [tau_out h inp out hout, tau_inp h inp out hw, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
  funext f
  simp only [mulVec, dotProduct, queryMat]
  rw [Finset.sum_eq_single (tau h inp out f)]
  · rw [if_pos ((char f _).2 rfl), one_mul]
  · intro g _ hg
    rw [if_neg (fun hc => hg ((char f g).1 hc)), zero_mul]
  · simp

lemma queryMat_loc {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) :
    Loc (fun i => (∃ j, inp j = i) ∨ (∃ j, out j = i)) (queryMat h inp out) := by
  classical
  constructor
  · intro f g h0 i hi
    unfold queryMat at h0
    split_ifs at h0 with hc
    · exact hc.1 i (fun j hj => hi (Or.inr ⟨j, hj⟩))
    · exact absurd rfl h0
  · intro f g f' g' h1 h2 hf hg
    have e : g' ∘ inp = g ∘ inp := funext (fun j => hg _ (Or.inl ⟨j, rfl⟩))
    unfold queryMat
    refine if_congr (and_congr ?_ ?_) rfl rfl
    · constructor
      · intro _ i hi
        by_cases hT : (∃ j, inp j = i) ∨ (∃ j, out j = i)
        · rcases hT with ⟨j, rfl⟩ | ⟨j, hj⟩
          · rw [hf _ (Or.inl ⟨j, rfl⟩), hg _ (Or.inl ⟨j, rfl⟩)]
            exact ‹∀ i, (∀ j, out j ≠ i) → f i = g i› _ hi
          · exact absurd hj (hi j)
        · exact h2 i hT
      · intro _ i hi
        by_cases hT : (∃ j, inp j = i) ∨ (∃ j, out j = i)
        · rcases hT with ⟨j, rfl⟩ | ⟨j, hj⟩
          · rw [← hf _ (Or.inl ⟨j, rfl⟩), ← hg _ (Or.inl ⟨j, rfl⟩)]
            exact ‹∀ i, (∀ j, out j ≠ i) → f' i = g' i› _ hi
          · exact absurd hj (hi j)
        · exact h1 i hT
    · refine forall_congr' (fun j => ?_)
      rw [hf _ (Or.inr ⟨j, rfl⟩), hg _ (Or.inr ⟨j, rfl⟩), e]

variable {κ : Type} {inLen outLen : κ → ℕ}

lemma gate_loc (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen) :
    Loc g.Touches (g.mat orc) := by
  cases g with
  | one c U =>
    have e : (fun i => ∃ _j : Fin 1, c = i) = (Gate.one c U : Gate ι κ inLen outLen).Touches := by
      funext i; simp [Gate.Touches, eq_comm]
    exact e ▸ onWires_loc (fun _ : Fin 1 => c) _
  | two c₁ c₂ U =>
    have e : (fun i => ∃ j, pairWires c₁ c₂ j = i) =
        (Gate.two c₁ c₂ U : Gate ι κ inLen outLen).Touches := by
      funext i
      simp [Gate.Touches, pairWires, Fin.exists_fin_two, eq_comm]
    exact e ▸ onWires_loc (pairWires c₁ c₂) _
  | query k inp out => exact queryMat_loc _ inp out

end Gates

end QubitTracking.Dev.Q713BCore
end

section
/-! Embedding of operators on a sub-register, and the action of the elementary gates. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713D

open QubitTracking.Dev.F45

/-! ### `lift ρ M`: the operator `M` on the wires `ρ`, identity elsewhere -/

section lift

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

open Classical in
noncomputable def lift (ρ : α → β) (M : Matrix (Bits α) (Bits α) ℂ) : Matrix (Bits β) (Bits β) ℂ :=
  fun f g => if (∀ i, (∀ j, ρ j ≠ i) → f i = g i) then M (f ∘ ρ) (g ∘ ρ) else 0

lemma onWires_eq_lift {k : ℕ} (w : Fin k → β) (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    onWires w U = lift w U := by
  ext f g
  unfold onWires lift
  congr

noncomputable def ext' (ρ : α → β) (y : Bits α) (f : Bits β) : Bits β := Function.extend ρ y f

lemma ext'_comp {ρ : α → β} (hρ : Function.Injective ρ) (y : Bits α) (f : Bits β) :
    ext' ρ y f ∘ ρ = y := funext fun j => hρ.extend_apply _ _ j

lemma ext'_at {ρ : α → β} (hρ : Function.Injective ρ) (y : Bits α) (f : Bits β) (j : α) :
    ext' ρ y f (ρ j) = y j := hρ.extend_apply _ _ j

lemma ext'_off (ρ : α → β) (y : Bits α) (f : Bits β) (i : β) (hi : ∀ j, ρ j ≠ i) :
    ext' ρ y f i = f i :=
  Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hi j hj)

lemma ext'_eq_of {ρ : α → β} (hρ : Function.Injective ρ) (f g : Bits β)
    (h : ∀ i, (∀ j, ρ j ≠ i) → f i = g i) : ext' ρ (g ∘ ρ) f = g := by
  funext i
  by_cases hi : ∃ j, ρ j = i
  · obtain ⟨j, rfl⟩ := hi
    exact ext'_at hρ _ _ _
  · rw [ext'_off ρ _ _ i (fun j hj => hi ⟨j, hj⟩)]
    exact h i (fun j hj => hi ⟨j, hj⟩)

lemma lift_mulVec {ρ : α → β} (hρ : Function.Injective ρ) (M : Matrix (Bits α) (Bits α) ℂ)
    (ψ : Bits β → ℂ) (f : Bits β) :
    (lift ρ M *ᵥ ψ) f = ∑ y : Bits α, M (f ∘ ρ) y * ψ (ext' ρ y f) := by
  classical
  have hinj : Function.Injective (fun y => ext' ρ y f) := fun a b hab => by
    rw [← ext'_comp hρ a f, ← ext'_comp hρ b f]
    exact congrArg (· ∘ ρ) hab
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun y => ext' ρ y f)))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold lift
    rw [if_pos (fun i hi => (ext'_off ρ y f i hi).symm), ext'_comp hρ]
  · intro g _ hg
    unfold lift
    rw [if_neg, zero_mul]
    intro h
    exact hg (Finset.mem_image.2 ⟨g ∘ ρ, Finset.mem_univ _, ext'_eq_of hρ f g h⟩)

/-- The tensor lemma: `lift ρ M` acts on the `ρ`-part of a product vector. -/
lemma lift_tensor {ρ : α → β} (hρ : Function.Injective ρ) (M : Matrix (Bits α) (Bits α) ℂ)
    (χ : Bits α → ℂ) (G : Bits β → ℂ)
    (hG : ∀ f g : Bits β, (∀ i, (∀ j, ρ j ≠ i) → f i = g i) → G f = G g) :
    lift ρ M *ᵥ (fun f => χ (f ∘ ρ) * G f) = fun f => (M *ᵥ χ) (f ∘ ρ) * G f := by
  funext f
  rw [lift_mulVec hρ]
  simp only [mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ext'_comp hρ, hG (ext' ρ y f) f (fun i hi => ext'_off ρ y f i hi)]
  ring

lemma lift_lift {γ : Type} [Fintype γ] [DecidableEq γ] {ρ : α → β} {σ : γ → α}
    (hρ : Function.Injective ρ) (M : Matrix (Bits γ) (Bits γ) ℂ) :
    lift ρ (lift σ M) = lift (ρ ∘ σ) M := by
  classical
  ext f g
  unfold lift
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩ i hi
    by_cases hr : ∃ a, ρ a = i
    · obtain ⟨a, rfl⟩ := hr
      exact h2 a (fun j hj => hi j (by simp [hj]))
    · exact h1 i (fun j hj => hr ⟨j, hj⟩)
  · intro h
    refine ⟨fun i hi => h i (fun j hj => hi (σ j) hj), fun a ha => ?_⟩
    exact h (ρ a) (fun j hj => ha j (hρ hj))

lemma lift_onWires {ρ : α → β} (hρ : Function.Injective ρ) {k : ℕ} (w : Fin k → α)
    (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    lift ρ (onWires w U) = onWires (ρ ∘ w) U := by
  rw [onWires_eq_lift, onWires_eq_lift, lift_lift hρ]

lemma lift_queryMat {ρ : α → β} (hρ : Function.Injective ρ) {a c : ℕ}
    (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → α) (out : Fin c → α) :
    lift ρ (queryMat h inp out) = queryMat h (ρ ∘ inp) (ρ ∘ out) := by
  classical
  ext f g
  unfold lift queryMat
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i hi => ?_, fun j => h3 j⟩
    by_cases hr : ∃ x, ρ x = i
    · obtain ⟨x, rfl⟩ := hr
      exact h2 x (fun j hj => hi j (by simp [hj]))
    · exact h1 i (fun j hj => hr ⟨j, hj⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => h1 i (fun j hj => hi (out j) hj), fun x hx => ?_, fun j => h2 j⟩
    exact h1 (ρ x) (fun j hj => hx j (hρ hj))

end lift

/-! ### one- and two-qubit actions -/

section act

variable {β : Type} [Fintype β] [DecidableEq β]

end act

/-! ### the matrices -/

/-! ### Hadamard -/

section hlayer

variable {β : Type} [Fintype β] [DecidableEq β] {κ : Type} {inLen outLen : κ → ℕ}

end hlayer

end QubitTracking.Dev.Q713D
end

section
/-! Lemma 6.20 from Lemma 6.16: the adversary with the stage values reprogrammed to two of the
`2^{m₀}` values. This file: the circuits and their action. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713I

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore

/-! ### Generic gate actions -/

section Generic

variable {β κ : Type} [Fintype β] [DecidableEq β] {inL outL : κ → ℕ}

/-- A controlled (or plain) NOT: `(control, target)`. -/
def opG (o : Option β × β) : Gate β κ inL outL :=
  match o.1 with
  | none => notG o.2
  | some c => cnotG c o.2

def opV (o : Option β × β) (f : Bits β) : ZMod 2 :=
  match o.1 with
  | none => 1
  | some c => f c

lemma acts_apply {α : Type*} [Fintype α] {M : Matrix α α ℂ} {Φ : α ≃ α} (h : Acts M Φ) (F : α → α)
    (hF : ∀ g, Φ g = F g) (hinv : ∀ g, F (F g) = g) (ψ : α → ℂ) : M *ᵥ ψ = fun g => ψ (F g) := by
  funext g
  have := h ψ (F g)
  rw [hF, hinv] at this
  exact this

lemma not_apply (orc : OracleAssign κ inL outL) (c : β) (ψ : Bits β → ℂ) :
    (notG c : Gate β κ inL outL).mat orc *ᵥ ψ =
      fun f => ψ (fun w => f w + if w = c then 1 else 0) := by
  obtain ⟨σ, h, hσ⟩ := not_mat (inLen := inL) (outLen := outL) orc c
  refine acts_apply h (fun f w => f w + if w = c then 1 else 0) (fun g => ?_) (fun g => ?_) ψ
  · rw [hσ]
    funext w
    by_cases hw : w = c
    · subst hw
      rw [Function.update_self, if_pos rfl]
    · rw [Function.update_of_ne hw, if_neg hw, add_zero]
  · funext w
    dsimp only
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

def opValid (o : Option β × β) : Prop := ∀ c, o.1 = some c → c ≠ o.2

lemma op_apply (orc : OracleAssign κ inL outL) (o : Option β × β) (ho : opValid o)
    (ψ : Bits β → ℂ) :
    (opG o : Gate β κ inL outL).mat orc *ᵥ ψ =
      fun f => ψ (fun w => f w + if o.2 = w then opV o f else 0) := by
  obtain ⟨c, t⟩ := o
  cases c with
  | none =>
    show (notG t : Gate β κ inL outL).mat orc *ᵥ ψ = _
    rw [not_apply]
    funext f
    congr 1
    funext w
    simp only [opV, eq_comm]
  | some c =>
    have hct : c ≠ t := ho c rfl
    show (cnotG c t : Gate β κ inL outL).mat orc *ᵥ ψ = _
    obtain ⟨σ, h, hσ⟩ := cnot_mat (inLen := inL) (outLen := outL) orc c t hct
    refine acts_apply h (fun f w => f w + if t = w then f c else 0) (fun g => ?_) (fun g => ?_) ψ
    · rw [hσ]
      funext w
      by_cases hw : w = t
      · subst hw
        rw [Function.update_self, if_pos rfl]
      · rw [Function.update_of_ne hw, if_neg (Ne.symm hw), add_zero]
    · funext w
      dsimp only
      rw [if_neg (Ne.symm hct), add_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero]

lemma circMat_append (orc : OracleAssign κ inL outL) (a b : List (Gate β κ inL outL)) :
    circMat orc (a ++ b) = circMat orc b * circMat orc a := by
  induction a with
  | nil => simp [circMat]
  | cons g a ih => rw [List.cons_append, QubitTracking.Dev.C.circMat_cons, ih, QubitTracking.Dev.C.circMat_cons, mul_assoc]

lemma circMat_nil' (orc : OracleAssign κ inL outL) :
    circMat (ι := β) orc [] = 1 := rfl

/-- A list of controlled NOTs whose controls are never targets. -/
lemma ops_apply (orc : OracleAssign κ inL outL) (L : List (Option β × β))
    (hv : ∀ o ∈ L, ∀ o' ∈ L, ∀ c, o.1 = some c → c ≠ o'.2) (ψ : Bits β → ℂ) :
    circMat orc (L.map opG) *ᵥ ψ =
      fun f => ψ (fun w => f w + (L.map fun o => if o.2 = w then opV o f else 0).sum) := by
  induction L generalizing ψ with
  | nil =>
    funext f
    simp [circMat_nil']
  | cons o L ih =>
    have ho : opValid o := fun c hc => hv o List.mem_cons_self o List.mem_cons_self c hc
    rw [List.map_cons, QubitTracking.Dev.C.circMat_cons, ← mulVec_mulVec, op_apply orc o ho,
      ih (fun a ha b hb => hv a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]
    funext f
    congr 1
    funext w
    have hz : ∀ c, o.1 = some c →
        (L.map fun a => if a.2 = c then opV a f else 0).sum = 0 := by
      intro c hc
      refine List.sum_eq_zero (fun x hx => ?_)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      rw [if_neg]
      exact fun h => hv o List.mem_cons_self a (List.mem_cons_of_mem _ ha) c hc h.symm
    have e : opV o (fun w => f w + (L.map fun a => if a.2 = w then opV a f else 0).sum) =
        opV o f := by
      obtain ⟨c, t⟩ := o
      cases c with
      | none => rfl
      | some c =>
        show f c + (L.map fun a => if a.2 = c then opV a f else 0).sum = f c
        rw [hz c rfl, add_zero]
    rw [e, List.map_cons, List.sum_cons]
    dsimp only
    ring

end Generic

/-! ### The reprogrammed adversary's gates -/

/-- The new wires: two scratch wires `(v, f)` for each of six parties, and two dummy wires. -/
abbrev Sc : Type := (Fin 6 × Fin 2) ⊕ Bool

section Repl

variable {W : Type} [Fintype W] [DecidableEq W] {d m0 m1 : ℕ} (b' b'' : Bits (Fin m0))

abbrev sw (p : Fin 6) (i : Fin 2) : W ⊕ Sc := .inr (.inl (p, i))

/-- The block of the output wire `j < m0`. -/
def blkOps (p : Fin 6) (y : Fin (m0 + 1) → W) (j : Fin m0) : List (Option (W ⊕ Sc) × (W ⊕ Sc)) :=
  (if b' j = 1 then [(none, .inl (y j.castSucc)), (some (sw p 1), .inl (y j.castSucc))] else []) ++
    (if b' j ≠ b'' j then [(some (sw p 0), .inl (y j.castSucc))] else [])

def midOps (p : Fin 6) (y : Fin (m0 + 1) → W) : List (Option (W ⊕ Sc) × (W ⊕ Sc)) :=
  (List.finRange m0).flatMap (blkOps b' b'' p y) ++ [(some (sw p 1), .inl (y (Fin.last m0)))]

def qG (p : Fin 6) (inp : Fin d → W) :
    Gate (W ⊕ Sc) GOrc (gInLen d) (gOutLen 1 m1) :=
  .query .stage0 (fun j => .inl (inp j)) (fun i : Fin 2 => sw p i)

/-- The replacement of one gate of the original adversary. -/
def repl (p : Fin 6) : Gate W GOrc (gInLen d) (gOutLen m0 m1) →
    List (Gate (W ⊕ Sc) GOrc (gInLen d) (gOutLen 1 m1))
  | .one c U => [.one (.inl c) U]
  | .two c₁ c₂ U => [.two (.inl c₁) (.inl c₂) U]
  | .query .memT inp out => [.query .memT (fun j => .inl (inp j)) (fun j : Fin 1 => .inl (out j))]
  | .query .memS inp out => [.query .memS (fun j => .inl (inp j)) (fun j : Fin 1 => .inl (out j))]
  | .query .stage1 inp out =>
      [.query .stage1 (fun j => .inl (inp j)) (fun j : Fin (m1 + 1) => .inl (out j))]
  | .query .stage0 inp out =>
      qG p inp :: ((midOps b' b'' p (fun j : Fin (m0 + 1) => out j)).map opG ++ [qG p inp])

lemma mem_midOps (p : Fin 6) (y : Fin (m0 + 1) → W) (o : Option (W ⊕ Sc) × (W ⊕ Sc))
    (ho : o ∈ midOps b' b'' p y) :
    (∃ j, o.2 = .inl (y j)) ∧ (∀ c, o.1 = some c → ∃ i, c = sw p i) := by
  unfold midOps at ho
  rcases List.mem_append.1 ho with h | h
  · obtain ⟨j, _, h⟩ := List.mem_flatMap.1 h
    unfold blkOps at h
    rcases List.mem_append.1 h with h | h
    · split_ifs at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨⟨_, rfl⟩, fun c hc => by cases hc⟩
        · rw [List.mem_singleton] at h
          subst h
          exact ⟨⟨_, rfl⟩, fun c hc => ⟨1, (Option.some.inj hc).symm⟩⟩
      · exact absurd h List.not_mem_nil
    · split_ifs at h
      · rw [List.mem_singleton] at h
        subst h
        exact ⟨⟨_, rfl⟩, fun c hc => ⟨0, (Option.some.inj hc).symm⟩⟩
      · exact absurd h List.not_mem_nil
  · rw [List.mem_singleton] at h
    subst h
    exact ⟨⟨_, rfl⟩, fun c hc => ⟨1, (Option.some.inj hc).symm⟩⟩

lemma midOps_length (p : Fin 6) (y : Fin (m0 + 1) → W) :
    (midOps b' b'' p y).length ≤ 3 * m0 + 1 := by
  unfold midOps
  rw [List.length_append, List.length_singleton]
  refine Nat.add_le_add_right ?_ 1
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 3 (fun x hx => ?_)).trans (by simp [mul_comm])
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
  unfold blkOps
  split_ifs <;> simp

lemma repl_length (p : Fin 6) (g : Gate W GOrc (gInLen d) (gOutLen m0 m1)) :
    (repl b' b'' p g).length ≤ 3 * m0 + 3 := by
  cases g with
  | one c U => simp [repl]
  | two c₁ c₂ U => simp [repl]
  | query k inp out =>
    cases k with
    | stage0 =>
      have := midOps_length b' b'' p (fun j : Fin (m0 + 1) => out j)
      simp only [repl, List.length_cons, List.length_append, List.length_map, List.length_nil]
      omega
    | memT => simp [repl]
    | memS => simp [repl]
    | stage1 => simp [repl]

lemma sw_inj (p : Fin 6) : Function.Injective (fun i : Fin 2 => (sw p i : W ⊕ Sc)) :=
  fun i j h => by
    have := Sum.inl_injective (Sum.inr_injective h)
    exact (Prod.mk.inj this).2

/-- Every replacement gate is well formed, queries only what `g` queries, and acts only on wires
of `g` and the scratch wires of the party. -/
lemma repl_spec (p : Fin 6) (g : Gate W GOrc (gInLen d) (gOutLen m0 m1)) (hg : g.WellFormed)
    (h : Gate (W ⊕ Sc) GOrc (gInLen d) (gOutLen 1 m1)) (hh : h ∈ repl b' b'' p g) :
    h.WellFormed ∧ (∀ o, h.Queries o → g.Queries o) ∧
      (∀ w, h.Touches w → (∃ x, g.Touches x ∧ w = .inl x) ∨ ∃ i, w = sw p i) := by
  have inl2 : ∀ {a c : ℕ} (inp : Fin a → W) (out : Fin c → W),
      Function.Injective (Sum.elim inp out) →
      Function.Injective (Sum.elim (fun j => (Sum.inl (inp j) : W ⊕ Sc))
        (fun j => Sum.inl (out j))) := by
    intro a c inp out hw
    have e : Sum.elim (fun j => (Sum.inl (inp j) : W ⊕ Sc)) (fun j => Sum.inl (out j)) =
        Sum.inl ∘ Sum.elim inp out := by
      funext x
      cases x <;> rfl
    rw [e]
    exact Sum.inl_injective.comp hw
  have plain : ∀ (k : GOrc) (inp : Fin d → W) {c : ℕ} (out : Fin c → W) (w : W ⊕ Sc),
      ((∃ j, (Sum.inl (inp j) : W ⊕ Sc) = w) ∨ ∃ j, (Sum.inl (out j) : W ⊕ Sc) = w) →
      ∃ x, ((∃ j, inp j = x) ∨ ∃ j, out j = x) ∧ w = .inl x := by
    intro k inp c out w hw
    rcases hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨_, Or.inl ⟨j, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, rfl⟩, rfl⟩
  cases g with
  | one c U =>
    rw [show h = .one (.inl c) U from List.mem_singleton.1 hh]
    exact ⟨trivial, fun _ h => h.elim, fun w hw => Or.inl ⟨c, rfl, hw⟩⟩
  | two c₁ c₂ U =>
    rw [show h = .two (.inl c₁) (.inl c₂) U from List.mem_singleton.1 hh]
    refine ⟨fun e => hg (Sum.inl_injective e), fun _ h => h.elim, fun w hw => ?_⟩
    rcases hw with rfl | rfl
    · exact Or.inl ⟨c₁, Or.inl rfl, rfl⟩
    · exact Or.inl ⟨c₂, Or.inr rfl, rfl⟩
  | query k inp out =>
    cases k with
    | memT =>
      rw [show h = .query .memT (fun j => .inl (inp j)) (fun j : Fin 1 => .inl (out j)) from
        List.mem_singleton.1 hh]
      exact ⟨inl2 _ _ hg, fun _ h => h, fun w hw => Or.inl (plain .memT inp _ w hw)⟩
    | memS =>
      rw [show h = .query .memS (fun j => .inl (inp j)) (fun j : Fin 1 => .inl (out j)) from
        List.mem_singleton.1 hh]
      exact ⟨inl2 _ _ hg, fun _ h => h, fun w hw => Or.inl (plain .memS inp _ w hw)⟩
    | stage1 =>
      rw [show h = .query .stage1 (fun j => .inl (inp j))
        (fun j : Fin (m1 + 1) => .inl (out j)) from List.mem_singleton.1 hh]
      exact ⟨inl2 _ _ hg, fun _ h => h, fun w hw => Or.inl (plain .stage1 inp _ w hw)⟩
    | stage0 =>
      have hinp : Function.Injective inp := fun a b e =>
        Sum.inl_injective (hg (a₁ := Sum.inl a) (a₂ := Sum.inl b) e)
      have hq : h = qG p inp →
          h.WellFormed ∧ (∀ o, h.Queries o → GOrc.stage0 = o) ∧
          (∀ w, h.Touches w → (∃ x, ((∃ j, inp j = x) ∨ ∃ j, out j = x) ∧ w = .inl x) ∨
            ∃ i, w = sw p i) := by
        rintro rfl
        refine ⟨?_, fun _ h => h, fun w hw => ?_⟩
        · refine Function.Injective.sumElim (fun a b e => hinp (Sum.inl_injective e))
            (sw_inj p) (fun a b e => ?_)
          exact Sum.inl_ne_inr e
        · rcases hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact Or.inl ⟨_, Or.inl ⟨j, rfl⟩, rfl⟩
          · exact Or.inr ⟨j, rfl⟩
      simp only [repl, List.mem_cons, List.mem_append, List.mem_singleton] at hh
      rcases hh with hh | hh | hh
      · exact hq hh
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hh
        obtain ⟨⟨j, hj⟩, hc⟩ := mem_midOps _ _ _ _ o ho
        obtain ⟨c, t⟩ := o
        simp only at hj hc
        subst hj
        cases c with
        | none =>
          exact ⟨trivial, fun _ h => h.elim, fun w hw => Or.inl ⟨out j, Or.inr ⟨j, rfl⟩, hw⟩⟩
        | some c =>
          obtain ⟨i, rfl⟩ := hc c rfl
          refine ⟨fun e => (Sum.inr_ne_inl e).elim, fun _ h => h.elim, fun w hw => ?_⟩
          rcases hw with rfl | rfl
          · exact Or.inr ⟨i, rfl⟩
          · exact Or.inl ⟨out j, Or.inr ⟨j, rfl⟩, rfl⟩
      · rcases hh with hh | hh
        · exact hq hh
        · exact absurd hh List.not_mem_nil

end Repl

/-! ### The action of the replacement gates -/

section Sem

variable {ne : ℕ} {W : Type} [Fintype W] [DecidableEq W] {d m0 m1 : ℕ} (b' b'' : Bits (Fin m0))

/-- The embedding of the original global wires. -/
abbrev rho : Fin ne ⊕ W → Fin ne ⊕ (W ⊕ Sc) := Sum.map id Sum.inl

lemma rho_inj : Function.Injective (rho : Fin ne ⊕ W → Fin ne ⊕ (W ⊕ Sc)) :=
  Function.Injective.sumMap Function.injective_id Sum.inl_injective

/-- A vector of the original wires, with the new wires weighted by `G`. -/
def Em (G : Bits (Fin ne ⊕ (W ⊕ Sc)) → ℂ) (ψ : Bits (Fin ne ⊕ W) → ℂ) :
    Bits (Fin ne ⊕ (W ⊕ Sc)) → ℂ := fun f => ψ (f ∘ rho) * G f

structure Good (G : Bits (Fin ne ⊕ (W ⊕ Sc)) → ℂ) : Prop where
  off : ∀ f g : Bits (Fin ne ⊕ (W ⊕ Sc)),
    (∀ i, (∀ j, rho j ≠ i) → f i = g i) → G f = G g
  zero : ∀ f, G f ≠ 0 → ∀ p i, f (.inr (sw p i)) = 0

variable (orcA : OracleAssign GOrc (gInLen d) (gOutLen m0 m1))
  (orcB : OracleAssign GOrc (gInLen d) (gOutLen 1 m1))

/-- The two oracle assignments agree, the stage-0 one up to the reprogramming. -/
structure OrcRel (z : ZMod 2) : Prop where
  memT : orcB .memT = orcA .memT
  memS : orcB .memS = orcA .memS
  stage1 : orcB .stage1 = orcA .stage1
  stage0 : ∀ q : Bits (Fin d), ∃ mem : Prop, ∃ _ : Decidable mem,
    orcB .stage0 q = encOpt (if mem then some (fun _ : Fin 1 => z) else none) ∧
    orcA .stage0 q = encOpt (if mem then some (if z = 0 then b' else b'') else none)

lemma lift_gate (G : Bits (Fin ne ⊕ (W ⊕ Sc)) → ℂ) (hG : Good G)
    (M : Matrix (Bits (Fin ne ⊕ W)) (Bits (Fin ne ⊕ W)) ℂ) (ψ : Bits (Fin ne ⊕ W) → ℂ) :
    lift rho M *ᵥ Em G ψ = Em G (M *ᵥ ψ) :=
  lift_tensor rho_inj M ψ G hG.off

lemma blk_sum (p : Fin 6) (y : Fin (m0 + 1) → W) (hy : Function.Injective y) (j : Fin m0)
    (w : Fin ne ⊕ (W ⊕ Sc)) (f : Bits (Fin ne ⊕ (W ⊕ Sc))) :
    (((blkOps b' b'' p y j).map (Prod.map (Option.map Sum.inr) Sum.inr)).map
        fun o => if o.2 = w then opV o f else 0).sum =
      if Sum.inr (Sum.inl (y j.castSucc)) = w then
        (if b' j = 1 then 1 + f (.inr (sw p 1)) else 0) +
          (if b' j ≠ b'' j then f (.inr (sw p 0)) else 0)
      else 0 := by
  unfold blkOps
  split_ifs <;> simp [opV, Prod.map, *] <;> ring

lemma mid_sum (p : Fin 6) (y : Fin (m0 + 1) → W) (hy : Function.Injective y)
    (w : Fin ne ⊕ (W ⊕ Sc)) (f : Bits (Fin ne ⊕ (W ⊕ Sc))) :
    (((midOps b' b'' p y).map (Prod.map (Option.map Sum.inr) Sum.inr)).map
        fun o => if o.2 = w then opV o f else 0).sum =
      (∑ j : Fin m0, if Sum.inr (Sum.inl (y j.castSucc)) = w then
        (if b' j = 1 then 1 + f (.inr (sw p 1)) else 0) +
          (if b' j ≠ b'' j then f (.inr (sw p 0)) else 0)
      else 0) +
      if Sum.inr (Sum.inl (y (Fin.last m0))) = w then f (.inr (sw p 1)) else 0 := by
  unfold midOps
  rw [List.map_append, List.map_append, List.sum_append, List.map_flatMap, List.map_flatMap]
  congr 1
  · rw [Fin.sum_univ_def]
    induction (List.finRange m0) with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih,
        blk_sum b' b'' p y hy a w f]
  · simp [opV]

lemma stage_value (z x y : ZMod 2) :
    (if x = 1 then (1 : ZMod 2) + 0 else 0) + (if x ≠ y then z else 0) =
      if z = 0 then x else y := by
  revert z x y
  decide

lemma stage_none (x y : ZMod 2) :
    (if x = 1 then (1 : ZMod 2) + 1 else 0) + (if x ≠ y then 0 else 0) = 0 := by
  revert x y
  decide

lemma stage_gate (p : Fin 6) (z : ZMod 2) (hR : OrcRel b' b'' orcA orcB z)
    (inp : Fin d → W) (out : Fin (m0 + 1) → W) (hw : Function.Injective (Sum.elim inp out))
    (G : Bits (Fin ne ⊕ (W ⊕ Sc)) → ℂ) (hG : Good G) (ψ : Bits (Fin ne ⊕ W) → ℂ) :
    circMat orcB (((qG p inp : Gate (W ⊕ Sc) GOrc (gInLen d) (gOutLen 1 m1)) ::
        ((midOps b' b'' p out).map opG ++ [qG p inp])).map (Gate.map Sum.inr)) *ᵥ Em G ψ =
      Em G (queryMat (orcA .stage0) (fun j => Sum.inr (inp j)) (fun j => Sum.inr (out j)) *ᵥ ψ) := by
  have hout : Function.Injective out := fun a b e =>
    Sum.inr_injective (hw (a₁ := Sum.inr a) (a₂ := Sum.inr b) e)
  have hio : ∀ i j, inp i ≠ out j := fun i j e => by
    have := hw (a₁ := Sum.inl i) (a₂ := Sum.inr j) e
    cases this
  obtain ⟨oB, hoB⟩ : ∃ oB : Bits (Fin d) → Bits (Fin 2), ∀ q, oB q = orcB .stage0 q :=
    ⟨orcB .stage0, fun _ => rfl⟩
  set inp' : Fin d → Fin ne ⊕ (W ⊕ Sc) := fun j => .inr (.inl (inp j)) with hinp'
  set out' : Fin 2 → Fin ne ⊕ (W ⊕ Sc) := fun i => .inr (sw p i) with hout'
  have hout'i : Function.Injective out' := fun a b e => sw_inj p (Sum.inr_injective e)
  have hw' : Function.Injective (Sum.elim inp' out') := by
    refine Function.Injective.sumElim (fun a b e => ?_) hout'i (fun a b e => ?_)
    · exact Sum.inl_injective (hw (a₁ := Sum.inl a) (a₂ := Sum.inl b)
        (Sum.inl_injective (Sum.inr_injective e)))
    · exact Sum.inl_ne_inr (Sum.inr_injective e)
  set ops := (midOps b' b'' p out).map (Prod.map (Option.map Sum.inr) Sum.inr)
    with hops
  have hmap : (((midOps b' b'' p out).map
      (opG : _ → Gate (W ⊕ Sc) GOrc (gInLen d) (gOutLen 1 m1))).map
        (Gate.map (Sum.inr : W ⊕ Sc → Fin ne ⊕ (W ⊕ Sc)))) = ops.map opG := by
    rw [hops, List.map_map, List.map_map]
    refine List.map_congr_left (fun o _ => ?_)
    obtain ⟨c, t⟩ := o
    cases c <;> rfl
  have hv : ∀ o ∈ ops, ∀ o' ∈ ops, ∀ c, o.1 = some c → c ≠ o'.2 := by
    intro o ho o' ho' c hc e
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ho
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ho'
    obtain ⟨_, h2⟩ := mem_midOps _ _ _ _ a ha
    obtain ⟨⟨j, h1⟩, _⟩ := mem_midOps _ _ _ _ a' ha'
    simp only [Prod.map, Option.map_eq_some_iff] at hc e
    obtain ⟨c0, hc0, rfl⟩ := hc
    obtain ⟨i, rfl⟩ := h2 c0 hc0
    rw [h1] at e
    exact Sum.inr_ne_inl (Sum.inr_injective e)
  have hq : ∀ χ : Bits (Fin ne ⊕ (W ⊕ Sc)) → ℂ,
      ((qG p inp : Gate (W ⊕ Sc) GOrc (gInLen d) (gOutLen 1 m1)).map
        (Sum.inr : W ⊕ Sc → Fin ne ⊕ (W ⊕ Sc))).mat orcB *ᵥ χ =
        fun f => χ (tau (c := 2) oB inp' out' f) := fun χ =>
    by
      rw [show oB = (orcB .stage0 : Bits (Fin d) → Bits (Fin 2)) from funext hoB]
      exact queryMat_mulVec (c := 2) _ inp' out' hw' χ
  have hqA : queryMat (orcA .stage0) (fun j => Sum.inr (inp j)) (fun j => Sum.inr (out j)) *ᵥ ψ =
      fun f => ψ (tau (c := m0 + 1) (orcA .stage0) (fun j => Sum.inr (inp j))
        (fun j => Sum.inr (out j)) f) := by
    refine queryMat_mulVec (c := m0 + 1) (orcA .stage0)
      (fun j => (Sum.inr (inp j) : Fin ne ⊕ W)) (fun j => Sum.inr (out j)) ?_ ψ
    have e : Sum.elim (fun j => (Sum.inr (inp j) : Fin ne ⊕ W)) (fun j => Sum.inr (out j)) =
        Sum.inr ∘ Sum.elim inp out := by
      funext x
      cases x <;> rfl
    rw [e]
    exact Sum.inr_injective.comp hw
  rw [List.map_cons, QubitTracking.Dev.C.circMat_cons, List.map_append, hmap, circMat_append, ← mulVec_mulVec,
    ← mulVec_mulVec, List.map_cons, List.map_nil, QubitTracking.Dev.C.circMat_cons, circMat_nil', Matrix.one_mul, hq,
    ops_apply orcB ops hv, hq, hqA]
  funext f
  set a := tau (c := 2) oB inp' out' f with ha
  set Δ : Bits (Fin ne ⊕ (W ⊕ Sc)) :=
    fun w => (ops.map fun o => if o.2 = w then opV o a else 0).sum with hΔ
  -- targets are original wires
  have hΔ0 : ∀ w, (∀ j, Sum.inr (Sum.inl (out j)) ≠ w) → Δ w = 0 := by
    intro w hwne
    refine List.sum_eq_zero (fun x hx => ?_)
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
    obtain ⟨o0, ho0, rfl⟩ := List.mem_map.1 ho
    obtain ⟨⟨j, h1⟩, _⟩ := mem_midOps _ _ _ _ o0 ho0
    rw [if_neg]
    simp only [Prod.map, h1]
    exact hwne j
  have hT : tau (c := 2) oB inp' out' (fun w => a w + Δ w) = fun w => f w + Δ w := by
    have hinpa : (fun w => a w + Δ w) ∘ inp' = f ∘ inp' := by
      funext j
      show a (inp' j) + Δ (inp' j) = f (inp' j)
      rw [hΔ0 _ (fun k e => hio j k (Sum.inl_injective (Sum.inr_injective e)).symm), add_zero,
        ha, tau_off]
      exact fun i e => Sum.inr_ne_inl (Sum.inr_injective e)
    funext w
    by_cases hwo : ∃ i, out' i = w
    · obtain ⟨i, rfl⟩ := hwo
      rw [tau_out (c := 2) oB inp' out' hout'i, hinpa, ha, tau_out (c := 2) oB inp' out' hout'i]
      rw [show ∀ x y u : ZMod 2, x + y + u + y = x + u from fun x y u => by
        rw [add_assoc x y u, add_comm y u, ← add_assoc x u y, add_assoc (x + u),
          CharTwo.add_self_eq_zero, add_zero]]
    · have hne : ∀ i, out' i ≠ w := fun i e => hwo ⟨i, e⟩
      rw [tau_off (c := 2) oB _ _ _ _ hne, ha, tau_off (c := 2) oB _ _ _ _ hne]
  show Em G ψ (tau (c := 2) oB inp' out' (fun w => a w + Δ w)) = _
  rw [hT]
  have hGeq : G (fun w => f w + Δ w) = G f := by
    refine hG.off _ _ (fun i hi => ?_)
    rw [hΔ0 i (fun j e => hi (.inr (out j)) e), add_zero]
  unfold Em
  rw [hGeq]
  by_cases hGf : G f = 0
  · rw [hGf, mul_zero, mul_zero]
  congr 2
  have hsc := hG.zero f hGf
  obtain ⟨mem, hdec, hB, hA⟩ := hR.stage0 (f ∘ inp')
  have hav : ∀ i : Fin 2, a (.inr (sw p i)) = oB (f ∘ inp') i := by
    intro i
    show a (out' i) = _
    rw [ha, tau_out (c := 2) oB inp' out' hout'i]
    show f (.inr (sw p i)) + _ = _
    rw [hsc, zero_add]
  have hq' : (f ∘ rho) ∘ (fun j => (Sum.inr (inp j) : Fin ne ⊕ W)) = f ∘ inp' := rfl
  funext x
  show f (rho x) + Δ (rho x) = _
  by_cases hx : ∃ j : Fin (m0 + 1), (Sum.inr (out j) : Fin ne ⊕ W) = x
  · obtain ⟨j, rfl⟩ := hx
    rw [tau_out (c := m0 + 1) (orcA .stage0) (fun j => (Sum.inr (inp j) : Fin ne ⊕ W))
      (fun j => Sum.inr (out j)) (fun a b e => hout (Sum.inr_injective e)) (f ∘ rho) j, hq']
    refine congrArg (f (.inr (.inl (out j))) + ·) ?_
    show Δ (.inr (.inl (out j))) = orcA .stage0 (f ∘ inp') j
    have hΔv : Δ (.inr (.inl (out j))) =
        (∑ k : Fin m0, if (Sum.inr (Sum.inl (out k.castSucc)) : Fin ne ⊕ (W ⊕ Sc)) =
            .inr (.inl (out j)) then
          (if b' k = 1 then 1 + a (.inr (sw p 1)) else 0) +
            (if b' k ≠ b'' k then a (.inr (sw p 0)) else 0) else 0) +
        if (Sum.inr (Sum.inl (out (Fin.last m0))) : Fin ne ⊕ (W ⊕ Sc)) = .inr (.inl (out j))
        then a (.inr (sw p 1)) else 0 := mid_sum b' b'' p out hout _ a
    have key : ∀ k : Fin (m0 + 1), ((Sum.inr (Sum.inl (out k)) : Fin ne ⊕ (W ⊕ Sc)) =
        .inr (.inl (out j))) ↔ k = j := fun k =>
      ⟨fun e => hout (Sum.inl_injective (Sum.inr_injective e)), fun e => by rw [e]⟩
    rw [hΔv, hA, hav, hav, hoB, hB]
    simp only [key]
    induction j using Fin.lastCases with
    | last =>
      rw [if_pos rfl, Finset.sum_eq_zero (fun k _ => if_neg (Fin.castSucc_ne_last k)), zero_add]
      by_cases hm : mem
      · simp [hm, encOpt]
      · simp [hm, encOpt]
    | cast k =>
      rw [if_neg (Fin.castSucc_ne_last k).symm, add_zero]
      simp only [Fin.castSucc_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hm : mem
      · have h0 : encOpt (if mem then some (fun _ : Fin 1 => z) else none) 0 = z := by
          simp [hm, encOpt]
        have h1 : encOpt (if mem then some (fun _ : Fin 1 => z) else none) 1 = 0 := by
          simp [hm, encOpt]
        have h2 : encOpt (if mem then some (if z = 0 then b' else b'') else none) k.castSucc =
            if z = 0 then b' k else b'' k := by
          rw [if_pos hm]
          show (if h : (k.castSucc : ℕ) < m0 then (if z = 0 then b' else b'') ⟨_, h⟩ else 0) = _
          rw [dif_pos (show (k.castSucc : ℕ) < m0 from k.isLt)]
          split_ifs <;> rfl
        rw [h0, h1, h2]
        exact stage_value z (b' k) (b'' k)
      · have h0 : encOpt (if mem then some (fun _ : Fin 1 => z) else none) 0 = 0 := by
          simp [hm, encOpt]
        have h1 : encOpt (if mem then some (fun _ : Fin 1 => z) else none) 1 = 1 := by
          simp [hm, encOpt]
        have h2 : encOpt (if mem then some (if z = 0 then b' else b'') else none) k.castSucc =
            0 := by
          rw [if_neg hm]
          show (if (k.castSucc : ℕ) < m0 then (0 : ZMod 2) else 1) = 0
          rw [if_pos (show (k.castSucc : ℕ) < m0 from k.isLt)]
        rw [h0, h1, h2]
        exact stage_none (b' k) (b'' k)
  · have hne : ∀ j : Fin (m0 + 1), (Sum.inr (out j) : Fin ne ⊕ W) ≠ x := fun j e => hx ⟨j, e⟩
    rw [tau_off (c := m0 + 1) (orcA .stage0) (fun j => (Sum.inr (inp j) : Fin ne ⊕ W))
      (fun j => Sum.inr (out j)) (f ∘ rho) x hne, hΔ0, add_zero]
    · rfl
    · intro j e
      exact hne j (rho_inj (show rho (Sum.inr (out j)) = rho x from e))

lemma repl_gate (p : Fin 6) (z : ZMod 2) (hR : OrcRel b' b'' orcA orcB z)
    (g : Gate W GOrc (gInLen d) (gOutLen m0 m1)) (hg : g.WellFormed)
    (G : Bits (Fin ne ⊕ (W ⊕ Sc)) → ℂ) (hG : Good G) (ψ : Bits (Fin ne ⊕ W) → ℂ) :
    circMat orcB ((repl b' b'' p g).map (Gate.map Sum.inr)) *ᵥ Em G ψ =
      Em G ((g.map Sum.inr).mat orcA *ᵥ ψ) := by
  have single : ∀ h : Gate (Fin ne ⊕ (W ⊕ Sc)) GOrc (gInLen d) (gOutLen 1 m1),
      circMat orcB [h] = h.mat orcB := fun h => by
    rw [QubitTracking.Dev.C.circMat_cons, circMat_nil', Matrix.one_mul]
  have viaLift : ∀ (h : Gate (Fin ne ⊕ (W ⊕ Sc)) GOrc (gInLen d) (gOutLen 1 m1))
      (M : Matrix (Bits (Fin ne ⊕ W)) (Bits (Fin ne ⊕ W)) ℂ), h.mat orcB = lift rho M →
      circMat orcB [h] *ᵥ Em G ψ = Em G (M *ᵥ ψ) := fun h M e => by
    rw [single, e, lift_gate G hG]
  cases g with
  | one c U =>
    exact viaLift _ _ (lift_onWires (rho_inj (ne := ne) (W := W))
      (fun _ : Fin 1 => (Sum.inr c : Fin ne ⊕ W)) _).symm
  | two c₁ c₂ U =>
    refine viaLift _ _ ?_
    refine Eq.trans ?_ (lift_onWires (rho_inj (ne := ne) (W := W))
      (pairWires (Sum.inr c₁ : Fin ne ⊕ W) (Sum.inr c₂)) _).symm
    show onWires (pairWires _ _) _ = onWires _ _
    congr 1
    funext i
    fin_cases i <;> rfl
  | query k inp out =>
    cases k with
    | memT =>
      refine viaLift _ _ ?_
      have e := (lift_queryMat (rho_inj (ne := ne) (W := W)) (a := d) (c := 1) (orcA .memT)
        (fun j => Sum.inr (inp j)) (fun j => Sum.inr (out j))).symm
      rw [← hR.memT] at e
      conv_rhs at e => rw [hR.memT]
      exact e
    | memS =>
      refine viaLift _ _ ?_
      have e := (lift_queryMat (rho_inj (ne := ne) (W := W)) (a := d) (c := 1) (orcA .memS)
        (fun j => Sum.inr (inp j)) (fun j => Sum.inr (out j))).symm
      rw [← hR.memS] at e
      conv_rhs at e => rw [hR.memS]
      exact e
    | stage1 =>
      refine viaLift _ _ ?_
      have e := (lift_queryMat (rho_inj (ne := ne) (W := W)) (a := d) (c := m1 + 1) (orcA .stage1)
        (fun j => Sum.inr (inp j)) (fun j => Sum.inr (out j))).symm
      rw [← hR.stage1] at e
      conv_rhs at e => rw [hR.stage1]
      exact e
    | stage0 =>
      exact stage_gate b' b'' orcA orcB p z hR inp out hg G hG ψ

lemma repl_circ (p : Fin 6) (z : ZMod 2) (hR : OrcRel b' b'' orcA orcB z)
    (L : List (Gate W GOrc (gInLen d) (gOutLen m0 m1))) (hL : ∀ g ∈ L, g.WellFormed)
    (G : Bits (Fin ne ⊕ (W ⊕ Sc)) → ℂ) (hG : Good G) (ψ : Bits (Fin ne ⊕ W) → ℂ) :
    circMat orcB ((L.flatMap (repl b' b'' p)).map (Gate.map Sum.inr)) *ᵥ Em G ψ =
      Em G (circMat orcA (L.map (Gate.map Sum.inr)) *ᵥ ψ) := by
  induction L generalizing ψ with
  | nil => simp [circMat_nil']
  | cons g L ih =>
    rw [List.flatMap_cons, List.map_append, circMat_append, ← mulVec_mulVec,
      repl_gate b' b'' orcA orcB p z hR g (hL g List.mem_cons_self) G hG,
      ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)), List.map_cons, QubitTracking.Dev.C.circMat_cons,
      ← mulVec_mulVec]

end Sem

end QubitTracking.Dev.Q713I
end

section
/-! Lemma 6.20 from Lemma 6.16: the reprogrammed adversary and its probabilities. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713I

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore

/-! ### The adversary -/

section Adv

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1) (b' b'' : Bits (Fin m0))

def Diff : Prop := ∃ i, b' i ≠ b'' i

instance : Decidable (Diff b' b'') := inferInstanceAs (Decidable (∃ i, b' i ≠ b'' i))

noncomputable def ansW (wb : Fin m0 → A.W) (s : Bool) : A.W ⊕ Sc :=
  if h : Diff b' b'' then .inl (wb h.choose) else .inr (.inr s)

noncomputable def xC (wb : Fin m0 → A.W) :
    List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)) :=
  if h : Diff b' b'' then (if b' h.choose = 1 then [notG (wb h.choose)] else []) else []

def scP (p : Fin 6) : Finset Sc := {.inl (p, 0), .inl (p, 1)}

lemma mem_scP (p : Fin 6) (i : Fin 2) : (Sum.inl (p, i) : Sc) ∈ scP p := by
  unfold scP
  fin_cases i <;> simp

noncomputable def adv : MSAdv ne n 1 m1 where
  W := A.W ⊕ Sc
  vin := fun j => .inl (A.vin j)
  abortW := .inl A.abortW
  wL := A.wL.disjSum (scP 1 ∪ scP 4 ∪ {.inr false})
  wM := A.wM.disjSum (scP 0 ∪ scP 3)
  wR := A.wR.disjSum (scP 2 ∪ scP 5 ∪ {.inr true})
  wML := A.wML.disjSum ∅
  wM' := A.wM'.disjSum (scP 3)
  wMR := A.wMR.disjSum ∅
  b0L := fun _ => ansW A b' b'' A.b0L false
  b0R := fun _ => ansW A b' b'' A.b0R true
  wM'L := A.wM'L.disjSum ∅
  wM'R := A.wM'R.disjSum ∅
  b1L := fun j => .inl (A.b1L j)
  b1R := fun j => .inl (A.b1R j)
  g0M := A.g0M.flatMap (repl b' b'' 0)
  g1M := fun θ => (A.g1M θ).flatMap (repl b' b'' 0)
  g0L := (A.g0L ++ xC A b' b'' A.b0L).flatMap (repl b' b'' 1)
  g0R := (A.g0R ++ xC A b' b'' A.b0R).flatMap (repl b' b'' 2)
  g2M := fun θ => (A.g2M θ).flatMap (repl b' b'' 3)
  g1L := A.g1L.flatMap (repl b' b'' 4)
  g1R := A.g1R.flatMap (repl b' b'' 5)

lemma circOn_flat {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} (p : Fin 6)
    (S : Finset W) (S' : Finset (W ⊕ Sc))
    (gs : List (Gate W GOrc (gInLen d) (gOutLen m0 m1)))
    (h : ∀ g ∈ gs, g.WellFormed ∧ ∀ w, g.Touches w → w ∈ S)
    (hS : ∀ x ∈ S, (Sum.inl x : W ⊕ Sc) ∈ S') (hp : ∀ i : Fin 2, (sw p i : W ⊕ Sc) ∈ S') :
    ∀ g ∈ gs.flatMap (repl b' b'' p), g.WellFormed ∧ ∀ w, g.Touches w → w ∈ S' := by
  intro g hg
  obtain ⟨g0, hg0, hg⟩ := List.mem_flatMap.1 hg
  obtain ⟨h1, _, h3⟩ := repl_spec b' b'' p g0 (h g0 hg0).1 g hg
  refine ⟨h1, fun w hw => ?_⟩
  rcases h3 w hw with ⟨x, hx, rfl⟩ | ⟨i, rfl⟩
  · exact hS x ((h g0 hg0).2 x hx)
  · exact hp i

lemma queries_flat {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} (p : Fin 6)
    (ok : GOrc → Prop) (gs : List (Gate W GOrc (gInLen d) (gOutLen m0 m1)))
    (hwf : ∀ g ∈ gs, g.WellFormed) (h : ∀ g ∈ gs, ∀ o, g.Queries o → ok o) :
    ∀ g ∈ gs.flatMap (repl b' b'' p), ∀ o, g.Queries o → ok o := by
  intro g hg o ho
  obtain ⟨g0, hg0, hg⟩ := List.mem_flatMap.1 hg
  exact h g0 hg0 o ((repl_spec b' b'' p g0 (hwf g0 hg0) g hg).2.1 o ho)

lemma disj_sum {α β : Type} [DecidableEq α] [DecidableEq β] (S T : Finset α) (E F : Finset β)
    (h1 : Disjoint S T) (h2 : Disjoint E F) : Disjoint (S.disjSum E) (T.disjSum F) := by
  rw [Finset.disjoint_left] at h1 h2 ⊢
  intro x hx hy
  cases x with
  | inl a => exact h1 (Finset.inl_mem_disjSum.1 hx) (Finset.inl_mem_disjSum.1 hy)
  | inr b => exact h2 (Finset.inr_mem_disjSum.1 hx) (Finset.inr_mem_disjSum.1 hy)

lemma sub_sum {α β : Type} (S T : Finset α) (E F : Finset β)
    (h1 : S ⊆ T) (h2 : E ⊆ F) : S.disjSum E ⊆ T.disjSum F := by
  intro x hx
  cases x with
  | inl a => exact Finset.inl_mem_disjSum.2 (h1 (Finset.inl_mem_disjSum.1 hx))
  | inr b => exact Finset.inr_mem_disjSum.2 (h2 (Finset.inr_mem_disjSum.1 hx))

variable {A}

section Facts

variable {mode : GameMode} (hA : A.Valid mode)
include hA

/-- A stage-0 answer wire of `L` is out of reach of the other later parties. -/
lemma b0L_out (i : Fin m0) :
    A.b0L i ∈ A.wL ∪ A.wML ∧ A.b0L i ∉ A.wR ∪ A.wMR ∧ A.b0L i ∉ A.wM' ∧
      A.b0L i ∉ A.wL1 ∧ A.b0L i ∉ A.wR1 := by
  have h1 := hA.ans0.2.2.1 i
  have s0 := hA.split0
  have s1 := hA.split1
  have s2 := hA.split2
  have hR : A.b0L i ∉ A.wR ∪ A.wMR := by
    intro h
    rw [Finset.mem_union] at h1 h
    rcases h1 with h1 | h1 <;> rcases h with h | h
    · exact Finset.disjoint_left.1 s0.2.1 h1 h
    · exact Finset.disjoint_left.1 s0.1 h1 (s1.2.2.1 h)
    · exact Finset.disjoint_left.1 s0.2.2 (s1.1 h1) h
    · exact Finset.disjoint_left.1 s1.2.2.2.2.1 h1 h
  have hM : A.b0L i ∉ A.wM' := by
    intro h
    rcases Finset.mem_union.1 h1 with h1 | h1
    · exact Finset.disjoint_left.1 s0.1 h1 (s1.2.1 h)
    · exact Finset.disjoint_left.1 s1.2.2.2.1 h1 h
  refine ⟨h1, hR, hM, ?_, ?_⟩
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · exact (Finset.mem_sdiff.1 h).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact hM (s2.1 h)
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hR (Finset.mem_sdiff.1 h).1
    · exact hM (s2.2.1 h)

lemma b0R_out (i : Fin m0) :
    A.b0R i ∈ A.wR ∪ A.wMR ∧ A.b0R i ∉ A.wL ∪ A.wML ∧ A.b0R i ∉ A.wM' ∧
      A.b0R i ∉ A.wL1 ∧ A.b0R i ∉ A.wR1 := by
  have h1 := hA.ans0.2.2.2 i
  have s0 := hA.split0
  have s1 := hA.split1
  have s2 := hA.split2
  have hL : A.b0R i ∉ A.wL ∪ A.wML := by
    intro h
    rw [Finset.mem_union] at h1 h
    rcases h with h | h <;> rcases h1 with h1 | h1
    · exact Finset.disjoint_left.1 s0.2.1 h h1
    · exact Finset.disjoint_left.1 s0.1 h (s1.2.2.1 h1)
    · exact Finset.disjoint_left.1 s0.2.2 (s1.1 h) h1
    · exact Finset.disjoint_left.1 s1.2.2.2.2.1 h h1
  have hM : A.b0R i ∉ A.wM' := by
    intro h
    rcases Finset.mem_union.1 h1 with h1 | h1
    · exact Finset.disjoint_left.1 s0.2.2 (s1.2.1 h) h1
    · exact Finset.disjoint_left.1 s1.2.2.2.2.2 h h1
  refine ⟨h1, hL, hM, ?_, ?_⟩
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · exact hL (Finset.mem_sdiff.1 h).1
    · exact hM (s2.1 h)
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · exact (Finset.mem_sdiff.1 h).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact hM (s2.2.1 h)

lemma xC_spec (wb : Fin m0 → A.W) (S : Finset A.W) (hS : ∀ i, wb i ∈ S) :
    ∀ g ∈ xC A b' b'' wb, g.WellFormed ∧ (∀ w, g.Touches w → w ∈ S) ∧ (∀ o, ¬ g.Queries o) := by
  intro g hg
  unfold xC at hg
  split_ifs at hg with h h1
  · rw [List.mem_singleton] at hg
    subst hg
    refine ⟨trivial, fun w hw => ?_, fun _ h => h⟩
    have : w = wb h.choose := hw
    rw [this]
    exact hS _
  · exact absurd hg List.not_mem_nil
  · exact absurd hg List.not_mem_nil

lemma c0L_all :
    ∀ g ∈ A.g0L ++ xC A b' b'' A.b0L, (g.WellFormed ∧ ∀ w, g.Touches w → w ∈ A.wL ∪ A.wML) ∧
      (∀ o, g.Queries o → o ≠ .stage1) := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact ⟨hA.c0L.1 g hg, hA.c0L.2 g hg⟩
  · obtain ⟨h1, h2, h3⟩ := xC_spec b' b'' hA A.b0L _ (fun i => (b0L_out hA i).1) g hg
    exact ⟨⟨h1, h2⟩, fun o ho => (h3 o ho).elim⟩

lemma c0R_all :
    ∀ g ∈ A.g0R ++ xC A b' b'' A.b0R, (g.WellFormed ∧ ∀ w, g.Touches w → w ∈ A.wR ∪ A.wMR) ∧
      (∀ o, g.Queries o → o ≠ .stage1) := by
  intro g hg
  rcases List.mem_append.1 hg with hg | hg
  · exact ⟨hA.c0R.1 g hg, hA.c0R.2 g hg⟩
  · obtain ⟨h1, h2, h3⟩ := xC_spec b' b'' hA A.b0R _ (fun i => (b0R_out hA i).1) g hg
    exact ⟨⟨h1, h2⟩, fun o ho => (h3 o ho).elim⟩

end Facts

lemma adv_valid (hA : A.Valid .search) : (adv A b' b'').Valid .search := by
  have inl_in : ∀ (x : A.W) (S : Finset A.W) (E : Finset Sc), x ∈ S →
      (Sum.inl x : A.W ⊕ Sc) ∈ S.disjSum E := fun x S E h => Finset.inl_mem_disjSum.2 h
  have s1 := hA.split1
  have s2 := hA.split2
  have e0 : Disjoint (scP 1 ∪ scP 4 ∪ {.inr false}) (scP 0 ∪ scP 3) ∧
      Disjoint (scP 1 ∪ scP 4 ∪ {.inr false}) (scP 2 ∪ scP 5 ∪ {.inr true}) ∧
      Disjoint (scP 0 ∪ scP 3) (scP 2 ∪ scP 5 ∪ {.inr true}) := by decide
  have ansL : ∀ (wb : Fin m0 → A.W) (s : Bool) (S T : Finset A.W) (E F : Finset Sc),
      (∀ i, wb i ∈ S ∪ T) → (Sum.inr s : Sc) ∈ E →
      ansW A b' b'' wb s ∈ S.disjSum E ∪ T.disjSum F := by
    intro wb s S T E F h hs
    unfold ansW
    split_ifs with hd
    · rcases Finset.mem_union.1 (h hd.choose) with h | h
      · exact Finset.mem_union_left _ (inl_in _ _ _ h)
      · exact Finset.mem_union_right _ (inl_in _ _ _ h)
    · exact Finset.mem_union_left _ (Finset.inr_mem_disjSum.2 hs)
  have wL1_in : ∀ x ∈ A.wL1, (Sum.inl x : A.W ⊕ Sc) ∈ (adv A b' b'').wL1 := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨hx, hni⟩ := Finset.mem_sdiff.1 hx
      refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨?_, fun h => ?_⟩)
      · rcases Finset.mem_union.1 hx with h | h
        · exact Finset.mem_union_left _ (inl_in _ _ _ h)
        · exact Finset.mem_union_right _ (inl_in _ _ _ h)
      · obtain ⟨_, _, h⟩ := Finset.mem_image.1 h
        change ansW A b' b'' A.b0L false = Sum.inl x at h
        unfold ansW at h
        split_ifs at h with hd
        exact hni (Finset.mem_image.2 ⟨_, Finset.mem_univ _, Sum.inl_injective h⟩)
    · exact Finset.mem_union_right _ (inl_in _ _ _ hx)
  have wR1_in : ∀ x ∈ A.wR1, (Sum.inl x : A.W ⊕ Sc) ∈ (adv A b' b'').wR1 := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨hx, hni⟩ := Finset.mem_sdiff.1 hx
      refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨?_, fun h => ?_⟩)
      · rcases Finset.mem_union.1 hx with h | h
        · exact Finset.mem_union_left _ (inl_in _ _ _ h)
        · exact Finset.mem_union_right _ (inl_in _ _ _ h)
      · obtain ⟨_, _, h⟩ := Finset.mem_image.1 h
        change ansW A b' b'' A.b0R true = Sum.inl x at h
        unfold ansW at h
        split_ifs at h with hd
        exact hni (Finset.mem_image.2 ⟨_, Finset.mem_univ _, Sum.inl_injective h⟩)
    · exact Finset.mem_union_right _ (inl_in _ _ _ hx)
  have sc1 : ∀ i : Fin 2, (sw 4 i : A.W ⊕ Sc) ∈ (adv A b' b'').wL1 := by
    intro i
    refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _
      (Finset.inr_mem_disjSum.2 (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_scP 4 i)))), fun h => ?_⟩)
    obtain ⟨_, _, h⟩ := Finset.mem_image.1 h
    change ansW A b' b'' A.b0L false = sw 4 i at h
    unfold ansW at h
    split_ifs at h
    cases h
  have sc2 : ∀ i : Fin 2, (sw 5 i : A.W ⊕ Sc) ∈ (adv A b' b'').wR1 := by
    intro i
    refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_union_left _
      (Finset.inr_mem_disjSum.2 (Finset.mem_union_left _ (Finset.mem_union_right _
        (mem_scP 5 i)))), fun h => ?_⟩)
    obtain ⟨_, _, h⟩ := Finset.mem_image.1 h
    change ansW A b' b'' A.b0R true = sw 5 i at h
    unfold ansW at h
    split_ifs at h
    cases h
  have c1Mwf : ∀ θ, ∀ g ∈ A.g1M θ, g.WellFormed := fun θ g hg => ((hA.c1M θ).1 g hg).1
  refine
    { vin_inj := fun a b h => hA.vin_inj (Sum.inl_injective h)
      abort_out := ?_
      split0 := ⟨disj_sum _ _ _ _ hA.split0.1 e0.1, disj_sum _ _ _ _ hA.split0.2.1 e0.2.1,
        disj_sum _ _ _ _ hA.split0.2.2 e0.2.2⟩
      split1 := ⟨sub_sum _ _ _ _ s1.1 (Finset.empty_subset _),
        sub_sum _ _ _ _ s1.2.1 Finset.subset_union_right,
        sub_sum _ _ _ _ s1.2.2.1 (Finset.empty_subset _),
        disj_sum _ _ _ _ s1.2.2.2.1 (Finset.disjoint_empty_left _),
        disj_sum _ _ _ _ s1.2.2.2.2.1 (Finset.disjoint_empty_left _),
        disj_sum _ _ _ _ s1.2.2.2.2.2 (Finset.disjoint_empty_right _)⟩
      split2 := ⟨sub_sum _ _ _ _ s2.1 (Finset.empty_subset _),
        sub_sum _ _ _ _ s2.2.1 (Finset.empty_subset _),
        disj_sum _ _ _ _ s2.2.2 (Finset.disjoint_empty_left _)⟩
      ans0 := ⟨fun a b _ => Subsingleton.elim (α := Fin 1) a b,
        fun a b _ => Subsingleton.elim (α := Fin 1) a b,
        fun _ => ansL _ _ _ _ _ _ hA.ans0.2.2.1
          (Finset.mem_union_right _ (Finset.mem_singleton_self _)),
        fun _ => ansL _ _ _ _ _ _ hA.ans0.2.2.2
          (Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩
      ans1 := ⟨fun a b h => hA.ans1.1 (Sum.inl_injective h),
        fun a b h => hA.ans1.2.1 (Sum.inl_injective h),
        fun j => wL1_in _ (hA.ans1.2.2.1 j), fun j => wR1_in _ (hA.ans1.2.2.2 j)⟩
      c0M := ?_
      c1M := ?_
      c0L := ?_
      c0R := ?_
      c2M := ?_
      c1L := ?_
      c1R := ?_
      noTheta := fun h => ?_ }
  · intro h
    have hab := hA.abort_out
    rw [Finset.mem_union, Finset.mem_union] at h hab
    rcases h with (h | h) | h
    · exact hab (Or.inl (Or.inl (Finset.inl_mem_disjSum.1 h)))
    · exact hab (Or.inl (Or.inr (Finset.inl_mem_disjSum.1 h)))
    · exact hab (Or.inr (Finset.inl_mem_disjSum.1 h))
  · constructor
    · intro g hg
      obtain ⟨g0, hg0, hg⟩ := List.mem_flatMap.1 hg
      exact ⟨(repl_spec b' b'' 0 g0 (hA.c0M.1 g0 hg0).1 g hg).1, fun _ _ => Finset.mem_univ _⟩
    · exact queries_flat b' b'' 0 _ _ (fun g hg => (hA.c0M.1 g hg).1) hA.c0M.2
  · intro θ
    constructor
    · exact circOn_flat b' b'' 0 A.wM _ _ (hA.c1M θ).1 (fun x hx => inl_in _ _ _ hx)
        (fun i => Finset.inr_mem_disjSum.2 (Finset.mem_union_left _ (mem_scP 0 i)))
    · exact queries_flat b' b'' 0 _ _ (c1Mwf θ) (hA.c1M θ).2
  · constructor
    · refine circOn_flat b' b'' 1 (A.wL ∪ A.wML) _ _ (fun g hg => (c0L_all b' b'' hA g hg).1)
        (fun x hx => ?_) (fun i => Finset.mem_union_left _ (Finset.inr_mem_disjSum.2
          (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_scP 1 i)))))
      rcases Finset.mem_union.1 hx with h | h
      · exact Finset.mem_union_left _ (inl_in _ _ _ h)
      · exact Finset.mem_union_right _ (inl_in _ _ _ h)
    · exact queries_flat b' b'' 1 _ _ (fun g hg => (c0L_all b' b'' hA g hg).1.1)
        (fun g hg => (c0L_all b' b'' hA g hg).2)
  · constructor
    · refine circOn_flat b' b'' 2 (A.wR ∪ A.wMR) _ _ (fun g hg => (c0R_all b' b'' hA g hg).1)
        (fun x hx => ?_) (fun i => Finset.mem_union_left _ (Finset.inr_mem_disjSum.2
          (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_scP 2 i)))))
      rcases Finset.mem_union.1 hx with h | h
      · exact Finset.mem_union_left _ (inl_in _ _ _ h)
      · exact Finset.mem_union_right _ (inl_in _ _ _ h)
    · exact queries_flat b' b'' 2 _ _ (fun g hg => (c0R_all b' b'' hA g hg).1.1)
        (fun g hg => (c0R_all b' b'' hA g hg).2)
  · intro θ
    exact circOn_flat b' b'' 3 A.wM' _ _ (hA.c2M θ) (fun x hx => inl_in _ _ _ hx)
      (fun i => Finset.inr_mem_disjSum.2 (mem_scP 3 i))
  · exact circOn_flat b' b'' 4 A.wL1 _ _ hA.c1L wL1_in sc1
  · exact circOn_flat b' b'' 5 A.wR1 _ _ hA.c1R wR1_in sc2
  · obtain ⟨h1, h2⟩ := hA.noTheta h
    exact ⟨congrArg (fun l => l.flatMap (repl b' b'' 0)) h1,
      congrArg (fun l => l.flatMap (repl b' b'' 3)) h2⟩

lemma flat_len {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} (p : Fin 6)
    (L : List (Gate W GOrc (gInLen d) (gOutLen m0 m1))) :
    (L.flatMap (repl b' b'' p)).length ≤ (3 * m0 + 3) * L.length := by
  induction L with
  | nil => simp
  | cons g L ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add_one, add_comm]
    exact add_le_add ih (repl_length b' b'' p g)

lemma xC_len (wb : Fin m0 → A.W) : (xC A b' b'' wb).length ≤ 1 := by
  unfold xC
  split_ifs <;> simp

lemma adv_size : (adv A b' b'').size ≤ (3 * m0 + 3) * (A.size + 2) := by
  have h : ∀ (p : Fin 6) (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1))) (k : ℕ),
      L.length ≤ k → (L.flatMap (repl b' b'' p)).length ≤ (3 * m0 + 3) * k :=
    fun p L k hk => (flat_len b' b'' p L).trans (Nat.mul_le_mul_left _ hk)
  have h1 := h 0 A.g0M _ le_rfl
  have h2 : max ((A.g1M 0).flatMap (repl b' b'' 0)).length
      ((A.g1M 1).flatMap (repl b' b'' 0)).length ≤
      (3 * m0 + 3) * max (A.g1M 0).length (A.g1M 1).length :=
    max_le (h _ _ _ (le_max_left _ _)) (h _ _ _ (le_max_right _ _))
  have h3 := h 1 (A.g0L ++ xC A b' b'' A.b0L) (A.g0L.length + 1)
    (by rw [List.length_append]; exact Nat.add_le_add_left (xC_len b' b'' _) _)
  have h4 := h 2 (A.g0R ++ xC A b' b'' A.b0R) (A.g0R.length + 1)
    (by rw [List.length_append]; exact Nat.add_le_add_left (xC_len b' b'' _) _)
  have h5 : max ((A.g2M 0).flatMap (repl b' b'' 3)).length
      ((A.g2M 1).flatMap (repl b' b'' 3)).length ≤
      (3 * m0 + 3) * max (A.g2M 0).length (A.g2M 1).length :=
    max_le (h _ _ _ (le_max_left _ _)) (h _ _ _ (le_max_right _ _))
  have h6 := h 4 A.g1L _ le_rfl
  have h7 := h 5 A.g1R _ le_rfl
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
    h5) h6) h7).trans (le_of_eq ?_)
  unfold MSAdv.size
  ring

end Adv

/-! ### Samples -/

abbrev Ke (ne n m1 : ℕ) : Type :=
  GL (Fin (n + ne + n)) (ZMod 2) × Bits (Fin n) × Bits (Fin n) × ZMod 2 × ZMod 2 ×
    Bits (Fin m1)

def mk {ne n m0 m1 : ℕ} (k : Ke ne n m1) (b : Bits (Fin m0)) : GSample ne n m0 m1 :=
  (k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, b, k.2.2.2.2.2)

def sampleE (ne n m0 m1 : ℕ) : Ke ne n m1 × Bits (Fin m0) ≃ GSample ne n m0 m1 where
  toFun p := mk p.1 p.2
  invFun ω := ((ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, ω.2.2.2.2.2.2), ω.2.2.2.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma avg_split {ne n m0 m1 : ℕ} (f : GSample ne n m0 m1 → ℝ) :
    avg f = avg fun k : Ke ne n m1 => avg fun b : Bits (Fin m0) => f (mk k b) := by
  have h : ∑ ω, f ω = ∑ k : Ke ne n m1, ∑ b : Bits (Fin m0), f (mk k b) := by
    rw [← Equiv.sum_comp (sampleE ne n m0 m1) f, Fintype.sum_prod_type]
    rfl
  have c : Fintype.card (GSample ne n m0 m1) =
      Fintype.card (Ke ne n m1) * Fintype.card (Bits (Fin m0)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (sampleE ne n m0 m1)]
  unfold avg
  rw [h, c, ← Finset.mul_sum, Nat.cast_mul, mul_inv, mul_assoc]

lemma avg_const' {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

lemma avg_mono {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x))
    (inv_nonneg.2 (Nat.cast_nonneg _))

lemma avg_bit (f : Bits (Fin 1) → ℝ) : avg f = (f (fun _ => 0) + f (fun _ => 1)) / 2 := by
  unfold avg
  have h : ∑ b : Bits (Fin 1), f b = ∑ z : ZMod 2, f (fun _ => z) :=
    (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)).symm (fun z => f (fun _ => z)) f
      (fun _ => rfl)).symm
  have c : Fintype.card (Bits (Fin 1)) = 2 := by simp
  have u : ∑ z : ZMod 2, f (fun _ => z) = f (fun _ => 0) + f (fun _ => 1) :=
    Fin.sum_univ_two (fun z : Fin 2 => f (fun _ => z))
  rw [h, c, u]
  push_cast
  ring

/-! ### The run -/

section Run

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1) (b' b'' : Bits (Fin m0))

noncomputable def G0 : Bits (Fin ne ⊕ (A.W ⊕ Sc)) → ℂ :=
  fun f => if ∀ s : Sc, f (.inr (.inr s)) = 0 then 1 else 0

lemma G0_good : Good (G0 A) := by
  constructor
  · intro f g h
    have : ∀ s : Sc, f (.inr (.inr s)) = g (.inr (.inr s)) := fun s => by
      refine h _ (fun j e => ?_)
      cases j with
      | inl j => exact Sum.inl_ne_inr e
      | inr w => exact Sum.inl_ne_inr (Sum.inr_injective e)
    unfold G0
    simp only [this]
  · intro f hf p i
    unfold G0 at hf
    split_ifs at hf with h
    · exact h _
    · exact absurd rfl hf

def pick (z : ZMod 2) : Bits (Fin m0) := if z = 0 then b' else b''

lemma orcRel (k : Ke ne n m1) (z : ZMod 2) :
    OrcRel b' b'' (gOrc .search (mk k (pick b' b'' z))) (gOrc .search (mk k (fun _ : Fin 1 => z)))
      z := by
  refine ⟨rfl, rfl, rfl, fun q => ?_⟩
  refine ⟨cosetMem k.1 k.2.1 k.2.2.1 0 q, Classical.dec _, ?_, ?_⟩
  · show encOpt _ = encOpt _
    congr 1
  · show encOpt _ = encOpt _
    congr 1

lemma init_adv (k : Ke ne n m1) (z : ZMod 2) (c : Bits (Fin m0)) :
    (adv A b' b'').init (mk k (fun _ => z)) = Em (G0 A) (A.init (mk k c)) := by
  classical
  funext f
  have h : (∀ w : A.W ⊕ Sc, (∀ j, (Sum.inl (A.vin j) : A.W ⊕ Sc) ≠ w) → f (.inr w) = 0) ↔
      (∀ w : A.W, (∀ j, A.vin j ≠ w) → f (.inr (.inl w)) = 0) ∧
        ∀ s : Sc, f (.inr (.inr s)) = 0 := by
    constructor
    · intro h
      exact ⟨fun w hw => h _ (fun j e => hw j (Sum.inl_injective e)),
        fun s => h _ (fun _ e => Sum.inl_ne_inr e)⟩
    · rintro ⟨h1, h2⟩ w hw
      cases w with
      | inl w => exact h1 w (fun j e => hw j (congrArg Sum.inl e))
      | inr s => exact h2 s
  show anchorVec ne n n k.1 k.2.1 k.2.2.1
        (fun j => f (.inl j), fun j => f (.inr (.inl (A.vin j)))) *
      (if (∀ w : A.W ⊕ Sc, (∀ j, (Sum.inl (A.vin j) : A.W ⊕ Sc) ≠ w) → f (.inr w) = 0)
        then 1 else 0) =
    (anchorVec ne n n k.1 k.2.1 k.2.2.1
        (fun j => f (.inl j), fun j => f (.inr (.inl (A.vin j)))) *
      (if (∀ w : A.W, (∀ j, A.vin j ≠ w) → f (.inr (.inl w)) = 0) then 1 else 0)) *
    (if ∀ s : Sc, f (.inr (.inr s)) = 0 then 1 else 0)
  rw [mul_assoc]
  congr 1
  simp only [h]
  split_ifs <;> simp_all

lemma gmat_flat (p : Fin 6) (k : Ke ne n m1) (z : ZMod 2)
    (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)))
    (hL : ∀ g ∈ L, g.WellFormed) (ψ : Bits (Fin ne ⊕ A.W) → ℂ) :
    (adv A b' b'').gmat (gOrc .search (mk k (fun _ => z))) (L.flatMap (repl b' b'' p)) *ᵥ
        Em (G0 A) ψ =
      Em (G0 A) (A.gmat (gOrc .search (mk k (pick b' b'' z))) L *ᵥ ψ) :=
  repl_circ b' b'' _ _ p z (orcRel b' b'' k z) L hL (G0 A) (G0_good A) ψ

variable {A} (hA : A.Valid .search)
include hA

/-- `𝒜⁰_M` never sees the stage values. -/
lemma afterM0_const (k : Ke ne n m1) (b c : Bits (Fin m0)) :
    A.afterM0 .search (mk k b) = A.afterM0 .search (mk k c) := by
  have e : A.gmat (gOrc .search (mk k b)) A.g0M = A.gmat (gOrc .search (mk k c)) A.g0M := by
    unfold MSAdv.gmat
    have : ∀ L : List (Gate (Fin ne ⊕ A.W) GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)),
        (∀ g ∈ L, g.mat (gOrc .search (mk k b)) = g.mat (gOrc .search (mk k c))) →
        circMat (gOrc .search (mk k b)) L = circMat (gOrc .search (mk k c)) L := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons g L ih =>
        intro h
        rw [QubitTracking.Dev.C.circMat_cons, QubitTracking.Dev.C.circMat_cons,
          ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), h g List.mem_cons_self]
    refine this _ (fun g hg => ?_)
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    have hq := hA.c0M.2 g0 hg0
    cases g0 with
    | one c U => rfl
    | two c₁ c₂ U => rfl
    | query o inp out =>
      rcases hq o rfl with rfl | rfl <;> rfl
  funext f
  show (if f (.inr A.abortW) = 0 then
      (A.gmat (gOrc .search (mk k b)) A.g0M *ᵥ A.init (mk k b)) f else 0) =
    (if f (.inr A.abortW) = 0 then
      (A.gmat (gOrc .search (mk k c)) A.g0M *ᵥ A.init (mk k c)) f else 0)
  rw [e]
  rfl

lemma afterM0_adv (k : Ke ne n m1) (z : ZMod 2) :
    (adv A b' b'').afterM0 .search (mk k (fun _ => z)) =
      Em (G0 A) (A.afterM0 .search (mk k (pick b' b'' z))) := by
  have h := gmat_flat A b' b'' 0 k z A.g0M (fun g hg => (hA.c0M.1 g hg).1)
    (A.init (mk k (pick b' b'' z)))
  funext f
  show (if f (.inr (.inl A.abortW)) = 0 then
      ((adv A b' b'').gmat (gOrc .search (mk k (fun _ => z))) (A.g0M.flatMap (repl b' b'' 0)) *ᵥ
        (adv A b' b'').init (mk k (fun _ => z))) f else 0) =
    (if f (.inr (.inl A.abortW)) = 0 then
      (A.gmat (gOrc .search (mk k (pick b' b'' z))) A.g0M *ᵥ A.init (mk k (pick b' b'' z)))
        (f ∘ rho) else 0) * G0 A f
  rw [init_adv A b' b'' k z (pick b' b'' z), h]
  split_ifs
  · rfl
  · rw [zero_mul]

lemma beforeSplit_adv (k : Ke ne n m1) (z : ZMod 2) :
    (adv A b' b'').beforeSplit .search (mk k (fun _ => z)) =
      Em (G0 A) (A.beforeSplit .search (mk k (pick b' b'' z))) := by
  have h := gmat_flat A b' b'' 0 k z (A.g1M 0) (fun g hg => ((hA.c1M 0).1 g hg).1)
    (A.afterM0 .search (mk k (pick b' b'' z)))
  show (adv A b' b'').gmat (gOrc .search (mk k (fun _ => z)))
      ((A.g1M 0).flatMap (repl b' b'' 0)) *ᵥ
        (adv A b' b'').afterM0 .search (mk k (fun _ => z)) = _
  rw [afterM0_adv b' b'' hA]
  exact h

end Run

/-! ### Sums over the new wires -/

lemma sum_ext {α β M : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [AddCommMonoid M] (ρ : α → β) (hρ : Function.Injective ρ) (F : Bits β → M)
    (hF : ∀ f, F f ≠ 0 → ∀ i, (∀ a, ρ a ≠ i) → f i = 0) :
    ∑ f, F f = ∑ g : Bits α, F (ext' ρ g 0) := by
  have hinj : Function.Injective (fun g : Bits α => ext' ρ g 0) := fun a b hab => by
    rw [← ext'_comp hρ a 0, ← ext'_comp hρ b 0]
    exact congrArg (· ∘ ρ) hab
  rw [← Finset.sum_image (f := F) (g := fun g : Bits α => ext' ρ g 0) (s := Finset.univ)
    (fun a _ b _ h => hinj h)]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun f _ hf => ?_)).symm
  by_contra hc
  refine hf (Finset.mem_image.2 ⟨f ∘ ρ, Finset.mem_univ _, ?_⟩)
  exact ext'_eq_of hρ 0 f (fun i hi => (hF f hc i hi).symm)

section Sums

variable {ne : ℕ} {W : Type} [Fintype W] [DecidableEq W]

lemma G0_ext (g : Bits (Fin ne ⊕ W)) (s : Sc) :
    ext' (rho : Fin ne ⊕ W → Fin ne ⊕ (W ⊕ Sc)) g 0 (.inr (.inr s)) = 0 := by
  rw [ext'_off]
  · rfl
  · intro j e
    cases j with
    | inl j => exact Sum.inl_ne_inr e
    | inr w => exact Sum.inl_ne_inr (Sum.inr_injective e)

lemma off_range (f : Bits (Fin ne ⊕ (W ⊕ Sc))) (h : ∀ s : Sc, f (.inr (.inr s)) = 0)
    (i : Fin ne ⊕ (W ⊕ Sc)) (hi : ∀ a : Fin ne ⊕ W, rho a ≠ i) : f i = 0 := by
  rcases i with i | w | s
  · exact absurd rfl (hi (.inl i))
  · exact absurd rfl (hi (.inr w))
  · exact h s

/-- Sums of two-vector expressions over the new wires, for a fixed anchor value. -/
lemma sum_slice {M : Type} [AddCommMonoid M] (F : Bits (W ⊕ Sc) → M)
    (hF : ∀ w, F w ≠ 0 → ∀ s : Sc, w (.inr s) = 0) :
    ∑ w, F w = ∑ v : Bits W, F (ext' (Sum.inl : W → W ⊕ Sc) v 0) := by
  refine sum_ext Sum.inl Sum.inl_injective F (fun f hf i hi => ?_)
  cases i with
  | inl w => exact absurd rfl (hi w)
  | inr s => exact hF f hf s

end Sums

end QubitTracking.Dev.Q713I
end

section
/-! Lemma 6.20 from Lemma 6.16: the estimates. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713I

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore

/-! ### Unitarity and anchor slices -/

section Iso

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1)

lemma gate_iso {ι κ : Type} [Fintype ι] [DecidableEq ι] {inL outL : κ → ℕ}
    (orc : OracleAssign κ inL outL) (g : Gate ι κ inL outL) (hg : g.WellFormed) :
    Iso (g.mat orc) :=
  iso_of_conjTranspose_mul _
    (Matrix.mem_unitaryGroup_iff'.1 (gate_mat_unitary orc g hg))

lemma wf_inr {ι ι' κ : Type} {inL outL : κ → ℕ} (g : Gate ι κ inL outL) (hg : g.WellFormed) :
    (g.map (Sum.inr : ι → ι' ⊕ ι)).WellFormed := by
  cases g with
  | one c U => trivial
  | two c₁ c₂ U => exact fun e => hg (Sum.inr_injective e)
  | query k inp out =>
    have e : Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out) =
        (Sum.inr : ι → ι' ⊕ ι) ∘ Sum.elim inp out := by
      funext x
      cases x <;> rfl
    show Function.Injective (Sum.elim (Sum.inr ∘ inp) (Sum.inr ∘ out))
    rw [e]
    exact Sum.inr_injective.comp hg

lemma circ_normSq (orc : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen m0 m1))
    (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)))
    (hL : ∀ g ∈ L, g.WellFormed) (ψ : Bits (Fin ne ⊕ A.W) → ℂ) :
    normSq (A.gmat orc L *ᵥ ψ) = normSq ψ := by
  unfold MSAdv.gmat
  induction L generalizing ψ with
  | nil => rw [List.map_nil, circMat_nil', one_mulVec]
  | cons g L ih =>
    rw [List.map_cons, QubitTracking.Dev.C.circMat_cons, ← mulVec_mulVec,
      ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)),
      gate_iso _ _ (wf_inr g (hL g List.mem_cons_self))]

/-- The slice of a vector at anchor value `x`. -/
def slc {α β : Type} (χ : Bits (α ⊕ β) → ℂ) (x : Bits α) : Bits β → ℂ :=
  fun w => χ (Sum.elim x w)

lemma sum_slc {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (F : Bits (α ⊕ β) → ℝ) : ∑ f, F f = ∑ x : Bits α, ∑ w : Bits β, F (Sum.elim x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β (ZMod 2)).symm _ _
    (fun _ => rfl)).symm

lemma normSq_slc {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (χ : Bits (α ⊕ β) → ℂ) : normSq χ = ∑ x : Bits α, normSq (slc χ x) :=
  sum_slc (fun f => Complex.normSq (χ f))

/-! ### Moving the final NOT to the end -/

lemma not_commute (orc : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen m0 m1))
    (L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)))
    (b' b'' : Bits (Fin m0)) (wb : Fin m0 → A.W)
    (h : ∀ i, ∀ g ∈ L, ¬ g.Touches (wb i)) :
    Commute (A.gmat orc L) (A.gmat orc (xC A b' b'' wb)) := by
  unfold xC
  split_ifs with hd hb
  swap
  · exact Commute.one_right _
  swap
  · exact Commute.one_right _
  have e : A.gmat orc [notG (wb hd.choose)] =
      (notG (Sum.inr (wb hd.choose) : Fin ne ⊕ A.W) :
        Gate (Fin ne ⊕ A.W) GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)).mat orc := by
    show circMat orc [_] = _
    rw [QubitTracking.Dev.C.circMat_cons, circMat_nil', Matrix.one_mul]
    rfl
  rw [e]
  unfold MSAdv.gmat
  have : ∀ g ∈ L, ¬ g.Touches (wb hd.choose) := h _
  clear h e
  induction L with
  | nil => exact Commute.one_left _
  | cons g L ih =>
    rw [List.map_cons, QubitTracking.Dev.C.circMat_cons]
    refine Commute.mul_left (ih (fun x hx => this x (List.mem_cons_of_mem _ hx))) ?_
    refine (gate_loc orc _).commute (gate_loc orc _) (fun i hi hi' => ?_)
    change i = Sum.inr (wb hd.choose) at hi'
    subst hi'
    refine this g List.mem_cons_self ?_
    cases g with
    | one c U => exact Sum.inr_injective hi
    | two c₁ c₂ U => exact hi.imp (Sum.inr_injective ·) (Sum.inr_injective ·)
    | query k inp out =>
      exact hi.imp (fun ⟨j, e⟩ => ⟨j, Sum.inr_injective e⟩)
        (fun ⟨j, e⟩ => ⟨j, Sum.inr_injective e⟩)

open Classical in
/-- What the final NOT adds to a basis label. -/
noncomputable def eX (b' b'' : Bits (Fin m0)) (wb : Fin m0 → A.W) : Bits (Fin ne ⊕ A.W) :=
  fun w => if h : Diff b' b'' then (if w = .inr (wb h.choose) then b' h.choose else 0) else 0

lemma xC_apply (orc : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen m0 m1))
    (b' b'' : Bits (Fin m0)) (wb : Fin m0 → A.W) (ψ : Bits (Fin ne ⊕ A.W) → ℂ) :
    A.gmat orc (xC A b' b'' wb) *ᵥ ψ = fun f => ψ (f + eX A b' b'' wb) := by
  classical
  have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  unfold xC
  split_ifs with hd hb
  · have e : A.gmat orc [notG (wb hd.choose)] =
        (notG (Sum.inr (wb hd.choose) : Fin ne ⊕ A.W) :
          Gate (Fin ne ⊕ A.W) GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)).mat orc := by
      show circMat orc [_] = _
      rw [QubitTracking.Dev.C.circMat_cons, circMat_nil', Matrix.one_mul]
      rfl
    rw [e, not_apply]
    funext f
    congr 1
    funext w
    simp only [Pi.add_apply, eX, dif_pos hd, hb]
  · have h0 : b' hd.choose = 0 := (two _).resolve_right hb
    show circMat orc [] *ᵥ ψ = _
    rw [circMat_nil', one_mulVec]
    funext f
    congr 1
    funext w
    simp only [Pi.add_apply, eX, dif_pos hd, h0, ite_self, add_zero]
  · show circMat orc [] *ᵥ ψ = _
    rw [circMat_nil', one_mulVec]
    funext f
    congr 1
    funext w
    simp only [Pi.add_apply, eX, dif_neg hd, add_zero]

end Iso

/-! ### The winning probability -/

open Classical in
noncomputable def winT {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1) (ω : GSample ne n m0 m1) : ℝ :=
  ∑ f : Bits (Fin ne ⊕ A.W),
    if (∀ j, f (Sum.inr (A.b0L j)) = ω.2.2.2.2.2.1 j ∧ f (Sum.inr (A.b0R j)) = ω.2.2.2.2.2.1 j) ∧
        (∀ j, f (Sum.inr (A.b1L j)) = ω.2.2.2.2.2.2 j ∧ f (Sum.inr (A.b1R j)) = ω.2.2.2.2.2.2 j)
    then Complex.normSq (A.finalSt .search ω f) else 0

lemma winProb_eq {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1) :
    A.winProb .search = avg fun ω => winT A ω := rfl

section Prob

variable {ne n m0 m1 : ℕ} {A : MSAdv ne n m0 m1} (b' b'' : Bits (Fin m0))
  (hA : A.Valid .search)
include hA

set_option maxHeartbeats 3000000 in
lemma finalSt_adv (k : Ke ne n m1) (z : ZMod 2) :
    (adv A b' b'').finalSt .search (mk k (fun _ => z)) =
      Em (G0 A) (fun f => A.finalSt .search (mk k (pick b' b'' z))
        (f + eX A b' b'' A.b0R + eX A b' b'' A.b0L)) := by
  set ω := mk k (pick b' b'' z) with hω
  set orc := gOrc .search ω with horc
  set bs := A.beforeSplit .search ω with hbs
  have w0L : ∀ g ∈ A.g0L ++ xC A b' b'' A.b0L, g.WellFormed :=
    fun g hg => (c0L_all b' b'' hA g hg).1.1
  have w0R : ∀ g ∈ A.g0R ++ xC A b' b'' A.b0R, g.WellFormed :=
    fun g hg => (c0R_all b' b'' hA g hg).1.1
  have w2 : ∀ g ∈ A.g2M 1, g.WellFormed := fun g hg => (hA.c2M 1 g hg).1
  have w1L : ∀ g ∈ A.g1L, g.WellFormed := fun g hg => (hA.c1L g hg).1
  have w1R : ∀ g ∈ A.g1R, g.WellFormed := fun g hg => (hA.c1R g hg).1
  have step : (adv A b' b'').finalSt .search (mk k (fun _ => z)) =
      Em (G0 A) (A.gmat orc A.g1R *ᵥ (A.gmat orc A.g1L *ᵥ (A.gmat orc (A.g2M 1) *ᵥ
        (A.gmat orc (A.g0R ++ xC A b' b'' A.b0R) *ᵥ
          (A.gmat orc (A.g0L ++ xC A b' b'' A.b0L) *ᵥ bs))))) := by
    set o' : OracleAssign GOrc (gInLen (n + ne + n)) (gOutLen 1 m1) :=
      gOrc .search (mk k (fun _ => z)) with ho'
    have e5 := gmat_flat A b' b'' 5 k z _ w1R
    have e4 := gmat_flat A b' b'' 4 k z _ w1L
    have e3 := gmat_flat A b' b'' 3 k z _ w2
    have e2 := gmat_flat A b' b'' 2 k z _ w0R
    have e1 := gmat_flat A b' b'' 1 k z _ w0L
    rw [← ho', ← hω, ← horc] at e1 e2 e3 e4 e5
    have e0 := beforeSplit_adv b' b'' hA k z
    rw [← hω, ← hbs] at e0
    show (adv A b' b'').gmat o' (A.g1R.flatMap (repl b' b'' 5)) *ᵥ
      ((adv A b' b'').gmat o' (A.g1L.flatMap (repl b' b'' 4)) *ᵥ
        ((adv A b' b'').gmat o' ((A.g2M 1).flatMap (repl b' b'' 3)) *ᵥ
          ((adv A b' b'').gmat o' ((A.g0R ++ xC A b' b'' A.b0R).flatMap (repl b' b'' 2)) *ᵥ
            ((adv A b' b'').gmat o' ((A.g0L ++ xC A b' b'' A.b0L).flatMap (repl b' b'' 1)) *ᵥ
              (adv A b' b'').beforeSplit .search (mk k (fun _ => z)))))) = _
    exact (congrArg (fun v => (adv A b' b'').gmat o' (A.g1R.flatMap (repl b' b'' 5)) *ᵥ
      ((adv A b' b'').gmat o' (A.g1L.flatMap (repl b' b'' 4)) *ᵥ
        ((adv A b' b'').gmat o' ((A.g2M 1).flatMap (repl b' b'' 3)) *ᵥ
          ((adv A b' b'').gmat o' ((A.g0R ++ xC A b' b'' A.b0R).flatMap (repl b' b'' 2)) *ᵥ
            ((adv A b' b'').gmat o' ((A.g0L ++ xC A b' b'' A.b0L).flatMap (repl b' b'' 1)) *ᵥ
              v))))) e0).trans (by erw [e1, e2, e3, e4, e5])
  rw [step]
  congr 1
  have app : ∀ a x : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)),
      A.gmat orc (a ++ x) = A.gmat orc x * A.gmat orc a := by
    intro a x
    unfold MSAdv.gmat
    rw [List.map_append, circMat_append]
  have fin : A.finalSt .search ω = A.gmat orc A.g1R *ᵥ (A.gmat orc A.g1L *ᵥ
      (A.gmat orc (A.g2M 1) *ᵥ (A.gmat orc A.g0R *ᵥ (A.gmat orc A.g0L *ᵥ bs)))) := rfl
  set XL := A.gmat orc (xC A b' b'' A.b0L) with hXL
  set XR := A.gmat orc (xC A b' b'' A.b0R) with hXR
  have cL : ∀ L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)),
      (∀ i, ∀ g ∈ L, ¬ g.Touches (A.b0L i)) → Commute (A.gmat orc L) XL :=
    fun L h => not_commute A orc L b' b'' A.b0L h
  have cR : ∀ L : List (Gate A.W GOrc (gInLen (n + ne + n)) (gOutLen m0 m1)),
      (∀ i, ∀ g ∈ L, ¬ g.Touches (A.b0R i)) → Commute (A.gmat orc L) XR :=
    fun L h => not_commute A orc L b' b'' A.b0R h
  have c1 : Commute (A.gmat orc A.g0R) XL := cL _ fun i g hg ht =>
    (b0L_out hA i).2.1 ((hA.c0R.1 g hg).2 _ ht)
  have c2 : Commute (A.gmat orc (A.g2M 1)) XL := cL _ fun i g hg ht =>
    (b0L_out hA i).2.2.1 ((hA.c2M 1 g hg).2 _ ht)
  have c3 : Commute (A.gmat orc A.g1L) XL := cL _ fun i g hg ht =>
    (b0L_out hA i).2.2.2.1 ((hA.c1L g hg).2 _ ht)
  have c4 : Commute (A.gmat orc A.g1R) XL := cL _ fun i g hg ht =>
    (b0L_out hA i).2.2.2.2 ((hA.c1R g hg).2 _ ht)
  have d2 : Commute (A.gmat orc (A.g2M 1)) XR := cR _ fun i g hg ht =>
    (b0R_out hA i).2.2.1 ((hA.c2M 1 g hg).2 _ ht)
  have d3 : Commute (A.gmat orc A.g1L) XR := cR _ fun i g hg ht =>
    (b0R_out hA i).2.2.2.1 ((hA.c1L g hg).2 _ ht)
  have d4 : Commute (A.gmat orc A.g1R) XR := cR _ fun i g hg ht =>
    (b0R_out hA i).2.2.2.2 ((hA.c1R g hg).2 _ ht)
  have main : A.gmat orc A.g1R * (A.gmat orc A.g1L * (A.gmat orc (A.g2M 1) *
        ((XR * A.gmat orc A.g0R) * (XL * A.gmat orc A.g0L)))) =
      (XR * XL) * (A.gmat orc A.g1R * (A.gmat orc A.g1L * (A.gmat orc (A.g2M 1) *
        (A.gmat orc A.g0R * A.gmat orc A.g0L)))) := by
    have s1 : (XR * A.gmat orc A.g0R) * (XL * A.gmat orc A.g0L) =
        (XR * XL) * (A.gmat orc A.g0R * A.gmat orc A.g0L) := by
      rw [mul_assoc, ← mul_assoc (A.gmat orc A.g0R), c1.eq, mul_assoc, ← mul_assoc]
    have k2 : Commute (A.gmat orc (A.g2M 1)) (XR * XL) := d2.mul_right c2
    have k3 : Commute (A.gmat orc A.g1L) (XR * XL) := d3.mul_right c3
    have k4 : Commute (A.gmat orc A.g1R) (XR * XL) := d4.mul_right c4
    rw [s1, k2.left_comm, k3.left_comm, k4.left_comm]
  rw [app, app, ← hXL, ← hXR]
  have := congrArg (fun M => M *ᵥ bs) main
  simp only [← mulVec_mulVec] at this ⊢
  rw [this, ← fin, hXL, hXR, xC_apply, xC_apply]

lemma winT_adv (k : Ke ne n m1) (z : ZMod 2) (hd : Diff b' b'') :
    winT A (mk k (pick b' b'' z)) ≤ winT (adv A b' b'') (mk k (fun _ => z)) := by
  classical
  set i := hd.choose with hi
  have hne : b' i ≠ b'' i := hd.choose_spec
  set fin := A.finalSt .search (mk k (pick b' b'' z)) with hfin
  set e : Bits (Fin ne ⊕ A.W) := eX A b' b'' A.b0R + eX A b' b'' A.b0L with he
  have hLR : A.b0L i ≠ A.b0R i := fun h =>
    (b0L_out hA i).2.1 (h ▸ (b0R_out hA i).1)
  have heL : e (.inr (A.b0L i)) = b' i := by
    simp only [he, Pi.add_apply, eX, dif_pos hd, ← hi]
    simp [hLR, hLR.symm]
  have heR : e (.inr (A.b0R i)) = b' i := by
    simp only [he, Pi.add_apply, eX, dif_pos hd, ← hi]
    simp [hLR, hLR.symm]
  have hb1L : ∀ j, e (.inr (A.b1L j)) = 0 := by
    intro j
    have h1 : A.b1L j ≠ A.b0L i := fun h => (b0L_out hA i).2.2.2.1 (h ▸ hA.ans1.2.2.1 j)
    have h2 : A.b1L j ≠ A.b0R i := fun h => (b0R_out hA i).2.2.2.1 (h ▸ hA.ans1.2.2.1 j)
    simp only [he, Pi.add_apply, eX, dif_pos hd, ← hi]
    rw [if_neg (fun h => h2 (Sum.inr_injective h)), if_neg (fun h => h1 (Sum.inr_injective h)),
      add_zero]
  have hb1R : ∀ j, e (.inr (A.b1R j)) = 0 := by
    intro j
    have h1 : A.b1R j ≠ A.b0L i := fun h => (b0L_out hA i).2.2.2.2 (h ▸ hA.ans1.2.2.2 j)
    have h2 : A.b1R j ≠ A.b0R i := fun h => (b0R_out hA i).2.2.2.2 (h ▸ hA.ans1.2.2.2 j)
    simp only [he, Pi.add_apply, eX, dif_pos hd, ← hi]
    rw [if_neg (fun h => h2 (Sum.inr_injective h)), if_neg (fun h => h1 (Sum.inr_injective h)),
      add_zero]
  have char : ∀ g : Bits (Fin ne ⊕ A.W), g + e + e = g := fun g => by
    funext w
    simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hF : (adv A b' b'').finalSt .search (mk k (fun _ => z)) =
      Em (G0 A) (fun f => fin (f + e)) := by
    rw [finalSt_adv b' b'' hA]
    congr 1
    funext f
    rw [he, ← add_assoc]
  set P : Bits (Fin ne ⊕ (A.W ⊕ Sc)) → Prop := fun f =>
    (∀ _j : Fin 1, f (.inr (ansW A b' b'' A.b0L false)) = z ∧
        f (.inr (ansW A b' b'' A.b0R true)) = z) ∧
      (∀ j, f (.inr (.inl (A.b1L j))) = k.2.2.2.2.2 j ∧
        f (.inr (.inl (A.b1R j))) = k.2.2.2.2.2 j) with hP
  have h1 : winT (adv A b' b'') (mk k (fun _ => z)) =
      ∑ f : Bits (Fin ne ⊕ (A.W ⊕ Sc)),
        if P f then Complex.normSq (Em (G0 A) (fun f => fin (f + e)) f) else 0 := by
    unfold winT
    rw [hF]
    exact Finset.sum_congr rfl (fun f _ => if_congr Iff.rfl rfl rfl)
  have h2 : winT (adv A b' b'') (mk k (fun _ => z)) =
      ∑ g : Bits (Fin ne ⊕ A.W),
        if P (ext' rho g 0) then Complex.normSq (fin (g + e)) else 0 := by
    rw [h1, sum_ext (rho : Fin ne ⊕ A.W → Fin ne ⊕ (A.W ⊕ Sc)) rho_inj]
    · refine Finset.sum_congr rfl (fun g _ => ?_)
      have hG : G0 A (ext' rho g 0) = 1 := if_pos (G0_ext g)
      unfold Em
      rw [hG, mul_one, ext'_comp rho_inj]
    · intro f hf a ha
      split_ifs at hf with hp
      · have hG : G0 A f ≠ 0 := fun h => hf (by unfold Em; rw [h, mul_zero, map_zero])
        unfold G0 at hG
        split_ifs at hG with h
        · exact off_range f h a ha
        · exact absurd rfl hG
      · exact absurd rfl hf
  have h3 : winT (adv A b' b'') (mk k (fun _ => z)) =
      ∑ g : Bits (Fin ne ⊕ A.W),
        if P (ext' rho (g + e) 0) then Complex.normSq (fin g) else 0 := by
    have inv : Function.Involutive (fun g : Bits (Fin ne ⊕ A.W) => g + e) := char
    rw [h2]
    refine Fintype.sum_equiv (inv.toPerm _) _ _ (fun g => ?_)
    show _ = if P (ext' rho (g + e + e) 0) then Complex.normSq (fin (g + e)) else 0
    rw [char]
  rw [h3]
  unfold winT
  refine Finset.sum_le_sum (fun g _ => ?_)
  by_cases hw : (∀ j, g (Sum.inr (A.b0L j)) = pick b' b'' z j ∧
        g (Sum.inr (A.b0R j)) = pick b' b'' z j) ∧
      (∀ j, g (Sum.inr (A.b1L j)) = k.2.2.2.2.2 j ∧ g (Sum.inr (A.b1R j)) = k.2.2.2.2.2 j)
  swap
  · rw [if_neg (show ¬ ((∀ j, g (Sum.inr (A.b0L j)) = (mk (m0 := m0) k (pick b' b'' z)).2.2.2.2.2.1 j ∧
        g (Sum.inr (A.b0R j)) = (mk (m0 := m0) k (pick b' b'' z)).2.2.2.2.2.1 j) ∧
      (∀ j, g (Sum.inr (A.b1L j)) = (mk (m0 := m0) k (pick b' b'' z)).2.2.2.2.2.2 j ∧
        g (Sum.inr (A.b1R j)) = (mk (m0 := m0) k (pick b' b'' z)).2.2.2.2.2.2 j)) from hw)]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl
  have hz : pick b' b'' z i + b' i = z := by
    have : ∀ z x y : ZMod 2, x ≠ y → (if z = 0 then x else y) + x = z := by decide
    have e' : pick b' b'' z i = if z = 0 then b' i else b'' i := by
      unfold pick
      split_ifs <;> rfl
    rw [e']
    exact this _ _ _ hne
  have ev : ∀ x : A.W, ext' (rho : Fin ne ⊕ A.W → Fin ne ⊕ (A.W ⊕ Sc)) (g + e) 0
      (.inr (.inl x)) = g (.inr x) + e (.inr x) := fun x =>
    ext'_at rho_inj (g + e) 0 (.inr x)
  have aL : ansW A b' b'' A.b0L false = .inl (A.b0L i) := dif_pos hd
  have aR : ansW A b' b'' A.b0R true = .inl (A.b0R i) := dif_pos hd
  have hPg : P (ext' rho (g + e) 0) := by
    refine ⟨fun _ => ?_, fun j => ?_⟩
    · rw [aL, aR, ev, ev, heL, heR, (hw.1 i).1, (hw.1 i).2]
      exact ⟨hz, hz⟩
    · rw [ev, ev, hb1L, hb1R, add_zero, add_zero]
      exact hw.2 j
  rw [if_pos hPg]
  split_ifs
  · exact le_rfl
  · exact Complex.normSq_nonneg _

end Prob

/-! ### The averaged quantities -/

section Avg

variable {ne n m0 m1 : ℕ} (A : MSAdv ne n m0 m1)

noncomputable def psi (k : Ke ne n m1) (b : Bits (Fin m0)) : Bits (Fin ne ⊕ A.W) → ℂ :=
  A.beforeSplit .search (mk k b)

noncomputable def Nk (k : Ke ne n m1) : ℝ := normSq (A.afterM0 .search (mk k (0 : Bits (Fin m0))))

noncomputable def Wb (b : Bits (Fin m0)) : ℝ := avg fun k : Ke ne n m1 => winT A (mk k b)

noncomputable def eps (b : Bits (Fin m0)) : ℝ := 1 - Wb A b / A.notAbortProb .search

noncomputable def Qk (k : Ke ne n m1) (b c : Bits (Fin m0)) : ℝ :=
  ∑ x : Bits (Fin ne),
    Complex.normSq (inner' (slc (psi A k b) x) (slc (psi A k c) x)) / normSq (slc (psi A k b) x)

noncomputable def Lq (b c : Bits (Fin m0)) : ℝ :=
  (avg fun k : Ke ne n m1 => Qk A k b c) / A.notAbortProb .search

variable {A} (hA : A.Valid .search)
include hA

lemma normSq_afterM0 (k : Ke ne n m1) (b : Bits (Fin m0)) :
    normSq (A.afterM0 .search (mk k b)) = Nk A k := by
  unfold Nk
  rw [afterM0_const hA k b 0]

lemma notAbort_eq : A.notAbortProb .search = avg fun k : Ke ne n m1 => Nk A k := by
  unfold MSAdv.notAbortProb
  rw [avg_split]
  congr 1
  funext k
  simp only [normSq_afterM0 hA]
  exact avg_const' _

lemma winProb_split :
    A.winProb .search = avg fun b : Bits (Fin m0) => Wb A b := by
  rw [winProb_eq, avg_split]
  unfold avg Wb avg
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

lemma winT_le (k : Ke ne n m1) (b : Bits (Fin m0)) : winT A (mk k b) ≤ Nk A k := by
  classical
  have h : normSq (A.finalSt .search (mk k b)) = Nk A k := by
    unfold MSAdv.finalSt MSAdv.beforeSplit
    rw [circ_normSq A _ _ (fun g hg => (hA.c1R g hg).1),
      circ_normSq A _ _ (fun g hg => (hA.c1L g hg).1),
      circ_normSq A _ _ (fun g hg => (hA.c2M _ g hg).1),
      circ_normSq A _ _ (fun g hg => (hA.c0R.1 g hg).1),
      circ_normSq A _ _ (fun g hg => (hA.c0L.1 g hg).1),
      circ_normSq A _ _ (fun g hg => ((hA.c1M _).1 g hg).1), normSq_afterM0 hA]
  rw [← h]
  unfold winT normSq
  refine Finset.sum_le_sum (fun f _ => ?_)
  split_ifs
  · exact le_rfl
  · exact Complex.normSq_nonneg _

lemma eps_nonneg (hN : 0 < A.notAbortProb .search) (b : Bits (Fin m0)) : 0 ≤ eps A b := by
  unfold eps
  rw [sub_nonneg, div_le_one hN, notAbort_eq hA]
  exact avg_mono _ _ (fun k => winT_le hA k b)

lemma loss_eq : A.lossGivenNotAbort .search = avg fun b : Bits (Fin m0) => eps A b := by
  unfold MSAdv.lossGivenNotAbort
  rw [winProb_split hA]
  unfold eps
  have h : (avg fun b : Bits (Fin m0) => 1 - Wb A b / A.notAbortProb .search) =
      1 - (avg fun b : Bits (Fin m0) => Wb A b) / A.notAbortProb .search := by
    have : (avg fun b : Bits (Fin m0) => 1 - Wb A b / A.notAbortProb .search) =
        (avg fun _ : Bits (Fin m0) => (1 : ℝ)) -
          (avg fun b : Bits (Fin m0) => Wb A b) / A.notAbortProb .search := by
      unfold avg
      rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      ring
    rw [this, avg_const']
  exact h.symm

/-! #### The reprogrammed adversary -/

variable (b' b'' : Bits (Fin m0))

lemma adv_notAbort : (adv A b' b'').notAbortProb .search = A.notAbortProb .search := by
  have h : ∀ (k : Ke ne n m1) (z : ZMod 2),
      normSq ((adv A b' b'').afterM0 .search (mk k (fun _ => z))) = Nk A k := by
    intro k z
    rw [afterM0_adv b' b'' hA, ← normSq_afterM0 hA k (pick b' b'' z)]
    unfold normSq
    refine (sum_ext (rho : Fin ne ⊕ A.W → Fin ne ⊕ (A.W ⊕ Sc)) rho_inj _ ?_).trans
      (Finset.sum_congr rfl (fun g _ => ?_))
    · intro f hf a ha
      have hG : G0 A f ≠ 0 := fun h => hf (by unfold Em; rw [h, mul_zero, map_zero])
      unfold G0 at hG
      split_ifs at hG with h
      · exact off_range f h a ha
      · exact absurd rfl hG
    · have hG : G0 A (ext' rho g 0) = 1 := if_pos (G0_ext g)
      unfold Em
      rw [hG, mul_one, ext'_comp rho_inj]
  unfold MSAdv.notAbortProb
  rw [avg_split]
  refine Eq.trans ?_ (notAbort_eq hA).symm
  congr 1
  funext k
  rw [avg_bit]
  show (normSq ((adv A b' b'').afterM0 .search (mk k (fun _ => 0))) +
    normSq ((adv A b' b'').afterM0 .search (mk k (fun _ => 1)))) / 2 = _
  rw [h k 0, h k 1]
  ring

lemma adv_loss (hN : 0 < A.notAbortProb .search) (hd : Diff b' b'') :
    (adv A b' b'').lossGivenNotAbort .search ≤ (eps A b' + eps A b'') / 2 := by
  have hw : (Wb A b' + Wb A b'') / 2 ≤ (adv A b' b'').winProb .search := by
    rw [winProb_eq, avg_split]
    have e : (Wb A b' + Wb A b'') / 2 =
        avg fun k : Ke ne n m1 => (winT A (mk k b') + winT A (mk k b'')) / 2 := by
      unfold Wb avg
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      ring
    rw [e]
    refine avg_mono _ _ (fun k => ?_)
    rw [avg_bit]
    have p0 : pick b' b'' 0 = b' := if_pos rfl
    have p1 : pick b' b'' 1 = b'' := if_neg one_ne_zero
    have h0 := winT_adv b' b'' hA k 0 hd
    have h1 := winT_adv b' b'' hA k 1 hd
    rw [p0] at h0
    rw [p1] at h1
    exact div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
  unfold MSAdv.lossGivenNotAbort eps
  rw [adv_notAbort hA]
  have := div_le_div_of_nonneg_right hw hN.le
  have e : (Wb A b' + Wb A b'') / 2 / A.notAbortProb .search =
      (Wb A b' / A.notAbortProb .search + Wb A b'' / A.notAbortProb .search) / 2 := by ring
  rw [e] at this
  linarith

lemma adv_Q :
    (avg fun ω : GSample ne n 1 m1 =>
        ∑ x : Bits (Fin ne),
          let φ : ZMod 2 → Bits (adv A b' b'').W → ℂ := fun b w =>
            (adv A b' b'').beforeSplit .search
              (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2.1, fun _ => b, ω.2.2.2.2.2.2)
              (Sum.elim x w)
          Complex.normSq (inner' (φ 0) (φ 1)) / normSq (φ 0)) /
      (adv A b' b'').notAbortProb .search = Lq A b' b'' := by
  rw [adv_notAbort hA]
  unfold Lq
  congr 1
  rw [avg_split]
  congr 1
  funext k
  have key : ∀ (b : Bits (Fin 1)),
      (∑ x : Bits (Fin ne),
          let φ : ZMod 2 → Bits (adv A b' b'').W → ℂ := fun c w =>
            (adv A b' b'').beforeSplit .search
              ((mk (m0 := 1) k b).1, (mk (m0 := 1) k b).2.1, (mk (m0 := 1) k b).2.2.1,
                (mk (m0 := 1) k b).2.2.2.1, (mk (m0 := 1) k b).2.2.2.2.1, fun _ => c,
                (mk (m0 := 1) k b).2.2.2.2.2.2)
              (Sum.elim x w)
          Complex.normSq (inner' (φ 0) (φ 1)) / normSq (φ 0)) = Qk A k b' b'' := by
    intro _
    unfold Qk
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show Complex.normSq (inner'
        (fun w : Bits (A.W ⊕ Sc) => (adv A b' b'').beforeSplit .search (mk k (fun _ => 0))
          (Sum.elim x w))
        (fun w : Bits (A.W ⊕ Sc) => (adv A b' b'').beforeSplit .search (mk k (fun _ => 1))
          (Sum.elim x w))) /
      normSq (fun w : Bits (A.W ⊕ Sc) => (adv A b' b'').beforeSplit .search (mk k (fun _ => 0))
        (Sum.elim x w)) = _
    have p0 : pick b' b'' 0 = b' := if_pos rfl
    have p1 : pick b' b'' 1 = b'' := if_neg one_ne_zero
    have sl : ∀ (z : ZMod 2) (w : Bits (A.W ⊕ Sc)),
        (adv A b' b'').beforeSplit .search (mk k (fun _ => z)) (Sum.elim x w) =
          slc (psi A k (pick b' b'' z)) x (w ∘ Sum.inl) *
            (if ∀ s : Sc, w (.inr s) = 0 then 1 else 0) := by
      intro z w
      rw [beforeSplit_adv b' b'' hA]
      have : (Sum.elim x w : Bits (Fin ne ⊕ (A.W ⊕ Sc))) ∘ rho = Sum.elim x (w ∘ Sum.inl) := by
        funext i
        cases i <;> rfl
      unfold Em slc psi
      erw [this]
      rfl
    have vz : ∀ (v : Bits A.W),
        (ext' (Sum.inl : A.W → A.W ⊕ Sc) v 0) ∘ Sum.inl = v ∧
          ∀ s : Sc, ext' (Sum.inl : A.W → A.W ⊕ Sc) v 0 (.inr s) = 0 := fun v =>
      ⟨ext'_comp Sum.inl_injective _ _, fun s => by
        rw [ext'_off]
        · rfl
        · exact fun j => Sum.inl_ne_inr⟩
    have sc : ∀ w : Bits (A.W ⊕ Sc), (if ∀ s : Sc, w (.inr s) = 0 then (1 : ℂ) else 0) ≠ 0 →
        ∀ s : Sc, w (.inr s) = 0 := by
      intro w h
      split_ifs at h with c
      · exact c
      · exact absurd rfl h
    have hn : normSq (fun w : Bits (A.W ⊕ Sc) =>
        (adv A b' b'').beforeSplit .search (mk k (fun _ => 0)) (Sum.elim x w)) =
        normSq (slc (psi A k b') x) := by
      unfold normSq
      simp only [sl, p0]
      rw [sum_slice]
      · refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [(vz v).1, if_pos (vz v).2, mul_one]
      · intro w h
        exact sc w (fun e => h (by rw [e, mul_zero, map_zero]))
    have hip : inner'
        (fun w : Bits (A.W ⊕ Sc) => (adv A b' b'').beforeSplit .search (mk k (fun _ => 0))
          (Sum.elim x w))
        (fun w : Bits (A.W ⊕ Sc) => (adv A b' b'').beforeSplit .search (mk k (fun _ => 1))
          (Sum.elim x w)) = inner' (slc (psi A k b') x) (slc (psi A k b'') x) := by
      unfold inner'
      simp only [sl, p0, p1]
      rw [sum_slice]
      · refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [(vz v).1, if_pos (vz v).2, mul_one, mul_one]
      · intro w h
        exact sc w (fun e => h (by rw [e]; simp))
    rw [hip, hn]
  rw [avg_bit]
  erw [key (fun _ => 0)]
  try erw [key (fun _ => 1)]
  ring

end Avg

end QubitTracking.Dev.Q713I
end

section
/-! Lemma 6.20 from Lemma 6.16: assembly. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713I

open QubitTracking QubitTracking.Dev.C QubitTracking.Dev.Q713D QubitTracking.Dev.Q713BCore

/-! ### The overlap with `|+⟩` -/

section Plus

variable {β : Type} [Fintype β]

lemma normSq_eq_inner (φ : β → ℂ) : (normSq φ : ℂ) = inner' φ φ := by
  simp [normSq, inner', Complex.normSq_eq_conj_mul_self]

lemma normSq_sum_le {J : Type} [Fintype J] [DecidableEq J] (s : J → β → ℂ) :
    normSq (fun w => ∑ b, s b w) ≤
      ∑ b, (normSq (s b) + ∑ c ∈ Finset.univ.erase b, ‖inner' (s b) (s c)‖) := by
  have h : (normSq (fun w => ∑ b, s b w) : ℂ) = ∑ b, ∑ c, inner' (s b) (s c) := by
    rw [normSq_eq_inner]
    unfold inner'
    simp only [star_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have h' : normSq (fun w => ∑ b, s b w) ≤ ∑ b, ∑ c, ‖inner' (s b) (s c)‖ := by
    have : ‖(normSq (fun w => ∑ b, s b w) : ℂ)‖ ≤ ∑ b, ∑ c, ‖inner' (s b) (s c)‖ := by
      rw [h]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_sum_le _ _)
    rwa [Complex.norm_real, Real.norm_of_nonneg] at this
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  refine h'.trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← normSq_eq_inner, Complex.norm_real,
    Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma inner_zero_of_normSq (φ ψ : β → ℂ) (h : normSq φ = 0) : inner' φ ψ = 0 := by
  unfold normSq at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at h
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [Complex.normSq_eq_zero.1 (h b hb), star_zero, zero_mul]

end Plus

section Main

variable {ne n m0 m1 : ℕ} {A : MSAdv ne n m0 m1} (hA : A.Valid .search)
include hA

lemma sum_slc_norm (k : Ke ne n m1) (b : Bits (Fin m0)) :
    ∑ x : Bits (Fin ne), normSq (slc (psi A k b) x) = Nk A k := by
  rw [← normSq_slc]
  unfold psi MSAdv.beforeSplit
  rw [circ_normSq A _ _ (fun g hg => ((hA.c1M _).1 g hg).1), normSq_afterM0 hA]

lemma cs_bound (b c : Bits (Fin m0)) (hN : 0 < A.notAbortProb .search) :
    (avg fun k : Ke ne n m1 =>
        ∑ x : Bits (Fin ne), ‖inner' (slc (psi A k b) x) (slc (psi A k c) x)‖) ≤
      A.notAbortProb .search * Real.sqrt (Lq A b c) := by
  set N := A.notAbortProb .search with hNd
  set f : Ke ne n m1 × Bits (Fin ne) → ℝ :=
    fun p => ‖inner' (slc (psi A p.1 b) p.2) (slc (psi A p.1 c) p.2)‖ with hf
  set r : Ke ne n m1 × Bits (Fin ne) → ℝ := fun p => normSq (slc (psi A p.1 b) p.2) with hr
  have r0 : ∀ p, 0 ≤ r p := fun p => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have key : ∑ p, f p ≤ Real.sqrt (∑ p, f p ^ 2 / r p) * Real.sqrt (∑ p, r p) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun p => f p / Real.sqrt (r p)) (fun p => Real.sqrt (r p))
    have e1 : ∀ p, f p / Real.sqrt (r p) * Real.sqrt (r p) = f p := by
      intro p
      by_cases h0 : r p = 0
      · have : f p = 0 := by
          simp only [hf]
          rw [inner_zero_of_normSq _ _ h0, norm_zero]
        rw [this, zero_div, zero_mul]
      · rw [div_mul_cancel₀]
        exact (Real.sqrt_ne_zero (r0 p)).2 h0
    have e2 : ∀ p, (f p / Real.sqrt (r p)) ^ 2 = f p ^ 2 / r p := fun p => by
      rw [div_pow, Real.sq_sqrt (r0 p)]
    have e3 : ∀ p, Real.sqrt (r p) ^ 2 = r p := fun p => Real.sq_sqrt (r0 p)
    simpa only [e1, e2, e3] using h
  set K : ℝ := (Fintype.card (Ke ne n m1) : ℝ) with hK
  have K0 : 0 ≤ K⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have s1 : (avg fun k : Ke ne n m1 =>
      ∑ x : Bits (Fin ne), ‖inner' (slc (psi A k b) x) (slc (psi A k c) x)‖) = K⁻¹ * ∑ p, f p := by
    unfold avg
    rw [show ∑ p, f p = ∑ k : Ke ne n m1, ∑ x : Bits (Fin ne), f (k, x) from
      Fintype.sum_prod_type _]
  have s2 : (avg fun k : Ke ne n m1 => Qk A k b c) = K⁻¹ * ∑ p, f p ^ 2 / r p := by
    unfold avg Qk
    rw [show ∑ p, f p ^ 2 / r p =
      ∑ k : Ke ne n m1, ∑ x : Bits (Fin ne), f (k, x) ^ 2 / r (k, x) from Fintype.sum_prod_type _]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_)
    simp only [hf, hr, Complex.normSq_eq_norm_sq]
  have s3 : N = K⁻¹ * ∑ p, r p := by
    rw [hNd, notAbort_eq hA]
    unfold avg
    rw [show ∑ p, r p = ∑ k : Ke ne n m1, ∑ x : Bits (Fin ne), r (k, x) from
      Fintype.sum_prod_type _]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    exact (sum_slc_norm hA k b).symm
  have L : Lq A b c = (K⁻¹ * ∑ p, f p ^ 2 / r p) / N := by
    unfold Lq
    rw [s2, ← hNd]
  have q0 : 0 ≤ ∑ p, f p ^ 2 / r p :=
    Finset.sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (r0 p)
  rw [s1]
  refine (mul_le_mul_of_nonneg_left key K0).trans (le_of_eq ?_)
  have hr' : ∑ p, r p ≥ 0 := Finset.sum_nonneg fun p _ => r0 p
  have e : K⁻¹ * (Real.sqrt (∑ p, f p ^ 2 / r p) * Real.sqrt (∑ p, r p)) =
      Real.sqrt (K⁻¹ * ∑ p, f p ^ 2 / r p) * Real.sqrt (K⁻¹ * ∑ p, r p) := by
    rw [Real.sqrt_mul K0, Real.sqrt_mul K0]
    have := Real.mul_self_sqrt K0
    linear_combination (-(Real.sqrt (∑ p, f p ^ 2 / r p) * Real.sqrt (∑ p, r p))) * this
  rw [e, ← s3, L, Real.sqrt_div (mul_nonneg K0 q0)]
  have h1 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have h2 := Real.mul_self_sqrt hN.le
  field_simp
  rw [Real.sq_sqrt hN.le]

lemma plus_bound (hN : 0 < A.notAbortProb .search) :
    A.plusOverlap ≤ 1 / (2 : ℝ) ^ m0 + ((2 : ℝ) ^ m0)⁻¹ ^ 2 *
      ∑ b : Bits (Fin m0), ∑ c ∈ Finset.univ.erase b, Real.sqrt (Lq A b c) := by
  set N := A.notAbortProb .search with hNd
  set t : ℝ := ((2 : ℝ) ^ m0)⁻¹ with ht
  have e0 : A.plusOverlap = (avg fun k : Ke ne n m1 =>
      normSq fun f => ((2 : ℂ) ^ m0)⁻¹ * ∑ b : Bits (Fin m0), psi A k b f) / N := by
    unfold MSAdv.plusOverlap
    rw [avg_split]
    congr 2
    funext k
    show _ = normSq fun f => ((2 : ℂ) ^ m0)⁻¹ * ∑ b : Bits (Fin m0), psi A k b f
    exact (avg_const' (Ω := Bits (Fin m0))
      (normSq fun f => ((2 : ℂ) ^ m0)⁻¹ * ∑ b : Bits (Fin m0), psi A k b f))
  have nsm : ∀ g : Bits (Fin ne ⊕ A.W) → ℂ,
      normSq (fun f => ((2 : ℂ) ^ m0)⁻¹ * g f) = t ^ 2 * normSq g := by
    intro g
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Complex.normSq_mul, map_inv₀, map_pow]
    have : Complex.normSq 2 = 4 := by norm_num [Complex.normSq_apply]
    rw [this, ht, inv_pow, ← pow_mul, mul_comm m0, pow_mul]
    norm_num
  have bound : ∀ k : Ke ne n m1,
      normSq (fun f => ((2 : ℂ) ^ m0)⁻¹ * ∑ b : Bits (Fin m0), psi A k b f) ≤
        t ^ 2 * ((2 : ℝ) ^ m0 * Nk A k + ∑ b : Bits (Fin m0), ∑ c ∈ Finset.univ.erase b,
          ∑ x : Bits (Fin ne), ‖inner' (slc (psi A k b) x) (slc (psi A k c) x)‖) := by
    intro k
    rw [nsm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [normSq_slc]
    have h1 : ∀ x : Bits (Fin ne), normSq (slc (fun f => ∑ b : Bits (Fin m0), psi A k b f) x) ≤
        ∑ b : Bits (Fin m0), (normSq (slc (psi A k b) x) +
          ∑ c ∈ Finset.univ.erase b, ‖inner' (slc (psi A k b) x) (slc (psi A k c) x)‖) :=
      fun x => normSq_sum_le (fun b => slc (psi A k b) x)
    refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, sum_slc_norm hA]
    congr 1
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : Fintype.card (Bits (Fin m0)) = 2 ^ m0 := by simp
      rw [this]
      push_cast
      rfl
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
  have av : (avg fun k : Ke ne n m1 =>
      normSq fun f => ((2 : ℂ) ^ m0)⁻¹ * ∑ b : Bits (Fin m0), psi A k b f) ≤
      t ^ 2 * ((2 : ℝ) ^ m0 * N + ∑ b : Bits (Fin m0), ∑ c ∈ Finset.univ.erase b,
        avg fun k : Ke ne n m1 =>
          ∑ x : Bits (Fin ne), ‖inner' (slc (psi A k b) x) (slc (psi A k c) x)‖) := by
    refine (avg_mono _ _ bound).trans (le_of_eq ?_)
    rw [hNd, notAbort_eq hA]
    unfold avg
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have : ∀ b : Bits (Fin m0),
        (∑ k : Ke ne n m1, ∑ c ∈ Finset.univ.erase b, ∑ x : Bits (Fin ne),
          ‖inner' (slc (psi A k b) x) (slc (psi A k c) x)‖) =
        ∑ c ∈ Finset.univ.erase b, ∑ k : Ke ne n m1, ∑ x : Bits (Fin ne),
          ‖inner' (slc (psi A k b) x) (slc (psi A k c) x)‖ := fun b => Finset.sum_comm
    simp only [this, ← Finset.mul_sum]
    ring
  rw [e0, div_le_iff₀ hN]
  refine av.trans ?_
  have cs : (∑ b : Bits (Fin m0), ∑ c ∈ Finset.univ.erase b,
        avg fun k : Ke ne n m1 =>
          ∑ x : Bits (Fin ne), ‖inner' (slc (psi A k b) x) (slc (psi A k c) x)‖) ≤
      N * ∑ b : Bits (Fin m0), ∑ c ∈ Finset.univ.erase b, Real.sqrt (Lq A b c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => cs_bound hA b c hN
  have t1 : t * (2 : ℝ) ^ m0 = 1 := inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  have h12 : (1 : ℝ) / (2 : ℝ) ^ m0 = t := one_div _
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl cs) (sq_nonneg t)).trans (le_of_eq ?_)
  rw [h12]
  linear_combination (t * N) * t1

/-- The final estimate, given the pairwise overlap bounds. -/
lemma final_bound (hN : 0 < A.notAbortProb .search) (ν : ℝ) (hν : 0 ≤ ν)
    (h : ∀ b c : Bits (Fin m0), b ≠ c → Lq A b c ≤ 2 * (eps A b + eps A c) + ν) :
    A.plusOverlap ≤ 1 / (2 : ℝ) ^ m0 +
      2 * Real.sqrt 2 * Real.sqrt (A.lossGivenNotAbort .search) + Real.sqrt ν := by
  refine (plus_bound hA hN).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  set t : ℝ := ((2 : ℝ) ^ m0)⁻¹ with ht
  have t0 : 0 ≤ t := inv_nonneg.2 (pow_nonneg zero_le_two _)
  set y : Bits (Fin m0) × Bits (Fin m0) → ℝ := fun p => 2 * (eps A p.1 + eps A p.2) + ν with hy
  have y0 : ∀ p, 0 ≤ y p := fun p => by
    have := eps_nonneg hA hN p.1
    have := eps_nonneg hA hN p.2
    simp only [hy]
    positivity
  have s1 : (∑ b : Bits (Fin m0), ∑ c ∈ Finset.univ.erase b, Real.sqrt (Lq A b c)) ≤
      ∑ p, Real.sqrt (y p) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun b _ => ?_
    refine (Finset.sum_le_sum fun c hc => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset b _)
        (fun c _ _ => Real.sqrt_nonneg _))
    exact Real.sqrt_le_sqrt (h b c (Finset.ne_of_mem_erase hc).symm)
  have card : (Fintype.card (Bits (Fin m0)) : ℝ) = 2 ^ m0 := by
    have : Fintype.card (Bits (Fin m0)) = 2 ^ m0 := by simp
    rw [this]
    push_cast
    rfl
  have s2 : ∑ p, Real.sqrt (y p) ≤ (2 : ℝ) ^ m0 * Real.sqrt (∑ p, y p) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun _ : Bits (Fin m0) × Bits (Fin m0) => (1 : ℝ)) (fun p => Real.sqrt (y p))
    have e : ∀ p, Real.sqrt (y p) ^ 2 = y p := fun p => Real.sq_sqrt (y0 p)
    simp only [one_mul, one_pow, e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at h
    rw [Fintype.card_prod, Nat.cast_mul, card, Real.sqrt_mul_self (pow_nonneg zero_le_two _)] at h
    exact h
  set e := A.lossGivenNotAbort .search with he
  have le : e = t * ∑ b : Bits (Fin m0), eps A b := by
    rw [he, loss_eq hA]
    unfold avg
    rw [card]
  have s3 : t ^ 2 * ∑ p, y p = 4 * e + ν := by
    have : ∑ p, y p = 4 * (2 : ℝ) ^ m0 * (∑ b : Bits (Fin m0), eps A b) +
        (2 : ℝ) ^ m0 * (2 : ℝ) ^ m0 * ν := by
      rw [Fintype.sum_prod_type]
      simp only [hy, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, card]
      ring
    have t1 : t * (2 : ℝ) ^ m0 = 1 := inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
    rw [this, le]
    linear_combination (4 * t * (∑ b : Bits (Fin m0), eps A b) +
      (t * (2 : ℝ) ^ m0 + 1) * ν) * t1
  have e0 : 0 ≤ e := by
    rw [le]
    exact mul_nonneg t0 (Finset.sum_nonneg fun b _ => eps_nonneg hA hN b)
  have s4 : t ^ 2 * ((2 : ℝ) ^ m0 * Real.sqrt (∑ p, y p)) = Real.sqrt (4 * e + ν) := by
    have t1 : t * (2 : ℝ) ^ m0 = 1 := inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
    rw [← s3, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq t0]
    linear_combination (t * Real.sqrt (∑ p, y p)) * t1
  refine (mul_le_mul_of_nonneg_left (s1.trans s2) (sq_nonneg t)).trans ?_
  rw [s4]
  have a := Real.sqrt_nonneg e
  have b := Real.sqrt_nonneg ν
  have c : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 one_le_two
  have d : Real.sqrt (4 * e + ν) ≤ 2 * Real.sqrt e + Real.sqrt ν := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt e0, Real.sq_sqrt hν, mul_nonneg a b]
  refine d.trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (by linarith) a

end Main

lemma negligible_sqrt (ν : ℕ → ℝ) (h : PPADSIS.SubexpSIS.Negligible ν) :
    PPADSIS.SubexpSIS.Negligible (fun l => Real.sqrt (ν l)) := by
  refine ⟨fun _ => Real.sqrt_nonneg _, fun c hc => ?_⟩
  obtain ⟨l0, hl⟩ := h.2 (c * 2) (mul_pos hc two_pos)
  refine ⟨l0, fun l hll => ?_⟩
  have h0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
  have e : (l : ℝ) ^ (-(c * 2)) = ((l : ℝ) ^ (-c)) ^ 2 := by
    rw [← neg_mul, Real.rpow_mul h0, Real.rpow_two]
  rw [Real.sqrt_le_left (Real.rpow_nonneg h0 _), ← e]
  exact hl l hll

lemma poly_size (m0 p : ℕ → ℕ) (h0 : PPADSIS.SubexpSIS.PolyBounded m0)
    (hp : PPADSIS.SubexpSIS.PolyBounded p) :
    PPADSIS.SubexpSIS.PolyBounded (fun l => (3 * m0 l + 3) * (p l + 2)) := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := hp
  refine ⟨a + b + 5, fun l => ?_⟩
  have h1 : 1 ≤ (l + 2) ^ a := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (l + 2) ^ b := Nat.one_le_pow _ _ (by omega)
  have h3 : 3 * m0 l + 3 ≤ 6 * (l + 2) ^ a := by
    have := ha l
    omega
  have h4 : p l + 2 ≤ 3 * (l + 2) ^ b := by
    have := hb l
    omega
  have h5 : 18 ≤ (l + 2) ^ 5 :=
    le_trans (by norm_num : 18 ≤ 2 ^ 5) (Nat.pow_le_pow_left (by omega) 5)
  calc (3 * m0 l + 3) * (p l + 2) ≤ (6 * (l + 2) ^ a) * (3 * (l + 2) ^ b) := Nat.mul_le_mul h3 h4
    _ = 18 * ((l + 2) ^ a * (l + 2) ^ b) := by ring
    _ ≤ (l + 2) ^ 5 * ((l + 2) ^ a * (l + 2) ^ b) := Nat.mul_le_mul_right _ h5
    _ = (l + 2) ^ (a + b + 5) := by rw [← pow_add, ← pow_add]; ring_nf

end QubitTracking.Dev.Q713I

namespace QubitTracking

open QubitTracking.Dev.Q713I

theorem chk_lemma_6_20_repaired (n ne m0 m1 : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hne : PPADSIS.SubexpSIS.PolyBounded ne) (hm0 : PPADSIS.SubexpSIS.PolyBounded m0)
    (hm1 : PPADSIS.SubexpSIS.PolyBounded m1) (hnl : ∀ l, l ≤ n l) (hm1pos : ∀ l, 1 ≤ l → 1 ≤ m1 l)
    (A : (l : ℕ) → MSAdv (ne l) (n l) (m0 l) (m1 l)) (hA : MSEfficient A .search)
    (hε' : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l, (A l).plusOverlap ≤
        1 / (2 : ℝ) ^ (m0 l) + 2 * Real.sqrt 2 * Real.sqrt ((A l).lossGivenNotAbort .search) +
          ν l := by
  obtain ⟨q, hq, hAq⟩ := hA
  obtain ⟨p, hp, hpN⟩ := hε'
  have hN : ∀ l, 0 < (A l).notAbortProb .search := by
    intro l
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (p l)) (not_lt.1 h)
    have := hpN l
    linarith
  -- for each `λ`, the pair of stage values with the worst overlap
  set score : (l : ℕ) → Bits (Fin (m0 l)) × Bits (Fin (m0 l)) → ℝ :=
    fun l p => Lq (A l) p.1 p.2 - 2 * (eps (A l) p.1 + eps (A l) p.2) with hscore
  have pick : ∀ l, ∃ w : Bits (Fin (m0 l)) × Bits (Fin (m0 l)),
      ∀ b c : Bits (Fin (m0 l)), b ≠ c → w.1 ≠ w.2 ∧ score l (b, c) ≤ score l w := by
    intro l
    set S : Finset (Bits (Fin (m0 l)) × Bits (Fin (m0 l))) :=
      Finset.univ.filter (fun p => p.1 ≠ p.2) with hS
    by_cases h : S.Nonempty
    · obtain ⟨w, hw, hmax⟩ := S.exists_max_image (score l) h
      refine ⟨w, fun b c hbc => ⟨(Finset.mem_filter.1 hw).2, hmax _ ?_⟩⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hbc⟩
    · refine ⟨(0, 0), fun b c hbc => absurd ⟨(b, c), ?_⟩ h⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hbc⟩
  choose w hw using pick
  set B : (l : ℕ) → MSAdv (ne l) (n l) 1 (m1 l) := fun l => adv (A l) (w l).1 (w l).2 with hB
  have hBeff : MSEfficient (m0 := fun _ => 1) B .search :=
    ⟨fun l => (3 * m0 l + 3) * (q l + 2), poly_size m0 q hm0 hq,
      fun l => ⟨adv_valid _ _ (hAq l).1, (adv_size _ _).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hAq l).2 2))⟩⟩
  have hBN : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (B l).notAbortProb .search :=
    ⟨p, hp, fun l => by
      rw [show (B l).notAbortProb .search = (A l).notAbortProb .search from
        adv_notAbort (hAq l).1 _ _]
      exact hpN l⟩
  obtain ⟨ν, hν, h616⟩ := lemma_6_16 n ne m1 hn hne hm1 hnl hm1pos B hBeff hBN
  refine ⟨fun l => Real.sqrt (ν l), negligible_sqrt ν hν, fun l => ?_⟩
  refine final_bound (hAq l).1 (hN l) (ν l) (hν.1 l) (fun b c hbc => ?_)
  obtain ⟨hne', hmax⟩ := hw l b c hbc
  have hd : Diff (w l).1 (w l).2 := Function.ne_iff.1 hne'
  have h1 := h616 l
  have h2 : Lq (A l) (w l).1 (w l).2 ≤ 4 * (B l).lossGivenNotAbort .search + ν l :=
    (adv_Q (hAq l).1 (w l).1 (w l).2).symm.le.trans h1
  have h3 : (B l).lossGivenNotAbort .search ≤ (eps (A l) (w l).1 + eps (A l) (w l).2) / 2 :=
    adv_loss (hAq l).1 _ _ (hN l) hd
  simp only [hscore] at hmax
  linarith

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_lemma_6_20_repaired := @QubitTracking.chk_lemma_6_20_repaired
