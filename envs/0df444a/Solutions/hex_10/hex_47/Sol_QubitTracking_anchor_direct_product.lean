-- Prove2me | solution 1 for QubitTracking.anchor_direct_product
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:00:35.27464+00:00
-- url     : https://prove2.me/submissions/c62d1093-133a-476d-83bb-eb22b7696a61

import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Definitions.hex_45.hex_4f.Def_QubitTracking_anchorVec
import Definitions.hex_9a.hex_ff.Def_QubitTracking_Bits
import Definitions.hex_76.hex_1b.Def_QubitTracking_MSAdv

section
set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713BCore

section Norm

variable {β : Type} [Fintype β]

noncomputable def nv (ψ : β → ℂ) : ℝ := ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ β)‖

lemma nv_nonneg (ψ : β → ℂ) : 0 ≤ nv ψ := norm_nonneg _

lemma nv_sq (ψ : β → ℂ) : nv ψ ^ 2 = normSq ψ := by
  rw [nv, EuclideanSpace.norm_sq_eq]
  simp [normSq, Complex.normSq_eq_norm_sq]

lemma nv_eq_sqrt (ψ : β → ℂ) : nv ψ = Real.sqrt (normSq ψ) := by
  rw [← nv_sq, Real.sqrt_sq (nv_nonneg ψ)]

lemma nv_add_le (a b : β → ℂ) : nv (a + b) ≤ nv a + nv b := by
  simp only [nv, WithLp.toLp_add]
  exact norm_add_le _ _

lemma nv_zero : nv (0 : β → ℂ) = 0 := by simp [nv]

lemma normSq_comp_equiv (e : β ≃ β) (ψ : β → ℂ) : normSq (fun f => ψ (e f)) = normSq ψ :=
  Equiv.sum_comp e (fun f => Complex.normSq (ψ f))

/-- Restriction of a vector to the basis states satisfying `S`. -/
def res (S : β → Prop) [DecidablePred S] (ψ : β → ℂ) : β → ℂ := fun f => if S f then ψ f else 0

lemma normSq_res (S : β → Prop) [DecidablePred S] (ψ : β → ℂ) :
    normSq (res S ψ) = ∑ f, if S f then Complex.normSq (ψ f) else 0 := by
  unfold normSq res
  refine Finset.sum_congr rfl (fun f _ => ?_)
  split_ifs <;> simp

/-- A matrix preserving the norm of every vector. -/
def Iso (M : Matrix β β ℂ) : Prop := ∀ ψ, normSq (M *ᵥ ψ) = normSq ψ

lemma Iso.nv {M : Matrix β β ℂ} (h : Iso M) (ψ : β → ℂ) :
    Q713BCore.nv (M *ᵥ ψ) = Q713BCore.nv ψ := by
  rw [nv_eq_sqrt, nv_eq_sqrt, h ψ]

end Norm

section Run

variable {β : Type} [Fintype β] {γ : Type}

/-- Apply the matrices `M g` for `g` in the list, first element first. -/
noncomputable def run (M : γ → Matrix β β ℂ) (L : List γ) (ψ : β → ℂ) : β → ℂ :=
  L.foldl (fun v g => M g *ᵥ v) ψ

lemma run_nil (M : γ → Matrix β β ℂ) (ψ : β → ℂ) : run M [] ψ = ψ := rfl

lemma run_cons (M : γ → Matrix β β ℂ) (g : γ) (L : List γ) (ψ : β → ℂ) :
    run M (g :: L) ψ = run M L (M g *ᵥ ψ) := rfl

lemma run_append (M : γ → Matrix β β ℂ) (L L' : List γ) (ψ : β → ℂ) :
    run M (L ++ L') ψ = run M L' (run M L ψ) := by
  simp [run, List.foldl_append]

lemma run_concat (M : γ → Matrix β β ℂ) (L : List γ) (g : γ) (ψ : β → ℂ) :
    run M (L ++ [g]) ψ = M g *ᵥ run M L ψ := by
  rw [run_append]; rfl

lemma foldl_mul_mulVec [DecidableEq β] (M : γ → Matrix β β ℂ) (L : List γ)
    (A : Matrix β β ℂ) (ψ : β → ℂ) :
    (L.foldl (fun acc g => M g * acc) A) *ᵥ ψ = run M L (A *ᵥ ψ) := by
  induction L generalizing A with
  | nil => rfl
  | cons g L ih =>
    rw [List.foldl_cons, ih, run_cons, mulVec_mulVec]

lemma normSq_run (M : γ → Matrix β β ℂ) (L : List γ) (h : ∀ g ∈ L, Iso (M g)) (ψ : β → ℂ) :
    normSq (run M L ψ) = normSq ψ := by
  induction L generalizing ψ with
  | nil => rfl
  | cons g L ih =>
    rw [run_cons, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      h g List.mem_cons_self]

/-- The hybrid argument. -/
lemma hybrid (A B : γ → Matrix β β ℂ) (L : List γ) (h : ∀ g ∈ L, Iso (A g)) (ψ : β → ℂ)
    (e : Fin L.length → ℝ)
    (he : ∀ i : Fin L.length, nv (A L[i] *ᵥ run B (L.take i) ψ - B L[i] *ᵥ run B (L.take i) ψ) ≤ e i) :
    nv (run A L ψ - run B L ψ) ≤ ∑ i, e i := by
  induction L using List.reverseRecOn with
  | nil => simp [run_nil, nv_zero]
  | append_singleton L g ih =>
    have hlen : (L ++ [g]).length = L.length + 1 := by simp
    rw [← Fin.sum_congr' e hlen.symm, Fin.sum_univ_castSucc]
    have hA : Iso (A g) := h g (by simp)
    have key : run A (L ++ [g]) ψ - run B (L ++ [g]) ψ =
        A g *ᵥ (run A L ψ - run B L ψ) + (A g *ᵥ run B L ψ - B g *ᵥ run B L ψ) := by
      rw [run_concat, run_concat, mulVec_sub]; abel
    rw [key]
    refine le_trans (nv_add_le _ _) (add_le_add ?_ ?_)
    · rw [hA.nv]
      refine ih (fun x hx => h x (List.mem_append_left _ hx)) _ (fun i => ?_)
      have := he (Fin.cast hlen.symm (Fin.castSucc i))
      simpa [List.getElem_append_left, List.take_append_of_le_length (le_of_lt i.2)] using this
    · have := he (Fin.cast hlen.symm (Fin.last _))
      simpa using this

end Run

section Local

variable {ι : Type}

/-- `M` acts only on the wires in `T`. -/
structure Loc (T : ι → Prop) (M : Matrix (Bits ι) (Bits ι) ℂ) : Prop where
  supp : ∀ f g, M f g ≠ 0 → ∀ i, ¬ T i → f i = g i
  inv : ∀ f g f' g', (∀ i, ¬ T i → f i = g i) → (∀ i, ¬ T i → f' i = g' i) →
    (∀ i, T i → f' i = f i) → (∀ i, T i → g' i = g i) → M f g = M f' g'

variable [Fintype ι] [DecidableEq ι]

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

lemma onWires_mul {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    (U V : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) :
    onWires w U * onWires w V = onWires w (U * V) := by
  classical
  ext f h
  rw [mul_apply]
  let ext' : Bits (Fin k) → Bits ι := fun a => Function.extend w a f
  have hext1 : ∀ a, ext' a ∘ w = a := fun a => funext (fun j => hw.extend_apply _ _ j)
  have hext2 : ∀ a i, (∀ j, w j ≠ i) → ext' a i = f i := by
    intro a i hi
    exact Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hi j hj)
  have hinj : Function.Injective ext' := fun a b hab => by
    rw [← hext1 a, ← hext1 b, hab]
  have key : ∑ g, onWires w U f g * onWires w V g h =
      ∑ a, onWires w U f (ext' a) * onWires w V (ext' a) h := by
    rw [← Finset.sum_image (f := fun g => onWires w U f g * onWires w V g h)
      (g := ext') (s := Finset.univ) (fun a _ b _ hab => hinj hab)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun g _ hg => ?_)
    have : onWires w U f g = 0 := by
      by_contra h0
      apply hg
      rw [Finset.mem_image]
      refine ⟨g ∘ w, Finset.mem_univ _, funext (fun i => ?_)⟩
      by_cases hi : ∃ j, w j = i
      · obtain ⟨j, rfl⟩ := hi
        exact hw.extend_apply _ _ j
      · rw [hext2 _ _ (fun j hj => hi ⟨j, hj⟩)]
        exact (onWires_loc w U).supp f g h0 i hi
    rw [this, zero_mul]
  rw [key]
  by_cases hfh : ∀ i, (∀ j, w j ≠ i) → f i = h i
  · have e : ∀ a, onWires w U f (ext' a) * onWires w V (ext' a) h =
        U (f ∘ w) a * V a (h ∘ w) := by
      intro a
      unfold onWires
      rw [if_pos (fun i hi => (hext2 a i hi).symm),
        if_pos (fun i hi => (hext2 a i hi).trans (hfh i hi)), hext1]
    simp_rw [e]
    unfold onWires
    rw [if_pos hfh, mul_apply]
  · have e : ∀ a, onWires w V (ext' a) h = 0 := by
      intro a
      unfold onWires
      rw [if_neg]
      exact fun hc => hfh (fun i hi => (hext2 a i hi).symm.trans (hc i hi))
    simp_rw [e, mul_zero, Finset.sum_const_zero]
    unfold onWires
    rw [if_neg hfh]

lemma onWires_one {k : ℕ} (w : Fin k → ι) : onWires w (1 : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) = 1 := by
  ext f g
  unfold onWires
  by_cases h : f = g
  · subst h; simp
  · rw [one_apply_ne h]
    split_ifs with hc
    · rw [one_apply_ne]
      intro he
      apply h
      funext i
      by_cases hi : ∃ j, w j = i
      · obtain ⟨j, rfl⟩ := hi
        exact congrFun he j
      · exact hc i (fun j hj => hi ⟨j, hj⟩)
    · rfl

lemma onWires_conjTranspose {k : ℕ} (w : Fin k → ι)
    (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) : (onWires w U)ᴴ = onWires w Uᴴ := by
  classical
  ext f g
  simp only [conjTranspose_apply, onWires]
  by_cases h : ∀ i, (∀ j, w j ≠ i) → f i = g i
  · rw [if_pos h, if_pos (fun i hi => (h i hi).symm)]
  · rw [if_neg h, if_neg (fun h' => h (fun i hi => (h' i hi).symm)), star_zero]

lemma onWires_iso {k : ℕ} (w : Fin k → ι) (hw : Function.Injective w)
    (U : Matrix.unitaryGroup (Bits (Fin k)) ℂ) :
    Iso (onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ)) := by
  have hU : (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ)ᴴ * (U : Matrix _ _ ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self U
  intro ψ
  have h : (onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ))ᴴ *
      onWires w (U : Matrix (Bits (Fin k)) (Bits (Fin k)) ℂ) = 1 := by
    rw [onWires_conjTranspose, onWires_mul w hw, hU, onWires_one]
  have key : ∀ φ : Bits ι → ℂ, (normSq φ : ℂ) = star φ ⬝ᵥ φ := by
    intro φ
    simp [normSq, dotProduct, Complex.normSq_eq_conj_mul_self]
  have : (normSq (onWires w (U : Matrix _ _ ℂ) *ᵥ ψ) : ℂ) = (normSq ψ : ℂ) := by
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

lemma queryMat_iso {a c : ℕ} (h : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) : Iso (queryMat h inp out) := by
  intro ψ
  rw [queryMat_mulVec h inp out hw]
  exact normSq_comp_equiv ⟨tau h inp out, tau h inp out, tau_tau h inp out hw,
    tau_tau h inp out hw⟩ ψ

variable {κ : Type} {inLen outLen : κ → ℕ}

lemma gate_iso (orc : OracleAssign κ inLen outLen) (g : Gate ι κ inLen outLen)
    (hg : g.WellFormed) : Iso (g.mat orc) := by
  cases g with
  | one c U =>
    exact onWires_iso _ (fun a b _ => Subsingleton.elim a b) U
  | two c₁ c₂ U =>
    have hc : c₁ ≠ c₂ := hg
    refine onWires_iso _ (fun a b hab => ?_) U
    fin_cases a <;> fin_cases b <;> simp [pairWires] at hab ⊢
    · exact hc hab
    · exact hc hab.symm
  | query k inp out => exact queryMat_iso _ inp out hg

/-- Two oracles that agree outside `Z`: the query unitaries differ only on `inp ∈ Z`. -/
lemma query_diff {a c : ℕ} (h₁ h₂ : Bits (Fin a) → Bits (Fin c)) (inp : Fin a → ι)
    (out : Fin c → ι) (hw : Function.Injective (Sum.elim inp out)) (Z : Bits (Fin a) → Prop)
    [DecidablePred Z] (hZ : ∀ q, ¬ Z q → h₁ q = h₂ q) (φ : Bits ι → ℂ) :
    nv (queryMat h₁ inp out *ᵥ φ - queryMat h₂ inp out *ᵥ φ) ≤
      2 * nv (res (fun f => Z (f ∘ inp)) φ) := by
  set D := res (fun f => Z (f ∘ inp)) φ with hD
  have hrest : queryMat h₁ inp out *ᵥ (φ - D) = queryMat h₂ inp out *ᵥ (φ - D) := by
    rw [queryMat_mulVec _ _ _ hw, queryMat_mulVec _ _ _ hw]
    funext f
    by_cases hz : Z (f ∘ inp)
    · have : ∀ h : Bits (Fin a) → Bits (Fin c), (φ - D) (tau h inp out f) = 0 := by
        intro h
        simp only [Pi.sub_apply, hD, res, tau_inp h inp out hw, if_pos hz, sub_self]
      rw [this, this]
    · have : tau h₁ inp out f = tau h₂ inp out f := by
        unfold tau
        rw [hZ _ hz]
      rw [this]
  have key : queryMat h₁ inp out *ᵥ φ - queryMat h₂ inp out *ᵥ φ =
      queryMat h₁ inp out *ᵥ D + (-1 : ℂ) • (queryMat h₂ inp out *ᵥ D) := by
    rw [mulVec_sub, mulVec_sub] at hrest
    rw [neg_one_smul]
    linear_combination (norm := module) hrest
  rw [key]
  refine le_trans (nv_add_le _ _) ?_
  have hs : ∀ v : Bits ι → ℂ, nv ((-1 : ℂ) • v) = nv v := by
    intro v
    simp [nv, WithLp.toLp_neg]
  rw [hs, (queryMat_iso h₁ inp out hw).nv, (queryMat_iso h₂ inp out hw).nv]
  linarith

end Gates

end QubitTracking.Dev.Q713BCore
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

lemma lift_one {ρ : α → β} (hρ : Function.Injective ρ) : lift ρ (1 : Matrix (Bits α) (Bits α) ℂ) = 1 := by
  classical
  ext f g
  unfold lift
  by_cases h : f = g
  · subst h; simp
  · rw [one_apply_ne h]
    split_ifs with hc
    · rw [one_apply_ne]
      intro he
      apply h
      rw [← ext'_eq_of hρ g f (fun i hi => (hc i hi).symm), he,
        ext'_eq_of hρ g g (fun _ _ => rfl)]
    · rfl

lemma lift_mul {ρ : α → β} (hρ : Function.Injective ρ) (M N : Matrix (Bits α) (Bits α) ℂ) :
    lift ρ (M * N) = lift ρ M * lift ρ N := by
  classical
  ext f h
  have e : (lift ρ M * lift ρ N) f h = (lift ρ M *ᵥ (fun g => lift ρ N g h)) f := rfl
  rw [e, lift_mulVec hρ]
  by_cases hfh : ∀ i, (∀ j, ρ j ≠ i) → f i = h i
  · have e1 : ∀ y, lift ρ N (ext' ρ y f) h = N y (h ∘ ρ) := by
      intro y
      unfold lift
      rw [if_pos (fun i hi => (ext'_off ρ y f i hi).trans (hfh i hi)), ext'_comp hρ]
    simp_rw [e1]
    unfold lift
    rw [if_pos hfh, mul_apply]
  · have e1 : ∀ y, lift ρ N (ext' ρ y f) h = 0 := by
      intro y
      unfold lift
      rw [if_neg]
      exact fun hc => hfh (fun i hi => (ext'_off ρ y f i hi).symm.trans (hc i hi))
    simp_rw [e1, mul_zero, Finset.sum_const_zero]
    unfold lift
    rw [if_neg hfh]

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

lemma gate_map_mat {κ : Type} {inLen outLen : κ → ℕ} {ρ : α → β} (hρ : Function.Injective ρ)
    (orc : OracleAssign κ inLen outLen) (g : Gate α κ inLen outLen) :
    (g.map ρ).mat orc = lift ρ (g.mat orc) := by
  cases g with
  | one c U =>
    show onWires (fun _ : Fin 1 => ρ c) _ = lift ρ (onWires (fun _ : Fin 1 => c) _)
    rw [lift_onWires hρ]; rfl
  | two c₁ c₂ U =>
    show onWires (pairWires (ρ c₁) (ρ c₂)) _ = lift ρ (onWires (pairWires c₁ c₂) _)
    rw [lift_onWires hρ]
    congr 1
    funext i
    fin_cases i <;> rfl
  | query k inp out =>
    show queryMat (orc k) (ρ ∘ inp) (ρ ∘ out) = lift ρ (queryMat (orc k) inp out)
    rw [lift_queryMat hρ]

lemma circMat_mulVec {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen)
    (gs : List (Gate β κ inLen outLen)) (ψ : Bits β → ℂ) :
    circMat orc gs *ᵥ ψ = Q713BCore.run (fun g => g.mat orc) gs ψ := by
  unfold circMat
  rw [Q713BCore.foldl_mul_mulVec, one_mulVec]

lemma circMat_append {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen)
    (gs hs : List (Gate β κ inLen outLen)) :
    circMat orc (gs ++ hs) = circMat orc hs * circMat orc gs := by
  refine Matrix.ext_iff_mulVec.2 fun ψ => ?_
  rw [← mulVec_mulVec, circMat_mulVec, circMat_mulVec, circMat_mulVec, Q713BCore.run_append]

lemma circMat_nil {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen) :
    circMat orc ([] : List (Gate β κ inLen outLen)) = 1 := rfl

lemma circMat_cons {κ : Type} {inLen outLen : κ → ℕ} (orc : OracleAssign κ inLen outLen)
    (g : Gate β κ inLen outLen) (gs : List (Gate β κ inLen outLen)) :
    circMat orc (g :: gs) = circMat orc gs * g.mat orc := by
  have : circMat orc [g] = g.mat orc := by simp [circMat]
  rw [show g :: gs = [g] ++ gs from rfl, circMat_append, this]

lemma circMat_map {κ : Type} {inLen outLen : κ → ℕ} {ρ : α → β} (hρ : Function.Injective ρ)
    (orc : OracleAssign κ inLen outLen) (gs : List (Gate α κ inLen outLen)) :
    circMat orc (gs.map (Gate.map ρ)) = lift ρ (circMat orc gs) := by
  induction gs with
  | nil => rw [List.map_nil, circMat_nil, circMat_nil, lift_one hρ]
  | cons g gs ih =>
    rw [List.map_cons, circMat_cons, circMat_cons, ih, gate_map_mat hρ, lift_mul hρ]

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
/-! The information-theoretic core of direct-product hardness: a Schur-test bound for a hidden
random flag `A ⊆ B` in `𝔽₂^m`. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713K

abbrev F2 := ZMod 2

/-! ### elementary facts over `𝔽₂` -/

lemma sgn_add (a b : F2) : sgn (a + b) = sgn a * sgn b := by
  have h : ∀ x : F2, x = 0 ∨ x = 1 := by decide
  have h2 : ((1 : F2) + 1) = 0 := by decide
  have v1 : (1 : F2).val = 1 := rfl
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [sgn, h2, v1]

lemma norm_sgn (a : F2) : ‖sgn a‖ = 1 := by
  unfold sgn
  rw [norm_pow, norm_neg, norm_one, one_pow]

lemma normSq_sgn (a : F2) : Complex.normSq (sgn a) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_sgn, one_pow]

lemma vec_add_self {ι : Type} (x : ι → F2) : x + x = 0 := by
  funext i; exact CharTwo.add_self_eq_zero _

lemma vec_sub_eq_add {ι : Type} (x y : ι → F2) : x - y = x + y := by
  funext i; exact CharTwo.sub_eq_add _ _

lemma vec_add_cancel {ι : Type} (x y : ι → F2) : x + (x + y) = y := by
  rw [← add_assoc, vec_add_self, zero_add]

/-! ### transvections -/

section Transvection

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `x ↦ x + (φ·x) w`, an involution when `φ·w = 0`. -/
def tv (w φ : ι → F2) (h : φ ⬝ᵥ w = 0) : GL ι F2 :=
  have key : (1 + vecMulVec w φ) * (1 + vecMulVec w φ) = (1 : Matrix ι ι F2) := by
    have h0 : vecMulVec w φ * vecMulVec w φ = 0 := by
      rw [vecMulVec_mul_vecMulVec, h]
      ext i j; simp [vecMulVec_apply]
    have h1 : vecMulVec w φ + vecMulVec w φ = 0 := by
      ext i j; exact CharTwo.add_self_eq_zero _
    rw [add_mul, mul_add, mul_add, h0, one_mul, one_mul, mul_one, add_zero, add_assoc, h1, add_zero]
  ⟨1 + vecMulVec w φ, 1 + vecMulVec w φ, key, key⟩

lemma tv_mulVec (w φ : ι → F2) (h : φ ⬝ᵥ w = 0) (x : ι → F2) :
    (tv w φ h : Matrix ι ι F2) *ᵥ x = x + (φ ⬝ᵥ x) • w := by
  show (1 + vecMulVec w φ) *ᵥ x = _
  rw [add_mulVec, one_mulVec]
  congr 1
  funext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma tv_transpose_mulVec (w φ : ι → F2) (h : φ ⬝ᵥ w = 0) (x : ι → F2) :
    (tv w φ h : Matrix ι ι F2)ᵀ *ᵥ x = x + (w ⬝ᵥ x) • φ := by
  show (1 + vecMulVec w φ)ᵀ *ᵥ x = _
  rw [transpose_add, transpose_one, add_mulVec, one_mulVec]
  congr 1
  funext i
  simp only [mulVec, dotProduct, transpose_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma tv_inv (w φ : ι → F2) (h : φ ⬝ᵥ w = 0) : (tv w φ h)⁻¹ = tv w φ h := rfl

/-- Two vectors, each nonzero somewhere on a set `I` of coordinates, are both detected by one
functional supported on `I`. -/
lemma exists_detect (I : ι → Prop) (y y' : ι → F2) (hy : ∃ i, I i ∧ y i ≠ 0)
    (hy' : ∃ i, I i ∧ y' i ≠ 0) :
    ∃ φ : ι → F2, (∀ i, ¬ I i → φ i = 0) ∧ φ ⬝ᵥ y = 1 ∧ φ ⬝ᵥ y' = 1 := by
  have one : ∀ x : F2, x ≠ 0 → x = 1 := by decide
  have zo : ∀ x : F2, x ≠ 1 → x = 0 := by decide
  obtain ⟨i, hi, h1⟩ := hy
  obtain ⟨j, hj, h2⟩ := hy'
  have single : ∀ k, I k → ∀ l, ¬ I l → (Pi.single k (1 : F2) : ι → F2) l = 0 := by
    intro k hk l hl
    rw [Pi.single_eq_of_ne]
    rintro rfl; exact hl hk
  by_cases a : y j = 1
  · refine ⟨Pi.single j 1, single j hj, ?_, ?_⟩
    · rw [single_dotProduct, one_mul, a]
    · rw [single_dotProduct, one_mul, one _ h2]
  by_cases b : y' i = 1
  · refine ⟨Pi.single i 1, single i hi, ?_, ?_⟩
    · rw [single_dotProduct, one_mul, one _ h1]
    · rw [single_dotProduct, one_mul, b]
  refine ⟨Pi.single i 1 + Pi.single j 1, fun l hl => ?_, ?_, ?_⟩
  · rw [Pi.add_apply, single i hi l hl, single j hj l hl, add_zero]
  · rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, one _ h1,
      zo _ a, add_zero]
  · rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, zo _ b,
      one _ h2, zero_add]

end Transvection

/-! ### the Schur test -/

lemma schur {α : Type} [Fintype α] (R : α → α → ℝ) (h u : α → ℝ) (lam : ℝ)
    (hR : ∀ x y, 0 ≤ R x y) (hsym : ∀ x y, R x y = R y x) (hh : ∀ x, 0 < h x)
    (hrow : ∀ x, ∑ y, R x y * h y ≤ lam * h x) :
    ∑ x, ∑ y, R x y * (u x * u y) ≤ lam * ∑ x, u x ^ 2 := by
  have step : ∀ x y, R x y * (u x * u y) ≤
      (R x y * h y * (u x ^ 2 / h x) + R y x * h x * (u y ^ 2 / h y)) / 2 := by
    intro x y
    have hx := hh x
    have hy := hh y
    have key : u x * u y ≤ (h y * (u x ^ 2 / h x) + h x * (u y ^ 2 / h y)) / 2 := by
      have e : (h y * (u x ^ 2 / h x) + h x * (u y ^ 2 / h y)) / 2 - u x * u y =
          (h y * u x - h x * u y) ^ 2 / (2 * h x * h y) := by
        field_simp
        ring
      have : 0 ≤ (h y * u x - h x * u y) ^ 2 / (2 * h x * h y) :=
        div_nonneg (sq_nonneg _) (by positivity)
      linarith
    refine (mul_le_mul_of_nonneg_left key (hR x y)).trans_eq ?_
    rw [hsym y x]
    ring
  have half : ∑ x, ∑ y, R x y * h y * (u x ^ 2 / h x) ≤ lam * ∑ x, u x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul]
    have hx := hh x
    refine (mul_le_mul_of_nonneg_right (hrow x) (div_nonneg (sq_nonneg _) hx.le)).trans_eq ?_
    field_simp
  calc ∑ x, ∑ y, R x y * (u x * u y)
      ≤ ∑ x, ∑ y, (R x y * h y * (u x ^ 2 / h x) + R y x * h x * (u y ^ 2 / h y)) / 2 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => step x y
    _ = (∑ x, ∑ y, R x y * h y * (u x ^ 2 / h x) +
          ∑ x, ∑ y, R y x * h x * (u y ^ 2 / h y)) / 2 := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
    _ = ∑ x, ∑ y, R x y * h y * (u x ^ 2 / h x) := by
        rw [Finset.sum_comm (f := fun x y => R y x * h x * (u y ^ 2 / h y))]
        ring
    _ ≤ lam * ∑ x, u x ^ 2 := half

/-! ### coordinate subspaces and a random flag -/

variable {m : ℕ}

/-- Vectors supported on the first `t` coordinates. -/
def Co (t : ℕ) (x : Fin m → F2) : Prop := ∀ j : Fin m, t ≤ j.val → x j = 0

instance (t : ℕ) : DecidablePred (Co (m := m) t) := fun x => by unfold Co; infer_instance

/-- Membership in the random subspace `H(Co t)`. -/
def Sub (H : GL (Fin m) F2) (t : ℕ) (q : Fin m → F2) : Prop :=
  Co t ((↑H⁻¹ : Matrix (Fin m) (Fin m) F2) *ᵥ q)

instance (H : GL (Fin m) F2) (t : ℕ) : DecidablePred (Sub H t) := fun x => by
  unfold Sub; infer_instance

lemma Co_zero (t : ℕ) : Co t (0 : Fin m → F2) := fun _ _ => rfl

lemma Co_add {t : ℕ} {x y : Fin m → F2} (hx : Co t x) (hy : Co t y) : Co t (x + y) := fun j hj => by
  rw [Pi.add_apply, hx j hj, hy j hj, add_zero]

lemma Co_mono {s t : ℕ} (h : s ≤ t) {x : Fin m → F2} (hx : Co s x) : Co t x :=
  fun j hj => hx j (h.trans hj)

lemma Sub_zero (H : GL (Fin m) F2) (t : ℕ) : Sub H t 0 := by
  unfold Sub; rw [mulVec_zero]; exact Co_zero t

lemma Sub_add {H : GL (Fin m) F2} {t : ℕ} {x y : Fin m → F2} (hx : Sub H t x) (hy : Sub H t y) :
    Sub H t (x + y) := by
  unfold Sub at *; rw [mulVec_add]; exact Co_add hx hy

lemma Sub_mono {H : GL (Fin m) F2} {s t : ℕ} (h : s ≤ t) {x : Fin m → F2} (hx : Sub H s x) :
    Sub H t x := Co_mono h hx

lemma card_Co (t : ℕ) (ht : t ≤ m) :
    (Finset.univ.filter (fun x : Fin m → F2 => Co t x)).card = 2 ^ t := by
  rw [← Fintype.card_subtype]
  have e : {x : Fin m → F2 // Co t x} ≃ (Fin t → F2) :=
    { toFun := fun x i => x.1 (Fin.castLE ht i)
      invFun := fun y => ⟨fun j => if h : j.val < t then y ⟨j.val, h⟩ else 0,
        fun j hj => dif_neg (not_lt.2 hj)⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext j
        by_cases h : j.val < t
        · simp only [dif_pos h]; exact congrArg x.1 (Fin.ext rfl)
        · simp only [dif_neg h]; exact (x.2 j (not_lt.1 h)).symm
      right_inv := fun y => by
        funext i
        simp }
  rw [Fintype.card_congr e]
  simp [ZMod.card]

lemma card_image_mulVec (H : GL (Fin m) F2) (P : (Fin m → F2) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun q => P ((↑H⁻¹ : Matrix (Fin m) (Fin m) F2) *ᵥ q))).card =
      (Finset.univ.filter P).card := by
  refine Finset.card_nbij' (fun q => (↑H⁻¹ : Matrix (Fin m) (Fin m) F2) *ᵥ q)
    (fun q => (↑H : Matrix (Fin m) (Fin m) F2) *ᵥ q) ?_ ?_ ?_ ?_
  · intro q hq
    simpa using hq
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq ⊢
    rwa [mulVec_mulVec, Units.inv_mul, one_mulVec]
  · intro q _
    simp only [mulVec_mulVec, Units.mul_inv, one_mulVec]
  · intro q _
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec]

lemma card_Sub (H : GL (Fin m) F2) (t : ℕ) (ht : t ≤ m) :
    (Finset.univ.filter (fun x => Sub H t x)).card = 2 ^ t := by
  rw [← card_Co t ht]
  exact card_image_mulVec H (Co t)

lemma sub_prob_eq (t : ℕ) (p p' : Fin m → F2) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    ∑ H : GL (Fin m) F2, (if Sub H t p then (1 : ℝ) else 0) =
      ∑ H : GL (Fin m) F2, (if Sub H t p' then (1 : ℝ) else 0) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hp'
  obtain ⟨φ, _, h1, h2⟩ := exists_detect (fun _ : Fin m => True) p p' ⟨i, trivial, hi⟩
    ⟨j, trivial, hj⟩
  have h0 : φ ⬝ᵥ (p + p') = 0 := by
    rw [dotProduct_add, h1, h2]; exact CharTwo.add_self_eq_zero _
  have hmap : (tv (p + p') φ h0 : Matrix (Fin m) (Fin m) F2) *ᵥ p = p' := by
    rw [tv_mulVec, h1, one_smul, vec_add_cancel]
  have hinv : (tv (p + p') φ h0)⁻¹ = tv (p + p') φ h0 := tv_inv _ _ _
  generalize tv (p + p') φ h0 = T at hmap hinv
  have hTT : T * T = 1 := by
    conv_lhs => arg 2; rw [← hinv]
    exact mul_inv_cancel _
  have hmap' : (T : Matrix (Fin m) (Fin m) F2) *ᵥ p' = p := by
    rw [← hmap, mulVec_mulVec, ← Units.val_mul, hTT, Units.val_one, one_mulVec]
  refine Fintype.sum_equiv (Equiv.mulLeft T) _ _ fun H => ?_
  refine if_congr ?_ rfl rfl
  unfold Sub
  rw [Equiv.coe_mulLeft, _root_.mul_inv_rev, hinv, Units.val_mul, ← mulVec_mulVec, hmap']

/-- A fixed nonzero vector lies in a random `t`-dimensional subspace with probability at most
`2^t / 2^m`. -/
lemma sub_prob (t : ℕ) (ht : t ≤ m) (p : Fin m → F2) (hp : p ≠ 0) :
    (∑ H : GL (Fin m) F2, (if Sub H t p then (1 : ℝ) else 0)) * 2 ^ m ≤
      (Fintype.card (GL (Fin m) F2) : ℝ) * 2 ^ t := by
  set P := ∑ H : GL (Fin m) F2, (if Sub H t p then (1 : ℝ) else 0) with hP
  set N := (Fintype.card (GL (Fin m) F2) : ℝ) with hN
  have tot : ∑ q : Fin m → F2, ∑ H : GL (Fin m) F2, (if Sub H t q then (1 : ℝ) else 0) =
      N * 2 ^ t := by
    rw [Finset.sum_comm]
    have : ∀ H : GL (Fin m) F2, ∑ q : Fin m → F2, (if Sub H t q then (1 : ℝ) else 0) = 2 ^ t := by
      intro H
      rw [Finset.sum_boole, card_Sub H t ht]
      push_cast; rfl
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have z : ∑ H : GL (Fin m) F2, (if Sub H t 0 then (1 : ℝ) else 0) = N := by
    simp only [if_pos (Sub_zero _ t), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hN]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin m → F2)), z] at tot
  have c : ∑ q ∈ Finset.univ.erase (0 : Fin m → F2),
      (∑ H : GL (Fin m) F2, (if Sub H t q then (1 : ℝ) else 0)) =
      ((2 : ℝ) ^ m - 1) * P := by
    rw [Finset.sum_congr rfl (fun q hq => sub_prob_eq t q p (Finset.ne_of_mem_erase hq) hp),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul,
      Finset.card_univ]
    have : Fintype.card (Fin m → F2) = 2 ^ m := by simp [ZMod.card]
    rw [this, Nat.cast_sub Nat.one_le_two_pow]
    push_cast; rfl
  rw [c] at tot
  have hPN : P ≤ N := by
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun H _ => ?_).trans_eq ?_
    · split_ifs <;> norm_num
    · simp [hN]
  nlinarith

/-! ### the quadratic form of the random flag -/

/-- Expanding `∑_{b ∈ B} (∑_{q ∈ b + A} u q)^2`. -/
lemma flag_expand (H : GL (Fin m) F2) (k k' : ℕ) (hk : k ≤ k') (hkm : k ≤ m)
    (u : (Fin m → F2) → ℝ) :
    ∑ b : Fin m → F2, (if Sub H k' b then (∑ q, if Sub H k (q + b) then u q else 0) ^ 2 else 0) =
      2 ^ k * ∑ q, ∑ q', (if Sub H k' q ∧ Sub H k (q + q') then (1 : ℝ) else 0) * (u q * u q') := by
  have e : ∀ b : Fin m → F2,
      (if Sub H k' b then (∑ q, if Sub H k (q + b) then u q else 0) ^ 2 else 0) =
      ∑ q, ∑ q', (if Sub H k' b ∧ Sub H k (q + b) ∧ Sub H k (q' + b) then (1 : ℝ) else 0) *
        (u q * u q') := by
    intro b
    by_cases h : Sub H k' b
    · rw [if_pos h, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
      by_cases h1 : Sub H k (q + b) <;> by_cases h2 : Sub H k (q' + b) <;> simp [h, h1, h2]
    · simp [h]
  simp only [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc ((2 : ℝ) ^ k)]
  congr 1
  have key : ∀ b : Fin m → F2, (Sub H k' b ∧ Sub H k (q + b) ∧ Sub H k (q' + b)) ↔
      (Sub H k (q + b) ∧ (Sub H k' q ∧ Sub H k (q + q'))) := by
    intro b
    have e1 : (q + b) + (q' + b) = q + q' := by
      funext i
      simp only [Pi.add_apply]
      linear_combination (CharTwo.add_self_eq_zero (b i))
    have e2 : (q + b) + (q + q') = q' + b := by
      funext i
      simp only [Pi.add_apply]
      linear_combination (CharTwo.add_self_eq_zero (q i))
    constructor
    · rintro ⟨hb, h1, h2⟩
      refine ⟨h1, ?_, ?_⟩
      · have := Sub_add (Sub_mono hk h1) hb
        have e3 : (q + b) + b = q := by rw [add_assoc, vec_add_self, add_zero]
        rwa [e3] at this
      · rw [← e1]; exact Sub_add h1 h2
    · rintro ⟨h1, hq, h3⟩
      refine ⟨?_, h1, ?_⟩
      · have := Sub_add hq (Sub_mono hk h1)
        rwa [vec_add_cancel] at this
      · rw [← e2]; exact Sub_add h1 h3
  simp only [key]
  by_cases hc : Sub H k' q ∧ Sub H k (q + q')
  · simp only [hc, and_self, and_true, if_true, mul_one]
    rw [Finset.sum_boole]
    have : (Finset.univ.filter (fun b => Sub H k (q + b))).card =
        (Finset.univ.filter (fun b => Sub H k b)).card := by
      refine Finset.card_nbij' (fun b => q + b) (fun b => q + b) ?_ ?_ ?_ ?_
      · intro b hb; simpa using hb
      · intro b hb
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb ⊢
        rwa [vec_add_cancel]
      · intro b _; exact vec_add_cancel _ _
      · intro b _; exact vec_add_cancel _ _
    rw [this, card_Sub H k hkm]
    push_cast; rfl
  · simp [hc]

/-- The norm bound `‖𝔼 P_{A,B}‖ ≤ 2^{1-j}`, in unnormalised form (`k = 2j`, `dim A = k`,
`codim B = k`). -/
lemma flag_bound (j k k' : ℕ) (hk2 : k = 2 * j) (hk : k ≤ k') (hm : k' + k = m)
    (u : (Fin m → F2) → ℝ) :
    ∑ H : GL (Fin m) F2, ∑ b : Fin m → F2,
        (if Sub H k' b then (∑ q, if Sub H k (q + b) then u q else 0) ^ 2 else 0) ≤
      2 ^ k * ((Fintype.card (GL (Fin m) F2) : ℝ) * (2 * 2 ^ j)) * ∑ q, u q ^ 2 := by
  have hkm : k ≤ m := by omega
  have hk'm : k' ≤ m := by omega
  set N := (Fintype.card (GL (Fin m) F2) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  set R : (Fin m → F2) → (Fin m → F2) → ℝ := fun q q' =>
    ∑ H : GL (Fin m) F2, (if Sub H k' q ∧ Sub H k (q + q') then (1 : ℝ) else 0) with hR
  have lhs : ∑ H : GL (Fin m) F2, ∑ b : Fin m → F2,
      (if Sub H k' b then (∑ q, if Sub H k (q + b) then u q else 0) ^ 2 else 0) =
      2 ^ k * ∑ q, ∑ q', R q q' * (u q * u q') := by
    simp only [flag_expand _ k k' hk hkm, ← Finset.mul_sum, hR, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
  rw [lhs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set h : (Fin m → F2) → ℝ := fun q => if q = 0 then 2 ^ j else 1 with hh
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have h2k : (2 : ℝ) ^ k = 2 ^ j * 2 ^ j := by rw [hk2, two_mul, pow_add]
  refine schur R h u _ (fun q q' => ?_) (fun q q' => ?_) (fun q => ?_) (fun q => ?_)
  · exact Finset.sum_nonneg fun H _ => by split_ifs <;> norm_num
  · refine Finset.sum_congr rfl fun H _ => if_congr ?_ rfl rfl
    have hc : q + q' = q' + q := add_comm _ _
    constructor
    · rintro ⟨a, b⟩
      refine ⟨?_, hc ▸ b⟩
      have := Sub_add a (Sub_mono hk b)
      rwa [vec_add_cancel] at this
    · rintro ⟨a, b⟩
      refine ⟨?_, hc.symm ▸ b⟩
      have := Sub_add a (Sub_mono hk b)
      rwa [vec_add_cancel] at this
  · simp only [hh]; split_ifs <;> positivity
  · have row : ∀ H : GL (Fin m) F2,
        ∑ q', (if Sub H k' q ∧ Sub H k (q + q') then (1 : ℝ) else 0) * h q' ≤
        (if Sub H k' q then (1 : ℝ) else 0) * (2 ^ k + (2 ^ j - 1)) := by
      intro H
      by_cases hq : Sub H k' q
      swap
      · simp [hq]
      simp only [hq, true_and, if_true, one_mul]
      have split : ∀ q', (if Sub H k (q + q') then (1 : ℝ) else 0) * h q' =
          (if Sub H k (q + q') then (1 : ℝ) else 0) +
          (if q' = 0 then (if Sub H k (q + q') then (2 ^ j - 1 : ℝ) else 0) else 0) := by
        intro q'
        simp only [hh]
        split_ifs <;> ring
      simp only [split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine add_le_add (le_of_eq ?_) ?_
      · rw [Finset.sum_boole]
        have : (Finset.univ.filter (fun q' => Sub H k (q + q'))).card =
            (Finset.univ.filter (fun b => Sub H k b)).card := by
          refine Finset.card_nbij' (fun b => q + b) (fun b => q + b) ?_ ?_ ?_ ?_
          · intro b hb; simpa using hb
          · intro b hb
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hb ⊢
            rwa [vec_add_cancel]
          · intro b _; exact vec_add_cancel _ _
          · intro b _; exact vec_add_cancel _ _
        rw [this, card_Sub H k hkm]
        push_cast; rfl
      · split_ifs
        · exact le_rfl
        · linarith
    have total : ∑ q', R q q' * h q' ≤
        (∑ H : GL (Fin m) F2, (if Sub H k' q then (1 : ℝ) else 0)) * (2 ^ k + (2 ^ j - 1)) := by
      rw [Finset.sum_mul]
      simp only [hR, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun H _ => row H
    by_cases hq : q = 0
    · subst hq
      have : ∀ H : GL (Fin m) F2, (if Sub H k' (0 : Fin m → F2) then (1 : ℝ) else 0) = 1 :=
        fun H => if_pos (Sub_zero _ _)
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hN] at total
      refine total.trans ?_
      simp only [hh, if_true]
      have e : N * (2 * 2 ^ j) * 2 ^ j = N * (2 * 2 ^ k) := by rw [h2k]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hN0
      have : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have pr := sub_prob k' hk'm q hq
      set P := ∑ H : GL (Fin m) F2, (if Sub H k' q then (1 : ℝ) else 0) with hP
      have hP0 : 0 ≤ P := Finset.sum_nonneg fun H _ => by split_ifs <;> norm_num
      have pr' : P * 2 ^ k ≤ N := by
        have e : (2 : ℝ) ^ m = 2 ^ k * 2 ^ k' := by rw [← pow_add]; congr 1; omega
        rw [e, ← mul_assoc] at pr
        exact le_of_mul_le_mul_right pr (by positivity)
      refine total.trans ?_
      simp only [hh, if_neg hq, mul_one]
      have a : P * (2 ^ k + (2 ^ j - 1)) ≤ P * 2 ^ k * 2 := by
        have : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) hP0
      have b : N * 2 ≤ N * (2 * 2 ^ j) :=
        mul_le_mul_of_nonneg_left (by linarith) hN0
      linarith

/-! ### the core estimate -/

/-- Fixing the outcome: the average over the shifts and the flag of the squared overlap with the
coset state, restricted to the success event. -/
lemma core_one (j k k' : ℕ) (hk2 : k = 2 * j) (hk : k ≤ k') (hm : k' + k = m)
    (ρ : (Fin m → F2) → ℂ) (p r : Fin m → F2) :
    ∑ H : GL (Fin m) F2, ∑ y : Fin m → F2, ∑ β : Fin m → F2,
        (if Sub H k' (p + y) ∧
            (∀ i : Fin m, i.val < k → ((↑H : Matrix (Fin m) (Fin m) F2)ᵀ *ᵥ (r + β)) i = 0)
          then Complex.normSq (∑ q, if Sub H k (q + y) then sgn ((q + y) ⬝ᵥ β) * ρ q else 0)
          else 0) ≤
      2 ^ (m - k) * (2 ^ k * ((Fintype.card (GL (Fin m) F2) : ℝ) * (2 * 2 ^ j)) *
        ∑ q, Complex.normSq (ρ q)) := by
  have hkm : k ≤ m := by omega
  have hann : ∀ H : GL (Fin m) F2,
      (Finset.univ.filter (fun β : Fin m → F2 =>
        ∀ i : Fin m, i.val < k → ((↑H : Matrix (Fin m) (Fin m) F2)ᵀ *ᵥ (r + β)) i = 0)).card =
      2 ^ (m - k) := by
    intro H
    have c1 : (Finset.univ.filter (fun w : Fin m → F2 => ∀ i : Fin m, i.val < k → w i = 0)).card =
        2 ^ (m - k) := by
      rw [← card_Co (m := m) (m - k) (by omega)]
      refine Finset.card_nbij' (fun w => w ∘ Fin.rev) (fun w => w ∘ Fin.rev) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
        intro i hi
        refine hw (Fin.rev i) ?_
        rw [Fin.val_rev]; omega
      · intro w hw
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
        intro i hi
        refine hw (Fin.rev i) ?_
        rw [Fin.val_rev]; omega
      · intro w _; funext i; simp
      · intro w _; funext i; simp
    rw [← c1]
    have hT : ∀ (A B : Matrix (Fin m) (Fin m) F2), A * B = 1 → ∀ w, Aᵀ *ᵥ (Bᵀ *ᵥ w) = w →
        True := fun _ _ _ _ _ => trivial
    have i1 : ((↑H : Matrix (Fin m) (Fin m) F2)ᵀ) * ((↑H⁻¹ : Matrix (Fin m) (Fin m) F2)ᵀ) = 1 := by
      rw [← transpose_mul, Units.inv_mul, transpose_one]
    have i2 : ((↑H⁻¹ : Matrix (Fin m) (Fin m) F2)ᵀ) * ((↑H : Matrix (Fin m) (Fin m) F2)ᵀ) = 1 := by
      rw [← transpose_mul, Units.mul_inv, transpose_one]
    refine Finset.card_nbij' (fun β => (↑H : Matrix (Fin m) (Fin m) F2)ᵀ *ᵥ (r + β))
      (fun w => r + ((↑H⁻¹ : Matrix (Fin m) (Fin m) F2)ᵀ *ᵥ w)) ?_ ?_ ?_ ?_
    · intro β hβ; simpa using hβ
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
      rw [vec_add_cancel, mulVec_mulVec, i1, one_mulVec]
      exact hw
    · intro β _
      simp only [mulVec_mulVec, i2, one_mulVec, vec_add_cancel]
    · intro w _
      simp only [vec_add_cancel, mulVec_mulVec, i1, one_mulVec]
  set u : (Fin m → F2) → ℝ := fun q => ‖ρ (p + q)‖ with hu
  have usq : ∑ q, u q ^ 2 = ∑ q, Complex.normSq (ρ q) := by
    refine Fintype.sum_equiv (Equiv.addLeft p) _ _ fun q => ?_
    rw [Complex.normSq_eq_norm_sq]; rfl
  have one : ∀ H : GL (Fin m) F2, ∑ y : Fin m → F2, ∑ β : Fin m → F2,
      (if Sub H k' (p + y) ∧
          (∀ i : Fin m, i.val < k → ((↑H : Matrix (Fin m) (Fin m) F2)ᵀ *ᵥ (r + β)) i = 0)
        then Complex.normSq (∑ q, if Sub H k (q + y) then sgn ((q + y) ⬝ᵥ β) * ρ q else 0)
        else 0) ≤
      2 ^ (m - k) * ∑ b : Fin m → F2,
        (if Sub H k' b then (∑ q, if Sub H k (q + b) then u q else 0) ^ 2 else 0) := by
    intro H
    rw [Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.addLeft p) (fun y => ∑ β : Fin m → F2,
      (if Sub H k' (p + y) ∧
          (∀ i : Fin m, i.val < k → ((↑H : Matrix (Fin m) (Fin m) F2)ᵀ *ᵥ (r + β)) i = 0)
        then Complex.normSq (∑ q, if Sub H k (q + y) then sgn ((q + y) ⬝ᵥ β) * ρ q else 0)
        else 0))]
    refine Finset.sum_le_sum fun b _ => ?_
    simp only [Equiv.coe_addLeft, vec_add_cancel]
    by_cases hb : Sub H k' b
    swap
    · simp [hb]
    rw [if_pos hb]
    simp only [hb, true_and]
    have bound : ∀ β : Fin m → F2,
        (∀ i : Fin m, i.val < k → ((↑H : Matrix (Fin m) (Fin m) F2)ᵀ *ᵥ (r + β)) i = 0) →
        Complex.normSq (∑ q, if Sub H k (q + (p + b)) then sgn ((q + (p + b)) ⬝ᵥ β) * ρ q else 0) ≤
          (∑ q, if Sub H k (q + b) then u q else 0) ^ 2 := by
      intro β hβ
      have reidx : (∑ q, if Sub H k (q + (p + b)) then sgn ((q + (p + b)) ⬝ᵥ β) * ρ q else 0) =
          ∑ q, if Sub H k (q + b) then sgn ((q + b) ⬝ᵥ β) * ρ (p + q) else 0 := by
        rw [← Equiv.sum_comp (Equiv.addLeft p)
          (fun q => if Sub H k (q + (p + b)) then sgn ((q + (p + b)) ⬝ᵥ β) * ρ q else 0)]
        refine Finset.sum_congr rfl fun q _ => ?_
        have e : p + q + (p + b) = q + b := by
          funext i
          simp only [Pi.add_apply]
          linear_combination (CharTwo.add_self_eq_zero (p i))
        simp only [Equiv.coe_addLeft, e]
      rw [reidx, Complex.normSq_eq_norm_sq]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      split_ifs
      · rw [norm_mul, norm_sgn, one_mul]
      · rw [norm_zero]
    refine (Finset.sum_le_sum (g := fun β : Fin m → F2 =>
      if (∀ i : Fin m, i.val < k → ((↑H : Matrix (Fin m) (Fin m) F2)ᵀ *ᵥ (r + β)) i = 0)
      then (∑ q, if Sub H k (q + b) then u q else 0) ^ 2 else 0) fun β _ => ?_).trans_eq ?_
    · split_ifs with h
      · exact bound β h
      · exact le_rfl
    · rw [← Finset.sum_filter, Finset.sum_const, hann H, nsmul_eq_mul]
      push_cast; rfl
  refine (Finset.sum_le_sum fun H _ => one H).trans ?_
  rw [← Finset.mul_sum, ← usq]
  exact mul_le_mul_of_nonneg_left (flag_bound j k k' hk2 hk hm u) (by positivity)

/-- The core estimate summed over all outcomes `f`: for vectors `ρ f` with
`∑_f |ρ f q|² ≤ C` for every `q`. -/
lemma core {Ω : Type} [Fintype Ω] (j k k' : ℕ) (hk2 : k = 2 * j) (hk : k ≤ k') (hm : k' + k = m)
    (ρ : Ω → (Fin m → F2) → ℂ) (p r : Ω → Fin m → F2) (C : ℝ)
    (hρ : ∀ q, ∑ f, Complex.normSq (ρ f q) ≤ C) :
    ∑ f, ∑ H : GL (Fin m) F2, ∑ y : Fin m → F2, ∑ β : Fin m → F2,
        (if Sub H k' (p f + y) ∧
            (∀ i : Fin m, i.val < k → ((↑H : Matrix (Fin m) (Fin m) F2)ᵀ *ᵥ (r f + β)) i = 0)
          then Complex.normSq (∑ q, if Sub H k (q + y) then sgn ((q + y) ⬝ᵥ β) * ρ f q else 0)
          else 0) ≤
      2 ^ (m - k) * (2 ^ k * ((Fintype.card (GL (Fin m) F2) : ℝ) * (2 * 2 ^ j)) * (2 ^ m * C)) := by
  refine (Finset.sum_le_sum fun f _ => core_one j k k' hk2 hk hm (ρ f) (p f) (r f)).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun q _ => hρ q).trans_eq ?_
  simp [ZMod.card]

end QubitTracking.Dev.Q713K
end

section
/-! Direct-product hardness in coordinates: subspace hiding by a hybrid argument, then the
information-theoretic bound. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713K

open QubitTracking.Dev.Q713BCore

/-! ### block coordinates -/

abbrev K (a m : ℕ) := Fin a ⊕ Fin m ⊕ Fin a

abbrev V (a m : ℕ) := K a m → F2

section Blocks

variable {a m : ℕ}

def bk (x1 : Fin a → F2) (x2 : Fin m → F2) (x3 : Fin a → F2) : V a m :=
  Sum.elim x1 (Sum.elim x2 x3)

def p1 (x : V a m) : Fin a → F2 := fun i => x (.inl i)
def p2 (x : V a m) : Fin m → F2 := fun i => x (.inr (.inl i))
def p3 (x : V a m) : Fin a → F2 := fun i => x (.inr (.inr i))

def split3 : V a m ≃ (Fin a → F2) × (Fin m → F2) × (Fin a → F2) where
  toFun x := (p1 x, p2 x, p3 x)
  invFun y := bk y.1 y.2.1 y.2.2
  left_inv x := by funext i; rcases i with i | i | i <;> rfl
  right_inv _ := rfl

lemma sum_V {M : Type*} [AddCommMonoid M] (f : V a m → M) :
    ∑ x, f x = ∑ x1 : Fin a → F2, ∑ x2 : Fin m → F2, ∑ x3 : Fin a → F2, f (bk x1 x2 x3) := by
  rw [← Equiv.sum_comp split3.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

lemma bk_eta (x : V a m) : bk (p1 x) (p2 x) (p3 x) = x := split3.left_inv x

lemma bk_add (x1 y1 : Fin a → F2) (x2 y2 : Fin m → F2) (x3 y3 : Fin a → F2) :
    bk x1 x2 x3 + bk y1 y2 y3 = bk (x1 + y1) (x2 + y2) (x3 + y3) := by
  funext i; rcases i with i | i | i <;> rfl

lemma dot_bk (x1 y1 : Fin a → F2) (x2 y2 : Fin m → F2) (x3 y3 : Fin a → F2) :
    bk x1 x2 x3 ⬝ᵥ bk y1 y2 y3 = x1 ⬝ᵥ y1 + (x2 ⬝ᵥ y2 + x3 ⬝ᵥ y3) := by
  simp only [dotProduct, Fintype.sum_sum_type]
  rfl

/-- The subspace of vectors with zero last block and middle block supported below `t`. -/
def E (t : ℕ) (x : V a m) : Prop := (∀ i, x (.inr (.inr i)) = 0) ∧ Co t (p2 x)

/-- Its annihilator. -/
def Fa (t : ℕ) (u : V a m) : Prop :=
  (∀ i, u (.inl i) = 0) ∧ ∀ j : Fin m, j.val < t → u (.inr (.inl j)) = 0

instance (t : ℕ) : DecidablePred (E (a := a) (m := m) t) := fun x => by unfold E; infer_instance
instance (t : ℕ) : DecidablePred (Fa (a := a) (m := m) t) := fun x => by unfold Fa; infer_instance

/-- `diag(1, H, 1)`. -/
def tm (H : Matrix (Fin m) (Fin m) F2) : Matrix (K a m) (K a m) F2 :=
  fromBlocks 1 0 0 (fromBlocks H 0 0 1)

lemma tm_mul (H H' : Matrix (Fin m) (Fin m) F2) : tm (a := a) H * tm H' = tm (H * H') := by
  unfold tm
  rw [fromBlocks_multiply]
  simp [fromBlocks_multiply]

lemma tm_one : tm (a := a) (1 : Matrix (Fin m) (Fin m) F2) = 1 := by
  unfold tm; rw [fromBlocks_one, fromBlocks_one]

def th (H : GL (Fin m) F2) : GL (K a m) F2 where
  val := tm (H : Matrix (Fin m) (Fin m) F2)
  inv := tm ((↑H⁻¹ : Matrix (Fin m) (Fin m) F2))
  val_inv := by rw [tm_mul, Units.mul_inv, tm_one]
  inv_val := by rw [tm_mul, Units.inv_mul, tm_one]

lemma th_one : th (a := a) (1 : GL (Fin m) F2) = 1 := Units.ext (by
  show tm (a := a) ((1 : GL (Fin m) F2) : Matrix (Fin m) (Fin m) F2) = 1
  rw [Units.val_one, tm_one])

lemma tm_mulVec (H : Matrix (Fin m) (Fin m) F2) (x1 : Fin a → F2) (x2 : Fin m → F2)
    (x3 : Fin a → F2) : tm H *ᵥ bk x1 x2 x3 = bk x1 (H *ᵥ x2) x3 := by
  unfold tm bk
  rw [fromBlocks_mulVec]
  simp [fromBlocks_mulVec]

lemma tm_transpose_mulVec (H : Matrix (Fin m) (Fin m) F2) (x1 : Fin a → F2) (x2 : Fin m → F2)
    (x3 : Fin a → F2) : (tm H)ᵀ *ᵥ bk x1 x2 x3 = bk x1 (Hᵀ *ᵥ x2) x3 := by
  have : (tm (a := a) H)ᵀ = tm Hᵀ := by
    unfold tm
    simp [fromBlocks_transpose]
  rw [this, tm_mulVec]

lemma E_bk (t : ℕ) (x1 : Fin a → F2) (x2 : Fin m → F2) (x3 : Fin a → F2) :
    E t (bk x1 x2 x3) ↔ x3 = 0 ∧ Co t x2 := by
  unfold E
  exact and_congr ⟨fun h => funext h, fun h i => congrFun h i⟩ Iff.rfl

lemma Fa_bk (t : ℕ) (x1 : Fin a → F2) (x2 : Fin m → F2) (x3 : Fin a → F2) :
    Fa t (bk x1 x2 x3) ↔ x1 = 0 ∧ ∀ j : Fin m, j.val < t → x2 j = 0 := by
  unfold Fa
  exact and_congr ⟨fun h => funext h, fun h i => congrFun h i⟩ Iff.rfl

lemma E_add {t : ℕ} {x y : V a m} (hx : E t x) (hy : E t y) : E t (x + y) :=
  ⟨fun i => by rw [Pi.add_apply, hx.1, hy.1, add_zero], Co_add hx.2 hy.2⟩

lemma E_mono {s t : ℕ} (h : s ≤ t) {x : V a m} (hx : E s x) : E t x := ⟨hx.1, Co_mono h hx.2⟩

lemma E_smul {t : ℕ} (c : F2) {x : V a m} (hx : E t x) : E t (c • x) :=
  ⟨fun i => by rw [Pi.smul_apply, hx.1, smul_zero],
    fun j hj => by
      show (c • x) _ = 0
      have : x (.inr (.inl j)) = 0 := hx.2 j hj
      rw [Pi.smul_apply, this, smul_zero]⟩

lemma Fa_iff (t : ℕ) (u : V a m) : Fa t u ↔ ∀ x : V a m, E t x → u ⬝ᵥ x = 0 := by
  constructor
  · intro h x hx
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases i with i | i | i
    · rw [h.1, zero_mul]
    · by_cases hi : i.val < t
      · rw [h.2 i hi, zero_mul]
      · have : x (.inr (.inl i)) = 0 := hx.2 i (not_lt.1 hi)
        rw [this, mul_zero]
    · rw [hx.1, mul_zero]
  · intro h
    have single : ∀ k : K a m, E t (Pi.single k 1) → u k = 0 := by
      intro k hk
      have := h _ hk
      rwa [dotProduct_single, mul_one] at this
    refine ⟨fun i => single _ ⟨fun l => ?_, fun l _ => ?_⟩, fun j hj => single _ ⟨fun l => ?_,
      fun l hl => ?_⟩⟩
    · rw [Pi.single_eq_of_ne (by simp)]
    · show (Pi.single (Sum.inl i) (1 : F2) : V a m) (.inr (.inl l)) = 0
      rw [Pi.single_eq_of_ne (by simp)]
    · rw [Pi.single_eq_of_ne (by simp)]
    · show (Pi.single (Sum.inr (Sum.inl j)) (1 : F2) : V a m) (.inr (.inl l)) = 0
      rw [Pi.single_eq_of_ne]
      simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq]
      rintro rfl
      omega

lemma card_E_top : (Finset.univ.filter (fun x : V a m => E m x)).card = 2 ^ (a + m) := by
  rw [← Fintype.card_subtype]
  have e : {x : V a m // E m x} ≃ (Fin a → F2) × (Fin m → F2) :=
    { toFun := fun x => (p1 x.1, p2 x.1)
      invFun := fun y => ⟨bk y.1 y.2 0, (E_bk _ _ _ _).2 ⟨rfl, fun j hj => absurd j.2 (not_lt.2 hj)⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        rcases i with i | i | i
        · rfl
        · rfl
        · exact (x.2.1 i).symm
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp [ZMod.card, pow_add]

lemma card_Fa_zero : (Finset.univ.filter (fun x : V a m => Fa 0 x)).card = 2 ^ (m + a) := by
  rw [← Fintype.card_subtype]
  have e : {x : V a m // Fa 0 x} ≃ (Fin m → F2) × (Fin a → F2) :=
    { toFun := fun x => (p2 x.1, p3 x.1)
      invFun := fun y => ⟨bk 0 y.1 y.2, (Fa_bk _ _ _ _).2 ⟨rfl, fun j hj => absurd hj (by omega)⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        rcases i with i | i | i
        · exact (x.2.1 i).symm
        · rfl
        · rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp [ZMod.card, pow_add]

lemma card_V : Fintype.card (V a m) = 2 ^ (a + (m + a)) := by
  simp [ZMod.card]

lemma card_E (t : ℕ) (ht : t ≤ m) :
    (Finset.univ.filter (fun x : V a m => E t x)).card = 2 ^ (a + t) := by
  rw [← Fintype.card_subtype]
  have c : Fintype.card {y : Fin m → F2 // Co t y} = 2 ^ t := by
    rw [Fintype.card_subtype]; exact card_Co t ht
  have e : {x : V a m // E t x} ≃ (Fin a → F2) × {y : Fin m → F2 // Co t y} :=
    { toFun := fun x => (p1 x.1, ⟨p2 x.1, x.2.2⟩)
      invFun := fun y => ⟨bk y.1 y.2.1 0, (E_bk _ _ _ _).2 ⟨rfl, y.2.2⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        rcases i with i | i | i
        · rfl
        · rfl
        · exact (x.2.1 i).symm
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, c]
  simp [ZMod.card, pow_add]

end Blocks

/-! ### the state, the success event and the oracles -/

section State

variable {a m : ℕ} (k k' : ℕ)

/-- The (unnormalised) coset-state amplitude in block coordinates. -/
noncomputable def amp (H : GL (Fin m) F2) (c g x : V a m) : ℂ :=
  if E k ((↑(th (a := a) H)⁻¹ : Matrix (K a m) (K a m) F2) *ᵥ (x + c)) then sgn ((x + c) ⬝ᵥ g)
  else 0

/-- The success event in block coordinates. -/
def ev (H : GL (Fin m) F2) (c g X Z : V a m) : Prop :=
  E k' ((↑(th (a := a) H)⁻¹ : Matrix (K a m) (K a m) F2) *ᵥ (X + c)) ∧
    Fa k ((th (a := a) H : Matrix (K a m) (K a m) F2)ᵀ *ᵥ (Z + g))

instance (H : GL (Fin m) F2) (c g X Z : V a m) : Decidable (ev k k' H c g X Z) := by
  unfold ev; infer_instance

lemma th_inv_val (H : GL (Fin m) F2) :
    (↑(th (a := a) H)⁻¹ : Matrix (K a m) (K a m) F2) = tm ((↑H⁻¹ : Matrix (Fin m) (Fin m) F2)) := rfl

lemma th_val (H : GL (Fin m) F2) :
    (th (a := a) H : Matrix (K a m) (K a m) F2) = tm (H : Matrix (Fin m) (Fin m) F2) := rfl

/-- The information-theoretic estimate in block coordinates. -/
lemma info {Ω : Type} [Fintype Ω] (j : ℕ) (hk2 : k = 2 * j) (hk : k ≤ k') (hm : k' + k = m)
    (r : Ω → V a m → ℂ) (X Z : Ω → V a m)
    (hr : ∀ q : Fin m → F2, ∑ f, Complex.normSq (∑ h : Fin a → F2, r f (bk h q 0)) ≤ 2 ^ a) :
    ∑ H : GL (Fin m) F2, ∑ x1 : Fin a → F2, ∑ y : Fin m → F2, ∑ β : Fin m → F2,
      ∑ γ : Fin a → F2, ∑ f,
        (if ev k k' H (bk x1 y 0) (bk 0 β γ) (X f) (Z f)
          then Complex.normSq (∑ x, r f x * amp k H (bk x1 y 0) (bk 0 β γ) x) else 0) ≤
      (Fintype.card (GL (Fin m) F2) : ℝ) * (2 ^ a * 2 ^ m * 2 ^ m * 2 ^ a) *
        (2 ^ a * 2 ^ k) * (2 / 2 ^ j) := by
  set ρ : Ω → (Fin m → F2) → ℂ := fun f q => ∑ h : Fin a → F2, r f (bk h q 0) with hρ
  have hamp : ∀ (H : GL (Fin m) F2) x1 y β γ f,
      (∑ x, r f x * amp k H (bk x1 y 0) (bk 0 β γ) x) =
        ∑ q, if Sub H k (q + y) then sgn ((q + y) ⬝ᵥ β) * ρ f q else 0 := by
    intro H x1 y β γ f
    rw [sum_V, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have term : ∀ h x3 : Fin a → F2, r f (bk h q x3) * amp k H (bk x1 y 0) (bk 0 β γ) (bk h q x3) =
        if x3 = 0 then (if Sub H k (q + y) then sgn ((q + y) ⬝ᵥ β) * r f (bk h q 0) else 0)
        else 0 := by
      intro h x3
      unfold amp
      rw [th_inv_val, bk_add, tm_mulVec, add_zero]
      simp only [E_bk]
      by_cases h3 : x3 = 0
      · subst h3
        simp only [true_and, if_true]
        have e0 : sgn (bk (h + x1) (q + y) 0 ⬝ᵥ bk 0 β γ) = sgn ((q + y) ⬝ᵥ β) := by
          rw [dot_bk, dotProduct_zero, zero_dotProduct, zero_add, add_zero]
        by_cases hs : Sub H k (q + y)
        · have hs' : Co k ((↑H⁻¹ : Matrix (Fin m) (Fin m) F2) *ᵥ (q + y)) := hs
          simp only [if_pos hs, if_pos hs', e0, mul_comm]
        · have hs' : ¬ Co k ((↑H⁻¹ : Matrix (Fin m) (Fin m) F2) *ᵥ (q + y)) := hs
          simp only [if_neg hs, if_neg hs', mul_zero]
      · simp [h3]
    simp only [term, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs
    · simp only [hρ, Finset.mul_sum]
    · exact Finset.sum_const_zero
  have hev : ∀ (H : GL (Fin m) F2) x1 y β γ f, ev k k' H (bk x1 y 0) (bk 0 β γ) (X f) (Z f) →
      Sub H k' (p2 (X f) + y) ∧
        (∀ i : Fin m, i.val < k → ((↑H : Matrix (Fin m) (Fin m) F2)ᵀ *ᵥ (p2 (Z f) + β)) i = 0) := by
    intro H x1 y β γ f h
    unfold ev at h
    rw [th_inv_val, th_val] at h
    rw [← bk_eta (X f), ← bk_eta (Z f), bk_add, bk_add, tm_mulVec, tm_transpose_mulVec] at h
    exact ⟨((E_bk _ _ _ _).1 h.1).2, ((Fa_bk _ _ _ _).1 h.2).2⟩
  set G : Ω → GL (Fin m) F2 → (Fin m → F2) → (Fin m → F2) → ℝ := fun f H y β =>
    if Sub H k' (p2 (X f) + y) ∧
        (∀ i : Fin m, i.val < k → ((↑H : Matrix (Fin m) (Fin m) F2)ᵀ *ᵥ (p2 (Z f) + β)) i = 0)
      then Complex.normSq (∑ q, if Sub H k (q + y) then sgn ((q + y) ⬝ᵥ β) * ρ f q else 0)
      else 0 with hG
  have le : ∀ (H : GL (Fin m) F2) x1 y β γ f,
      (if ev k k' H (bk x1 y 0) (bk 0 β γ) (X f) (Z f)
        then Complex.normSq (∑ x, r f x * amp k H (bk x1 y 0) (bk 0 β γ) x) else 0) ≤
      G f H y β := by
    intro H x1 y β γ f
    simp only [hG]
    by_cases h : ev k k' H (bk x1 y 0) (bk 0 β γ) (X f) (Z f)
    · rw [if_pos h, if_pos (hev _ _ _ _ _ _ h), hamp]
    · rw [if_neg h]
      split_ifs
      · exact Complex.normSq_nonneg _
      · exact le_rfl
  have hcore := core j k k' hk2 hk hm ρ (fun f => p2 (X f)) (fun f => p2 (Z f)) (2 ^ a) hr
  refine (Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun x1 _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun f _ =>
    le H x1 y β γ f).trans ?_
  have e : ∑ H : GL (Fin m) F2, ∑ _x1 : Fin a → F2, ∑ y : Fin m → F2, ∑ β : Fin m → F2,
        ∑ _γ : Fin a → F2, ∑ f, G f H y β =
      2 ^ a * 2 ^ a * ∑ f, ∑ H : GL (Fin m) F2, ∑ y, ∑ β, G f H y β := by
    have cA : Fintype.card (Fin a → F2) = 2 ^ a := by simp [ZMod.card]
    simp only [Finset.sum_const, Finset.card_univ, cA, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    rw [mul_assoc]
    congr 2
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
  rw [e]
  refine (mul_le_mul_of_nonneg_left hcore (by positivity)).trans_eq ?_
  have hmk : (2 : ℝ) ^ (m - k) * 2 ^ k = 2 ^ m := by
    rw [← pow_add]; congr 1; omega
  have hkj : (2 : ℝ) ^ k = 2 ^ j * 2 ^ j := by rw [hk2, two_mul, pow_add]
  have hj0 : (2 : ℝ) ^ j ≠ 0 := by positivity
  rw [← hmk, hkj]
  field_simp

end State

end QubitTracking.Dev.Q713K
end

section
/-! Symmetrisation of the basis, and the subspace-hiding hybrid. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713K

open QubitTracking.Dev.Q713BCore

/-! ### vectors supported on an injective family of basis states -/

section Fam

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

noncomputable def fam (p : α → β) (c : α → ℂ) : β → ℂ := fun f => ∑ x, if f = p x then c x else 0

lemma fam_mulVec (A : Matrix β β ℂ) (p : α → β) (c : α → ℂ) (f : β) :
    (A *ᵥ fam p c) f = ∑ x, A f (p x) * c x := by
  simp only [mulVec, dotProduct, fam, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_ite]

lemma normSq_fam (p : α → β) (hp : Function.Injective p) (c : α → ℂ) :
    normSq (fam p c) = ∑ x, Complex.normSq (c x) := by
  classical
  unfold normSq
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image p))]
  · rw [Finset.sum_image (fun a _ b _ h => hp h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold fam
    simp only [hp.eq_iff]
    simp
  · intro f _ hf
    have : fam p c f = 0 := by
      refine Finset.sum_eq_zero fun x _ => if_neg fun h => hf ?_
      exact Finset.mem_image.2 ⟨x, Finset.mem_univ _, h.symm⟩
    rw [this, map_zero]

end Fam

/-! ### the data -/

section Main

variable {a m d : ℕ} (e : K a m ≃ Fin d) {W : Type} [Fintype W] [DecidableEq W]
  (vin xw zw : Fin d → W) (k k' : ℕ)

abbrev GK (a m : ℕ) := GL (K a m) F2

/-- The matrix of a basis change. -/
abbrev mat (M : GK a m) : Matrix (K a m) (K a m) F2 := M

noncomputable def emb (y : V a m) : Bits W := Function.extend vin (y ∘ e.symm) 0

lemma emb_inj (hv : Function.Injective vin) : Function.Injective (emb e vin) := by
  intro y y' h
  funext i
  have := congrFun h (vin (e i))
  unfold emb at this
  rw [hv.extend_apply, hv.extend_apply] at this
  simpa using this

lemma mat_inv_mulVec (M : GK a m) (x : V a m) : mat M⁻¹ *ᵥ (mat M *ᵥ x) = x := by
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

lemma mat_mulVec_inv (M : GK a m) (x : V a m) : mat M *ᵥ (mat M⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

lemma mat_inj (M : GK a m) : Function.Injective (fun x : V a m => mat M *ᵥ x) := by
  intro x y h
  have := congrArg (fun z => mat M⁻¹ *ᵥ z) h
  simpa only [mat_inv_mulVec] using this

lemma dot_inv_transpose (A : GK a m) (u g : V a m) :
    (mat A⁻¹ *ᵥ u) ⬝ᵥ ((mat A)ᵀ *ᵥ g) = u ⬝ᵥ g := by
  rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec, mat_mulVec_inv, dotProduct_comm]

noncomputable def psi (M : GK a m) (H : GL (Fin m) F2) (c g : V a m) : Bits W → ℂ :=
  fam (fun x => emb e vin (mat M *ᵥ x))
    (fun x => amp k H c g x * ((Real.sqrt (2 ^ (a + k)) : ℂ))⁻¹)

def Xc (f : Bits W) : V a m := (f ∘ xw) ∘ e

def Zc (f : Bits W) : V a m := (f ∘ zw) ∘ e

noncomputable def Sc (M : GK a m) (H : GL (Fin m) F2) (c g : V a m)
    (U : Matrix (Bits W) (Bits W) ℂ) : ℝ :=
  ∑ f, if ev k k' H c g (mat M⁻¹ *ᵥ Xc e xw f) ((mat M)ᵀ *ᵥ Zc e zw f)
    then Complex.normSq ((U *ᵥ psi e vin k M H c g) f) else 0

def orc (j1 j2 : ℕ) (M : GK a m) (c g : V a m) : OracleAssign GOrc (gInLen d) (gOutLen 0 0) :=
  fun o => match o with
    | .memT => fun (z : Bits (Fin d)) => fun _ => if E j1 (mat M⁻¹ *ᵥ (z ∘ e) + c) then 1 else 0
    | .memS => fun (z : Bits (Fin d)) => fun _ => if Fa j2 ((mat M)ᵀ *ᵥ (z ∘ e) + g) then 1 else 0
    | .stage0 => fun _ => 0
    | .stage1 => fun _ => 0

/-! ### substitutions -/

lemma sum_subst (A : GK a m) (F : GK a m → V a m → V a m → ℝ) :
    ∑ M, ∑ c, ∑ g, F (M * A) (mat A⁻¹ *ᵥ c) ((mat A)ᵀ *ᵥ g) = ∑ M, ∑ c, ∑ g, F M c g := by
  have t1 : ∀ g : V a m, (mat A⁻¹)ᵀ *ᵥ ((mat A)ᵀ *ᵥ g) = g := by
    intro g
    rw [mulVec_mulVec, ← transpose_mul, Units.mul_inv, transpose_one, one_mulVec]
  have t2 : ∀ g : V a m, (mat A)ᵀ *ᵥ ((mat A⁻¹)ᵀ *ᵥ g) = g := by
    intro g
    rw [mulVec_mulVec, ← transpose_mul, Units.inv_mul, transpose_one, one_mulVec]
  let ec : V a m ≃ V a m :=
    ⟨fun c => mat A⁻¹ *ᵥ c, fun c => mat A *ᵥ c, mat_mulVec_inv A, mat_inv_mulVec A⟩
  let eg : V a m ≃ V a m := ⟨fun g => (mat A)ᵀ *ᵥ g, fun g => (mat A⁻¹)ᵀ *ᵥ g, t1, t2⟩
  refine Fintype.sum_equiv (Equiv.mulRight A) _ _ fun M => ?_
  refine Fintype.sum_equiv ec _ _ fun c => ?_
  exact Fintype.sum_equiv eg _ _ fun g => rfl

lemma inv_mul_mulVec (M A : GK a m) (y : V a m) : mat (M * A)⁻¹ *ᵥ y = mat A⁻¹ *ᵥ (mat M⁻¹ *ᵥ y) := by
  rw [mulVec_mulVec]; unfold mat; rw [_root_.mul_inv_rev, Units.val_mul]

lemma mul_transpose_mulVec (M A : GK a m) (y : V a m) :
    (mat (M * A))ᵀ *ᵥ y = (mat A)ᵀ *ᵥ ((mat M)ᵀ *ᵥ y) := by
  rw [mulVec_mulVec]; unfold mat; rw [Units.val_mul, transpose_mul]

/-- `S` after a change of basis `A`: the data of the state and event are transported by `A`. -/
lemma Sc_subst (M A : GK a m) (H : GL (Fin m) F2) (c g : V a m) (U : Matrix (Bits W) (Bits W) ℂ)
    (hamp : ∀ x, amp k 1 (mat A⁻¹ *ᵥ c) ((mat A)ᵀ *ᵥ g) (mat A⁻¹ *ᵥ x) = amp k H c g x)
    (hev : ∀ X Z, ev k k' 1 (mat A⁻¹ *ᵥ c) ((mat A)ᵀ *ᵥ g) (mat A⁻¹ *ᵥ X) ((mat A)ᵀ *ᵥ Z) ↔
      ev k k' H c g X Z) :
    Sc e vin xw zw k k' (M * A) 1 (mat A⁻¹ *ᵥ c) ((mat A)ᵀ *ᵥ g) U =
      Sc e vin xw zw k k' M H c g U := by
  have hpsi : psi e vin k (M * A) 1 (mat A⁻¹ *ᵥ c) ((mat A)ᵀ *ᵥ g) = psi e vin k M H c g := by
    funext f
    unfold psi fam
    let ex : V a m ≃ V a m :=
      ⟨fun x => mat A⁻¹ *ᵥ x, fun x => mat A *ᵥ x, mat_mulVec_inv A, mat_inv_mulVec A⟩
    symm
    refine Fintype.sum_equiv ex _ _ fun x => ?_
    show _ = if f = emb e vin (mat (M * A) *ᵥ (mat A⁻¹ *ᵥ x)) then
      amp k 1 (mat A⁻¹ *ᵥ c) ((mat A)ᵀ *ᵥ g) (mat A⁻¹ *ᵥ x) * _ else 0
    have : mat (M * A) *ᵥ (mat A⁻¹ *ᵥ x) = mat M *ᵥ x := by
      rw [mulVec_mulVec]; unfold mat
      rw [← Units.val_mul, mul_assoc, mul_inv_cancel, mul_one]
    rw [this, hamp]
  unfold Sc
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hpsi, inv_mul_mulVec, mul_transpose_mulVec]
  exact if_congr (hev _ _) rfl rfl

lemma amp_subst (A : GK a m) (H : GL (Fin m) F2) (c g x : V a m)
    (h : ∀ y : V a m, E k (mat A⁻¹ *ᵥ y) ↔
      E k (mat (th (a := a) H)⁻¹ *ᵥ y)) :
    amp k 1 (mat A⁻¹ *ᵥ c) ((mat A)ᵀ *ᵥ g) (mat A⁻¹ *ᵥ x) = amp k H c g x := by
  unfold amp
  rw [th_one, ← mulVec_add, dot_inv_transpose, inv_one, Units.val_one, one_mulVec]
  exact if_congr (h _) rfl rfl

lemma Sc_th (M : GK a m) (H : GL (Fin m) F2) (c g : V a m) (U : Matrix (Bits W) (Bits W) ℂ) :
    Sc e vin xw zw k k' (M * th H) 1 (mat (th H)⁻¹ *ᵥ c) ((mat (th H))ᵀ *ᵥ g) U =
      Sc e vin xw zw k k' M H c g U := by
  refine Sc_subst e vin xw zw k k' M (th H) H c g U
    (fun x => amp_subst k (th H) H c g x fun _ => Iff.rfl) (fun X Z => ?_)
  unfold ev
  rw [th_one, inv_one, Units.val_one, one_mulVec, transpose_one, one_mulVec, ← mulVec_add,
    ← mulVec_add]

/-! ### the group preserving the real subspaces -/

def Pg (a m k k' : ℕ) : Subgroup (GK a m) where
  carrier := {G | (∀ x, E k (mat G *ᵥ x) ↔ E k x) ∧ (∀ x, E k' (mat G *ᵥ x) ↔ E k' x)}
  one_mem' := by
    constructor <;> intro x <;> rw [mat, Units.val_one, one_mulVec]
  mul_mem' := by
    intro G H hG hH
    constructor <;> intro x <;> rw [mat, Units.val_mul, ← mulVec_mulVec]
    · exact (hG.1 _).trans (hH.1 _)
    · exact (hG.2 _).trans (hH.2 _)
  inv_mem' := by
    intro G hG
    constructor <;> intro x
    · have := hG.1 (mat G⁻¹ *ᵥ x)
      rw [mat_mulVec_inv] at this
      exact this.symm
    · have := hG.2 (mat G⁻¹ *ᵥ x)
      rw [mat_mulVec_inv] at this
      exact this.symm

noncomputable instance (a m k k' : ℕ) : Fintype (Pg a m k k') := Fintype.ofFinite _

lemma Pg_E {G : GK a m} (hG : G ∈ Pg a m k k') :
    (∀ x, E k (mat G *ᵥ x) ↔ E k x) ∧ (∀ x, E k' (mat G *ᵥ x) ↔ E k' x) := hG

lemma Pg_Fa {G : GK a m} (hG : G ∈ Pg a m k k') (u : V a m) :
    Fa k ((mat G)ᵀ *ᵥ u) ↔ Fa k u := by
  have key : ∀ x : V a m, ((mat G)ᵀ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (mat G *ᵥ x) := by
    intro x
    rw [mulVec_transpose, ← dotProduct_mulVec]
  rw [Fa_iff, Fa_iff]
  constructor
  · intro h x hx
    have h1 : E k (mat G⁻¹ *ᵥ x) := ((Pg_E k k' (inv_mem hG)).1 x).2 hx
    have := h _ h1
    rwa [key, mat_mulVec_inv] at this
  · intro h x hx
    rw [key]
    exact h _ (((Pg_E k k' hG).1 x).2 hx)

/-- A transvection whose direction lies in `E k`, or whose functional vanishes on `E k'`,
preserves both real subspaces. -/
lemma tv_mem (hk : k ≤ k') (w φ : V a m) (h : φ ⬝ᵥ w = 0)
    (hyp : E k w ∨ ∀ x : V a m, E k' x → φ ⬝ᵥ x = 0) : tv w φ h ∈ Pg a m k k' := by
  have inv : ∀ x : V a m, mat (tv w φ h) *ᵥ (mat (tv w φ h) *ᵥ x) = x := by
    intro x
    have := mat_inv_mulVec (tv w φ h) x
    rwa [tv_inv] at this
  have one : ∀ t, k ≤ t → t ≤ k' → ∀ x : V a m, E t x → E t (mat (tv w φ h) *ᵥ x) := by
    intro t h1 h2 x hx
    rw [mat, tv_mulVec]
    rcases hyp with hw | hφ
    · exact E_add hx (E_smul _ (E_mono h1 hw))
    · rw [hφ x (E_mono h2 hx), zero_smul, add_zero]
      exact hx
  have iff : ∀ t, k ≤ t → t ≤ k' → ∀ x : V a m, E t (mat (tv w φ h) *ᵥ x) ↔ E t x := by
    intro t h1 h2 x
    refine ⟨fun hx => ?_, one t h1 h2 x⟩
    have := one t h1 h2 _ hx
    rwa [inv] at this
  exact ⟨iff k le_rfl hk, iff k' hk le_rfl⟩

/-- Counting over the group: the fake `T'` contains a vector outside the real `T` rarely. -/
lemma probT (hk : k ≤ k') (hk' : k' ≤ m) (y : V a m) (hy : ¬ E k' y) :
    (Finset.univ.filter (fun G : Pg a m k k' => E m (mat (G : GK a m)⁻¹ *ᵥ y))).card * 2 ^ a ≤
      Fintype.card (Pg a m k k') := by
  set cnt : V a m → ℕ := fun y =>
    (Finset.univ.filter (fun G : Pg a m k k' => E m (mat (G : GK a m)⁻¹ *ᵥ y))).card with hcnt
  have out : ∀ z : V a m, ¬ E k' z → ∃ i : K a m,
      ¬ ((∃ u, i = .inl u) ∨ ∃ j : Fin m, i = .inr (.inl j) ∧ j.val < k') ∧ z i ≠ 0 := by
    intro z hz
    by_contra hc
    push Not at hc
    apply hz
    exact ⟨fun u => hc _ ⟨fun v h => (by cases h), fun j h => (by cases h)⟩,
      fun j hj => hc (.inr (.inl j)) ⟨fun v h => (by cases h), fun j' h => (by cases h; exact hj)⟩⟩
  have trans : ∀ z : V a m, ¬ E k' z → cnt z = cnt y := by
    intro z hz
    obtain ⟨φ, hφ, h1, h2⟩ := exists_detect
      (fun i : K a m => ¬ ((∃ u, i = .inl u) ∨ ∃ j : Fin m, i = .inr (.inl j) ∧ j.val < k'))
      y z (out y hy) (out z hz)
    have h0 : φ ⬝ᵥ (y + z) = 0 := by
      rw [dotProduct_add, h1, h2]; exact CharTwo.add_self_eq_zero _
    have hmem : tv (y + z) φ h0 ∈ Pg a m k k' := by
      refine tv_mem k k' hk _ _ _ (Or.inr fun x hx => ?_)
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : ((∃ u, i = .inl u) ∨ ∃ j : Fin m, i = .inr (.inl j) ∧ j.val < k')
      swap
      · have : x i = 0 := by
          rcases i with u | j | u
          · exact absurd (Or.inl ⟨u, rfl⟩) hi
          · exact hx.2 j (not_lt.1 fun hlt => hi (Or.inr ⟨j, rfl, hlt⟩))
          · exact hx.1 u
        rw [this, mul_zero]
      · rw [hφ i (not_not.2 hi), zero_mul]
    have hmap : mat (tv (y + z) φ h0) *ᵥ y = z := by
      rw [mat, tv_mulVec, h1, one_smul, vec_add_cancel]
    have hinv : (tv (y + z) φ h0)⁻¹ = tv (y + z) φ h0 := tv_inv _ _ _
    generalize tv (y + z) φ h0 = τ at hmap hinv hmem
    simp only [hcnt]
    refine Finset.card_equiv (Equiv.mulLeft (⟨τ, hmem⟩ : Pg a m k k')) fun G => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, Subgroup.coe_mul]
    rw [inv_mul_mulVec, hinv, hmap]
  have total : ∑ z ∈ Finset.univ.filter (fun z : V a m => ¬ E k' z), cnt z ≤
      Fintype.card (Pg a m k k') *
        (Finset.univ.filter (fun z : V a m => E m z ∧ ¬ E k' z)).card := by
    have : ∑ z ∈ Finset.univ.filter (fun z : V a m => ¬ E k' z), cnt z =
        ∑ G : Pg a m k k', (Finset.univ.filter
          (fun z : V a m => ¬ E k' z ∧ E m (mat (G : GK a m)⁻¹ *ᵥ z))).card := by
      simp only [hcnt, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : E k' z <;> simp [h]
    rw [this, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun G _ => ?_
    have hG := Pg_E k k' (inv_mem G.2)
    refine Finset.card_le_card_of_injOn (fun z => mat (G : GK a m)⁻¹ *ᵥ z) (fun z hz => ?_)
      ((mat_inj _).injOn)
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    exact ⟨hz.2, fun h => hz.1 ((hG.2 z).1 h)⟩
  rw [Finset.sum_congr rfl (fun z hz => trans z (Finset.mem_filter.1 hz).2), Finset.sum_const,
    smul_eq_mul] at total
  have c1 : (Finset.univ.filter (fun z : V a m => E m z ∧ ¬ E k' z)).card +
      (Finset.univ.filter (fun z : V a m => E k' z)).card = 2 ^ (a + m) := by
    rw [← card_E_top (a := a) (m := m), ← Finset.card_union_of_disjoint]
    · congr 1
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact E_mono hk' h
      · intro h
        by_cases h' : E k' z
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
    · rw [Finset.disjoint_filter]
      exact fun z _ h => h.2
  have c2 : (Finset.univ.filter (fun z : V a m => ¬ E k' z)).card +
      (Finset.univ.filter (fun z : V a m => E k' z)).card = 2 ^ (a + (m + a)) := by
    rw [← card_V, ← Finset.card_univ, add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have cle : cnt y ≤ Fintype.card (Pg a m k k') := Finset.card_le_univ _
  have fin : cnt y * 2 ^ (a + (m + a)) ≤ Fintype.card (Pg a m k k') * 2 ^ (a + m) := by
    rw [← c2, ← c1, mul_add, mul_add, mul_comm (cnt y)]
    exact add_le_add total (Nat.mul_le_mul_right _ cle)
  have e : 2 ^ (a + (m + a)) = 2 ^ a * 2 ^ (a + m) := by rw [← pow_add]; congr 1; omega
  rw [e, ← mul_assoc] at fin
  exact Nat.le_of_mul_le_mul_right fin (by positivity)

/-- The same for the dual side. -/
lemma probS (hk : k ≤ k') (hkm : k ≤ m) (y : V a m) (hy : ¬ Fa k y) :
    (Finset.univ.filter (fun G : Pg a m k k' => Fa 0 ((mat (G : GK a m))ᵀ *ᵥ y))).card * 2 ^ a ≤
      Fintype.card (Pg a m k k') := by
  set cnt : V a m → ℕ := fun y =>
    (Finset.univ.filter (fun G : Pg a m k k' => Fa 0 ((mat (G : GK a m))ᵀ *ᵥ y))).card with hcnt
  have out : ∀ z : V a m, ¬ Fa k z → ∃ i : K a m,
      ((∃ u, i = .inl u) ∨ ∃ j : Fin m, i = .inr (.inl j) ∧ j.val < k) ∧ z i ≠ 0 := by
    intro z hz
    by_contra hc
    push Not at hc
    exact hz ⟨fun u => hc _ (Or.inl ⟨u, rfl⟩), fun j hj => hc _ (Or.inr ⟨j, rfl, hj⟩)⟩
  have trans : ∀ z : V a m, ¬ Fa k z → cnt z = cnt y := by
    intro z hz
    obtain ⟨w, hw, h1, h2⟩ := exists_detect
      (fun i : K a m => (∃ u, i = .inl u) ∨ ∃ j : Fin m, i = .inr (.inl j) ∧ j.val < k)
      y z (out y hy) (out z hz)
    have h0 : (y + z) ⬝ᵥ w = 0 := by
      rw [dotProduct_comm, dotProduct_add, h1, h2]; exact CharTwo.add_self_eq_zero _
    have hmem : tv w (y + z) h0 ∈ Pg a m k k' := by
      refine tv_mem k k' hk _ _ _ (Or.inl ⟨fun u => hw _ ?_, fun j hj => hw (.inr (.inl j)) ?_⟩)
      · rintro (⟨v, hv⟩ | ⟨v, hv, _⟩) <;> cases hv
      · rintro (⟨v, hv⟩ | ⟨v, hv, hlt⟩)
        · cases hv
        · cases hv; omega
    have hmap : (mat (tv w (y + z) h0))ᵀ *ᵥ y = z := by
      rw [mat, tv_transpose_mulVec, h1, one_smul, vec_add_cancel]
    generalize tv w (y + z) h0 = τ at hmap hmem
    simp only [hcnt]
    symm
    refine Finset.card_equiv (Equiv.mulLeft (⟨τ, hmem⟩ : Pg a m k k')⁻¹) fun G => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, Subgroup.coe_mul,
      Subgroup.coe_inv]
    have : (mat (G : GK a m))ᵀ *ᵥ y = (mat (τ⁻¹ * (G : GK a m)))ᵀ *ᵥ z := by
      have back : (mat τ⁻¹)ᵀ *ᵥ z = y := by
        rw [← hmap, mulVec_mulVec, ← transpose_mul]
        unfold mat
        rw [Units.mul_inv, transpose_one, one_mulVec]
      rw [mul_transpose_mulVec, back]
    rw [this]
  have total : ∑ z ∈ Finset.univ.filter (fun z : V a m => ¬ Fa k z), cnt z ≤
      Fintype.card (Pg a m k k') *
        (Finset.univ.filter (fun z : V a m => Fa 0 z ∧ ¬ Fa k z)).card := by
    have : ∑ z ∈ Finset.univ.filter (fun z : V a m => ¬ Fa k z), cnt z =
        ∑ G : Pg a m k k', (Finset.univ.filter
          (fun z : V a m => ¬ Fa k z ∧ Fa 0 ((mat (G : GK a m))ᵀ *ᵥ z))).card := by
      simp only [hcnt, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : Fa k z <;> simp [h]
    rw [this, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun G _ => ?_
    have inj : Function.Injective (fun z : V a m => (mat (G : GK a m))ᵀ *ᵥ z) := by
      intro u v h
      have := congrArg (fun z => (mat (G : GK a m)⁻¹)ᵀ *ᵥ z) h
      simpa only [mulVec_mulVec, ← transpose_mul, Units.mul_inv, transpose_one,
        one_mulVec] using this
    refine Finset.card_le_card_of_injOn (fun z => (mat (G : GK a m))ᵀ *ᵥ z) (fun z hz => ?_)
      inj.injOn
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz ⊢
    exact ⟨hz.2, fun h => hz.1 ((Pg_Fa k k' G.2 z).1 h)⟩
  rw [Finset.sum_congr rfl (fun z hz => trans z (Finset.mem_filter.1 hz).2), Finset.sum_const,
    smul_eq_mul] at total
  have c1 : (Finset.univ.filter (fun z : V a m => Fa 0 z ∧ ¬ Fa k z)).card +
      (Finset.univ.filter (fun z : V a m => Fa k z)).card = 2 ^ (m + a) := by
    rw [← card_Fa_zero (a := a) (m := m), ← Finset.card_union_of_disjoint]
    · congr 1
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact ⟨h.1, fun j hj => absurd hj (by omega)⟩
      · intro h
        by_cases h' : Fa k z
        · exact Or.inr h'
        · exact Or.inl ⟨h, h'⟩
    · rw [Finset.disjoint_filter]
      exact fun z _ h => h.2
  have c2 : (Finset.univ.filter (fun z : V a m => ¬ Fa k z)).card +
      (Finset.univ.filter (fun z : V a m => Fa k z)).card = 2 ^ (a + (m + a)) := by
    rw [← card_V, ← Finset.card_univ, add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have cle : cnt y ≤ Fintype.card (Pg a m k k') := Finset.card_le_univ _
  have fin : cnt y * 2 ^ (a + (m + a)) ≤ Fintype.card (Pg a m k k') * 2 ^ (m + a) := by
    rw [← c2, ← c1, mul_add, mul_add, mul_comm (cnt y)]
    exact add_le_add total (Nat.mul_le_mul_right _ cle)
  have e : 2 ^ (a + (m + a)) = 2 ^ a * 2 ^ (m + a) := by rw [← pow_add]
  rw [e, ← mul_assoc] at fin
  exact Nat.le_of_mul_le_mul_right fin (by positivity)

/-! ### the information-theoretic bound with a fixed oracle -/

lemma info_fixed (hv : Function.Injective vin) (j : ℕ) (hk2 : k = 2 * j) (hk : k ≤ k')
    (hm : k' + k = m) (M : GK a m) (c0 g0 : V a m) (U : Matrix (Bits W) (Bits W) ℂ) (hU : Iso U) :
    ∑ x1 : Fin a → F2, ∑ y : Fin m → F2, ∑ β : Fin m → F2, ∑ γ : Fin a → F2,
        ∑ H : GL (Fin m) F2,
          Sc e vin xw zw k k' M H (c0 + bk x1 y 0) (g0 + bk 0 β γ) U ≤
      (Fintype.card (GL (Fin m) F2) : ℝ) * (2 ^ a * 2 ^ m * 2 ^ m * 2 ^ a) * (2 / 2 ^ j) := by
  set pt : V a m → Bits W := fun x => emb e vin (mat M *ᵥ (x + c0)) with hpt
  have pt_inj : Function.Injective pt := fun x y h =>
    add_right_cancel (mat_inj M (emb_inj e vin hv h))
  set r : Bits W → V a m → ℂ := fun f x => U f (pt x) * sgn (x ⬝ᵥ g0) with hr
  set sq : ℂ := ((Real.sqrt (2 ^ (a + k)) : ℂ))⁻¹ with hsq
  have nsq : Complex.normSq sq = ((2 : ℝ) ^ (a + k))⁻¹ := by
    rw [hsq, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity)]
  have val : ∀ (H : GL (Fin m) F2) (s t : V a m) (f : Bits W),
      (U *ᵥ psi e vin k M H (c0 + s) (g0 + t)) f =
        (sgn (s ⬝ᵥ g0) * sq) * ∑ x, r f x * amp k H s t x := by
    intro H s t f
    unfold psi
    rw [fam_mulVec, ← Equiv.sum_comp (Equiv.addRight c0), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight]
    have e1 : x + c0 + (c0 + s) = x + s := by
      rw [add_assoc, ← add_assoc c0, vec_add_self, zero_add]
    have e2 : amp k H (c0 + s) (g0 + t) (x + c0) =
        sgn (s ⬝ᵥ g0) * sgn (x ⬝ᵥ g0) * amp k H s t x := by
      unfold amp
      rw [e1]
      split_ifs
      · rw [dotProduct_add, sgn_add, add_dotProduct, sgn_add]
        ring
      · rw [mul_zero]
    rw [e2]
    simp only [hr, hpt]
    ring
  have term : ∀ (H : GL (Fin m) F2) (s t : V a m),
      Sc e vin xw zw k k' M H (c0 + s) (g0 + t) U =
      (∑ f, if ev k k' H s t (mat M⁻¹ *ᵥ Xc e xw f + c0) ((mat M)ᵀ *ᵥ Zc e zw f + g0)
        then Complex.normSq (∑ x, r f x * amp k H s t x) else 0) * ((2 : ℝ) ^ (a + k))⁻¹ := by
    intro H s t
    unfold Sc
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    have he : ev k k' H (c0 + s) (g0 + t) (mat M⁻¹ *ᵥ Xc e xw f) ((mat M)ᵀ *ᵥ Zc e zw f) ↔
        ev k k' H s t (mat M⁻¹ *ᵥ Xc e xw f + c0) ((mat M)ᵀ *ᵥ Zc e zw f + g0) := by
      unfold ev
      rw [add_assoc, add_assoc]
    rw [ite_mul, zero_mul]
    refine if_congr he ?_ rfl
    rw [val, map_mul, map_mul, normSq_sgn, one_mul, nsq, mul_comm]
  have horth : ∀ q : Fin m → F2,
      ∑ f, Complex.normSq (∑ h : Fin a → F2, r f (bk h q 0)) ≤ 2 ^ a := by
    intro q
    have inj : Function.Injective (fun h : Fin a → F2 => pt (bk h q 0)) := by
      intro h h' hh
      exact congrArg p1 (pt_inj hh)
    set ξ := fam (fun h : Fin a → F2 => pt (bk h q 0)) (fun h => sgn (bk h q 0 ⬝ᵥ g0)) with hξ
    have e1 : ∀ f, (∑ h : Fin a → F2, r f (bk h q 0)) = (U *ᵥ ξ) f := by
      intro f
      rw [hξ, fam_mulVec]
    have e2 : ∑ f, Complex.normSq (∑ h : Fin a → F2, r f (bk h q 0)) = normSq (U *ᵥ ξ) := by
      unfold normSq
      exact Finset.sum_congr rfl fun f _ => by rw [e1]
    rw [e2, hU, hξ, normSq_fam _ inj]
    simp [normSq_sgn, ZMod.card]
  have main := info k k' j hk2 hk hm r (fun f => mat M⁻¹ *ᵥ Xc e xw f + c0)
    (fun f => (mat M)ᵀ *ᵥ Zc e zw f + g0) horth
  have reorder : ∑ x1 : Fin a → F2, ∑ y : Fin m → F2, ∑ β : Fin m → F2, ∑ γ : Fin a → F2,
        ∑ H : GL (Fin m) F2,
          Sc e vin xw zw k k' M H (c0 + bk x1 y 0) (g0 + bk 0 β γ) U =
      ∑ H : GL (Fin m) F2, ∑ x1 : Fin a → F2, ∑ y : Fin m → F2, ∑ β : Fin m → F2,
        ∑ γ : Fin a → F2,
          Sc e vin xw zw k k' M H (c0 + bk x1 y 0) (g0 + bk 0 β γ) U := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
  rw [reorder]
  simp only [term, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right main (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

lemma sum_shift (s : V a m) (F : V a m → ℝ) : ∑ c, F (c + s) = ∑ c, F c :=
  Equiv.sum_comp (Equiv.addRight s) F

lemma orc_shift (j1 j2 : ℕ) (M : GK a m) (c g s t : V a m) (hs : E j1 s) (ht : Fa j2 t) :
    orc e j1 j2 M (c + s) (g + t) = orc e j1 j2 M c g := by
  have h1 : ∀ y : V a m, E j1 (y + (c + s)) ↔ E j1 (y + c) := by
    intro y
    rw [← add_assoc]
    constructor
    · intro h
      have := E_add h hs
      rwa [add_assoc (y + c), vec_add_self, add_zero] at this
    · intro h; exact E_add h hs
  have Fadd : ∀ u v : V a m, Fa j2 u → Fa j2 v → Fa j2 (u + v) := fun u v hu hv =>
    ⟨fun i => by rw [Pi.add_apply, hu.1, hv.1, add_zero],
      fun j hj => by rw [Pi.add_apply, hu.2 j hj, hv.2 j hj, add_zero]⟩
  have h2 : ∀ y : V a m, Fa j2 (y + (g + t)) ↔ Fa j2 (y + g) := by
    intro y
    rw [← add_assoc]
    constructor
    · intro h
      have := Fadd _ _ h ht
      rwa [add_assoc (y + g), vec_add_self, add_zero] at this
    · intro h; exact Fadd _ _ h ht
  funext o
  cases o
  · funext z i; exact if_congr (h1 _) rfl rfl
  · funext z i; exact if_congr (h2 _) rfl rfl
  · rfl
  · rfl

/-- The bound for the fake oracle (superspaces of dimension `E m`, `Fa 0`). -/
lemma fake_bound (hv : Function.Injective vin) (j : ℕ) (hk2 : k = 2 * j) (hk : k ≤ k')
    (hm : k' + k = m) (Uf : GK a m → V a m → V a m → Matrix (Bits W) (Bits W) ℂ)
    (hU : ∀ M c g, Iso (Uf M c g))
    (hshift : ∀ M c g (x1 : Fin a → F2) (y β : Fin m → F2) (γ : Fin a → F2),
      Uf M (c + bk x1 y 0) (g + bk 0 β γ) = Uf M c g)
    (hth : ∀ M c g (H : GL (Fin m) F2),
      Uf (M * th H) (mat (th H)⁻¹ *ᵥ c) ((mat (th H))ᵀ *ᵥ g) = Uf M c g) :
    ∑ M, ∑ c, ∑ g, Sc e vin xw zw k k' M 1 c g (Uf M c g) ≤
      (Fintype.card (GK a m) : ℝ) * (Fintype.card (V a m) : ℝ) ^ 2 * (2 / 2 ^ j) := by
  set NH := (Fintype.card (GL (Fin m) F2) : ℝ) with hNH
  set ns : ℝ := 2 ^ a * 2 ^ m * 2 ^ m * 2 ^ a with hns
  have hNH0 : 0 < NH := by
    rw [hNH]; exact_mod_cast Fintype.card_pos
  have hns0 : 0 < ns := by rw [hns]; positivity
  set T : GK a m → ℝ := fun M => ∑ c, ∑ g, ∑ H : GL (Fin m) F2,
    Sc e vin xw zw k k' M H c g (Uf M c g) with hT
  have perM : ∀ M, T M ≤ (Fintype.card (V a m) : ℝ) ^ 2 * (NH * (2 / 2 ^ j)) := by
    intro M
    have sh : ∀ (x1 : Fin a → F2) (y β : Fin m → F2) (γ : Fin a → F2),
        T M = ∑ c, ∑ g, ∑ H : GL (Fin m) F2,
          Sc e vin xw zw k k' M H (c + bk x1 y 0) (g + bk 0 β γ) (Uf M c g) := by
      intro x1 y β γ
      simp only [hT]
      rw [← sum_shift (bk x1 y 0)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← sum_shift (bk 0 β γ)]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hshift]
    have all : ns * T M = ∑ c, ∑ g, ∑ x1 : Fin a → F2, ∑ y : Fin m → F2, ∑ β : Fin m → F2,
        ∑ γ : Fin a → F2, ∑ H : GL (Fin m) F2,
          Sc e vin xw zw k k' M H (c + bk x1 y 0) (g + bk 0 β γ) (Uf M c g) := by
      have c1 : ns * T M = ∑ _x1 : Fin a → F2, ∑ _y : Fin m → F2, ∑ _β : Fin m → F2,
          ∑ _γ : Fin a → F2, T M := by
        have cA : Fintype.card (Fin a → F2) = 2 ^ a := by simp [ZMod.card]
        have cM : Fintype.card (Fin m → F2) = 2 ^ m := by simp [ZMod.card]
        simp only [Finset.sum_const, Finset.card_univ, cA, cM, nsmul_eq_mul, hns]
        push_cast
        ring
      rw [c1]
      rw [Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => sh x1 y β γ]
      have swap : ∀ {ι : Type} [Fintype ι] (F : ι → V a m → V a m → ℝ),
          ∑ i, ∑ c, ∑ g, F i c g = ∑ c, ∑ g, ∑ i, F i c g := by
        intro ι _ F
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
      simp only [swap]
    have le : ns * T M ≤ ∑ _c : V a m, ∑ _g : V a m, NH * ns * (2 / 2 ^ j) := by
      rw [all]
      exact Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun g _ =>
        info_fixed e vin xw zw k k' hv j hk2 hk hm M c g _ (hU M c g)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at le
    refine le_of_mul_le_mul_left (le.trans_eq ?_) hns0
    ring
  have sym : ∀ H : GL (Fin m) F2,
      ∑ M, ∑ c, ∑ g, Sc e vin xw zw k k' M 1 c g (Uf M c g) =
      ∑ M, ∑ c, ∑ g, Sc e vin xw zw k k' M H c g (Uf M c g) := by
    intro H
    rw [← sum_subst (th H)]
    refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun g _ => ?_
    rw [hth, Sc_th]
  have tot : NH * (∑ M, ∑ c, ∑ g, Sc e vin xw zw k k' M 1 c g (Uf M c g)) = ∑ M, T M := by
    have c1 : NH * (∑ M, ∑ c, ∑ g, Sc e vin xw zw k k' M 1 c g (Uf M c g)) =
        ∑ H : GL (Fin m) F2, ∑ M, ∑ c, ∑ g, Sc e vin xw zw k k' M H c g (Uf M c g) := by
      rw [← Finset.sum_congr rfl fun H _ => sym H, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hNH]
    rw [c1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [hT]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
  have le : NH * (∑ M, ∑ c, ∑ g, Sc e vin xw zw k k' M 1 c g (Uf M c g)) ≤
      ∑ _M : GK a m, (Fintype.card (V a m) : ℝ) ^ 2 * (NH * (2 / 2 ^ j)) := by
    rw [tot]
    exact Finset.sum_le_sum fun M _ => perM M
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at le
  refine le_of_mul_le_mul_left (le.trans_eq ?_) hNH0
  ring

end Main

end QubitTracking.Dev.Q713K
end

section
/-! The subspace-hiding hybrid, and direct-product hardness in coordinates. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713K

open QubitTracking.Dev.Q713BCore

section Main

variable {a m d : ℕ} (e : K a m ≃ Fin d) {W : Type} [Fintype W] [DecidableEq W]
  (vin xw zw : Fin d → W) (k k' : ℕ)

lemma circ_run (O : OracleAssign GOrc (gInLen d) (gOutLen 0 0)) (L : GCirc W d 0 0)
    (ψ : Bits W → ℂ) : circMat O L *ᵥ ψ = run (fun g => g.mat O) L ψ := by
  unfold circMat
  rw [foldl_mul_mulVec, one_mulVec]

lemma circ_iso (O : OracleAssign GOrc (gInLen d) (gOutLen 0 0)) (L : GCirc W d 0 0)
    (hL : ∀ g ∈ L, g.WellFormed) : Iso (circMat O L) := by
  intro ψ
  rw [circ_run, normSq_run _ _ (fun g hg => gate_iso O g (hL g hg))]

lemma normSq_psi (hv : Function.Injective vin) (hk : k ≤ m) (M : GK a m) (c g : V a m) :
    normSq (psi e vin k M 1 c g) = 1 := by
  unfold psi
  rw [normSq_fam (fun x => emb e vin (mat M *ᵥ x))
    (fun x y h => mat_inj M (emb_inj e vin hv h))]
  have t : ∀ x : V a m, Complex.normSq (amp k 1 c g x * ((Real.sqrt (2 ^ (a + k)) : ℂ))⁻¹) =
      if E k (x + c) then ((2 : ℝ) ^ (a + k))⁻¹ else 0 := by
    intro x
    unfold amp
    rw [th_one, inv_one, Units.val_one, one_mulVec]
    split_ifs
    · rw [map_mul, normSq_sgn, one_mul, map_inv₀, Complex.normSq_ofReal,
        Real.mul_self_sqrt (by positivity)]
    · rw [zero_mul, map_zero]
  simp only [t]
  rw [sum_shift c (fun x => if E k x then ((2 : ℝ) ^ (a + k))⁻¹ else 0), ← Finset.sum_filter,
    Finset.sum_const, card_E k hk, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- The fake oracle obtained from the group element `G`. -/
def orcG (M : GK a m) (c g : V a m) (G : GK a m) : OracleAssign GOrc (gInLen d) (gOutLen 0 0) :=
  orc e m 0 (M * G) (mat G⁻¹ *ᵥ c) ((mat G)ᵀ *ᵥ g)

lemma orc_differ (hk : k ≤ k') (hk' : k' ≤ m) (M : GK a m) (c g : V a m) (o : GOrc)
    (ho : o = .memT ∨ o = .memS) (z : Bits (Fin (gInLen d o))) :
    (Finset.univ.filter (fun G : Pg a m k k' =>
        orcG e M c g G o z ≠ orc e k' k M c g o z)).card * 2 ^ a ≤
      Fintype.card (Pg a m k k') := by
  rcases ho with rfl | rfl
  · set y : V a m := mat M⁻¹ *ᵥ (z ∘ e) + c with hy
    have fake : ∀ G : GK a m, mat (M * G)⁻¹ *ᵥ (z ∘ e) + mat G⁻¹ *ᵥ c = mat G⁻¹ *ᵥ y := by
      intro G
      rw [inv_mul_mulVec, ← mulVec_add]
    have same : ∀ G : Pg a m k k', E k' y → E m (mat (G : GK a m)⁻¹ *ᵥ y) := fun G h =>
      E_mono hk' (((Pg_E k k' (inv_mem G.2)).2 y).2 h)
    by_cases h : E k' y
    · rw [Finset.filter_false_of_mem, Finset.card_empty, zero_mul]
      · exact Nat.zero_le _
      · intro G _ hne
        refine hne (funext fun i => ?_)
        show (if E m (mat (M * (G : GK a m))⁻¹ *ᵥ (z ∘ e) + mat (G : GK a m)⁻¹ *ᵥ c)
          then (1 : F2) else 0) = if E k' y then 1 else 0
        rw [fake, if_pos h, if_pos (same G h)]
    · refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun G hG => ?_))
        (probT k k' hk hk' y h)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
      by_contra hc
      refine hG (funext fun i => ?_)
      show (if E m (mat (M * (G : GK a m))⁻¹ *ᵥ (z ∘ e) + mat (G : GK a m)⁻¹ *ᵥ c)
        then (1 : F2) else 0) = if E k' y then 1 else 0
      rw [fake, if_neg h, if_neg hc]
  · set y : V a m := (mat M)ᵀ *ᵥ (z ∘ e) + g with hy
    have fake : ∀ G : GK a m, (mat (M * G))ᵀ *ᵥ (z ∘ e) + (mat G)ᵀ *ᵥ g = (mat G)ᵀ *ᵥ y := by
      intro G
      rw [mul_transpose_mulVec, ← mulVec_add]
    have same : ∀ G : Pg a m k k', Fa k y → Fa 0 ((mat (G : GK a m))ᵀ *ᵥ y) := by
      intro G h
      have := (Pg_Fa k k' G.2 y).2 h
      exact ⟨this.1, fun j hj => absurd hj (by omega)⟩
    by_cases h : Fa k y
    · rw [Finset.filter_false_of_mem, Finset.card_empty, zero_mul]
      · exact Nat.zero_le _
      · intro G _ hne
        refine hne (funext fun i => ?_)
        show (if Fa 0 ((mat (M * (G : GK a m)))ᵀ *ᵥ (z ∘ e) + (mat (G : GK a m))ᵀ *ᵥ g)
          then (1 : F2) else 0) = if Fa k y then 1 else 0
        rw [fake, if_pos h, if_pos (same G h)]
    · refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card fun G hG => ?_))
        (probS k k' hk (hk.trans hk') y h)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
      by_contra hc
      refine hG (funext fun i => ?_)
      show (if Fa 0 ((mat (M * (G : GK a m)))ᵀ *ᵥ (z ∘ e) + (mat (G : GK a m))ᵀ *ᵥ g)
        then (1 : F2) else 0) = if Fa k y then 1 else 0
      rw [fake, if_neg h, if_neg hc]

/-- The set of basis states on which a gate sees a difference between two oracles. -/
def Zd (O O' : OracleAssign GOrc (gInLen d) (gOutLen 0 0)) :
    Gate W GOrc (gInLen d) (gOutLen 0 0) → Bits W → Prop
  | .query o inp _, f => O o (f ∘ inp) ≠ O' o (f ∘ inp)
  | _, _ => False

instance (O O' : OracleAssign GOrc (gInLen d) (gOutLen 0 0))
    (q : Gate W GOrc (gInLen d) (gOutLen 0 0)) : DecidablePred (Zd O O' q) := fun f => by
  cases q <;> unfold Zd <;> infer_instance

lemma gate_diff (O O' : OracleAssign GOrc (gInLen d) (gOutLen 0 0))
    (q : Gate W GOrc (gInLen d) (gOutLen 0 0)) (hq : q.WellFormed) (φ : Bits W → ℂ) :
    nv (q.mat O *ᵥ φ - q.mat O' *ᵥ φ) ≤ 2 * nv (res (Zd O O' q) φ) := by
  have zero : ∀ v : Bits W → ℂ, nv (v - v) ≤ 2 * nv (res (Zd O O' q) φ) := by
    intro v
    rw [sub_self, nv_zero]
    exact mul_nonneg zero_le_two (nv_nonneg _)
  cases q with
  | one c U => exact zero _
  | two c₁ c₂ U => exact zero _
  | query o inp out =>
    have := query_diff (O o) (O' o) inp out hq (fun z => O o z ≠ O' o z)
      (fun z hz => not_not.1 hz) φ
    exact this

lemma Zd_sum (hk : k ≤ k') (hk' : k' ≤ m) (M : GK a m) (c g : V a m)
    (q : Gate W GOrc (gInLen d) (gOutLen 0 0))
    (hq : ∀ o, q.Queries o → o = .memT ∨ o = .memS) (φ : Bits W → ℂ) :
    ∑ G : Pg a m k k', normSq (res (Zd (orcG e M c g G) (orc e k' k M c g) q) φ) ≤
      (Fintype.card (Pg a m k k') : ℝ) / 2 ^ a * normSq φ := by
  simp only [normSq_res]
  rw [Finset.sum_comm]
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have : (Finset.univ.filter (fun G : Pg a m k k' =>
      Zd (orcG e M c g G) (orc e k' k M c g) q f)).card * 2 ^ a ≤ Fintype.card (Pg a m k k') := by
    cases q with
    | one c' U =>
      refine le_of_eq_of_le ?_ (Nat.zero_le _)
      rw [Nat.mul_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact Or.inl fun _ _ h => h
    | two c₁ c₂ U =>
      refine le_of_eq_of_le ?_ (Nat.zero_le _)
      rw [Nat.mul_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact Or.inl fun _ _ h => h
    | query o inp out =>
      exact orc_differ e k k' hk hk' M c g o (hq o rfl) (f ∘ inp)
  exact_mod_cast this

lemma hyb_gen {γ β : Type} [Fintype β] [DecidableEq β] (A B : γ → Matrix β β ℂ) (L : List γ)
    (hA : ∀ q ∈ L, Iso (A q)) (ψ : β → ℂ) (E : Fin L.length → ℝ)
    (h : ∀ i : Fin L.length, nv (A (L.get i) *ᵥ run B (L.take i.val) ψ -
      B (L.get i) *ᵥ run B (L.take i.val) ψ) ≤ 2 * nv (res (fun _ => True) (0 : β → ℂ)) + E i) :
    normSq (run A L ψ - run B L ψ) ≤ L.length * ∑ i, E i ^ 2 := by
  have h' := hybrid A B L hA ψ E (fun i => by
    refine (h i).trans (le_of_eq ?_)
    have : res (fun _ : β => True) (0 : β → ℂ) = 0 := by
      funext f; simp [res]
    rw [this, nv_zero, mul_zero, zero_add])
  rw [← nv_sq]
  refine (pow_le_pow_left₀ (nv_nonneg _) h' 2).trans ?_
  refine (sq_sum_le_card_mul_sum_sq).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin]

lemma hyb (O O' : OracleAssign GOrc (gInLen d) (gOutLen 0 0)) (L : GCirc W d 0 0)
    (hL : ∀ q ∈ L, q.WellFormed) (ψ : Bits W → ℂ) :
    normSq (circMat O L *ᵥ ψ - circMat O' L *ᵥ ψ) ≤
      4 * L.length * ∑ i : Fin L.length,
        normSq (res (Zd O O' (L.get i))
          (run (fun q : Gate W GOrc (gInLen d) (gOutLen 0 0) => q.mat O') (L.take i.val) ψ)) := by
  rw [circ_run, circ_run]
  refine (hyb_gen (fun q : Gate W GOrc (gInLen d) (gOutLen 0 0) => q.mat O)
    (fun q : Gate W GOrc (gInLen d) (gOutLen 0 0) => q.mat O') L
    (fun q hq => gate_iso O q (hL q hq)) ψ
    (fun i => 2 * nv (res (Zd O O' (L.get i))
      (run (fun q : Gate W GOrc (gInLen d) (gOutLen 0 0) => q.mat O') (L.take i.val) ψ)))
    (fun i => ?_)).trans (le_of_eq ?_)
  · refine (gate_diff O O' (L.get i) (hL _ (List.get_mem _ _)) _).trans ?_
    exact le_add_of_nonneg_left (mul_nonneg zero_le_two (nv_nonneg _))
  · simp only [mul_pow, nv_sq, ← Finset.mul_sum]
    ring

/-- **Direct-product hardness in coordinates.** -/
lemma coord_bound (hv : Function.Injective vin) (j : ℕ) (hk2 : k = 2 * j) (hk : k ≤ k')
    (hm : k' + k = m) (L : GCirc W d 0 0) (hL : ∀ q ∈ L, q.WellFormed)
    (hQ : ∀ q ∈ L, ∀ o, q.Queries o → o = .memT ∨ o = .memS) :
    ∑ M : GK a m, ∑ c : V a m, ∑ g : V a m,
        Sc e vin xw zw k k' M 1 c g (circMat (orc e k' k M c g) L) ≤
      (Fintype.card (GK a m) : ℝ) * (Fintype.card (V a m) : ℝ) ^ 2 *
        (4 / 2 ^ j + 8 * (L.length : ℝ) ^ 2 / 2 ^ a) := by
  have hk' : k' ≤ m := by omega
  have hkm : k ≤ m := by omega
  set P := (Fintype.card (Pg a m k k') : ℝ) with hP
  have hP0 : 0 < P := by
    rw [hP]; exact_mod_cast Fintype.card_pos
  set T := (Fintype.card (GK a m) : ℝ) * (Fintype.card (V a m) : ℝ) ^ 2 with hT
  set Uf : GK a m → V a m → V a m → Matrix (Bits W) (Bits W) ℂ :=
    fun M c g => circMat (orc e m 0 M c g) L with hUf
  set Sr := ∑ M : GK a m, ∑ c : V a m, ∑ g : V a m,
    Sc e vin xw zw k k' M 1 c g (circMat (orc e k' k M c g) L) with hSr
  have fb : ∑ M, ∑ c, ∑ g, Sc e vin xw zw k k' M 1 c g (Uf M c g) ≤ T * (2 / 2 ^ j) := by
    refine fake_bound e vin xw zw k k' hv j hk2 hk hm Uf (fun M c g => circ_iso _ L hL)
      (fun M c g x1 y β γ => ?_) (fun M c g H => ?_)
    · simp only [hUf]
      rw [orc_shift e m 0 M c g]
      · exact (E_bk _ _ _ _).2 ⟨rfl, fun j hj => absurd j.2 (not_lt.2 hj)⟩
      · exact (Fa_bk _ _ _ _).2 ⟨rfl, fun j hj => absurd hj (by omega)⟩
    · simp only [hUf]
      congr 1
      have h1 : ∀ x1 : Fin a → F2, ∀ x2 x3, ∀ H' : GL (Fin m) F2,
          mat (th (a := a) H') *ᵥ bk x1 x2 x3 = bk x1 ((H' : Matrix (Fin m) (Fin m) F2) *ᵥ x2) x3 :=
        fun x1 x2 x3 H' => tm_mulVec _ _ _ _
      have hE : ∀ y : V a m, E m (mat (th (a := a) H)⁻¹ *ᵥ y) ↔ E m y := by
        intro y
        have hi : (th (a := a) H)⁻¹ = th H⁻¹ := Units.ext rfl
        rw [hi, ← bk_eta y, h1, E_bk, E_bk]
        exact and_congr Iff.rfl ⟨fun _ j hj => absurd j.2 (not_lt.2 hj),
          fun _ j hj => absurd j.2 (not_lt.2 hj)⟩
      have hF : ∀ y : V a m, Fa 0 ((mat (th (a := a) H))ᵀ *ᵥ y) ↔ Fa 0 y := by
        intro y
        rw [← bk_eta y]
        unfold mat
        rw [th_val, tm_transpose_mulVec, Fa_bk, Fa_bk]
        exact and_congr Iff.rfl ⟨fun _ j hj => absurd hj (by omega),
          fun _ j hj => absurd hj (by omega)⟩
      funext o
      cases o
      · funext z i
        refine if_congr ?_ rfl rfl
        rw [inv_mul_mulVec, ← mulVec_add]
        exact hE _
      · funext z i
        refine if_congr ?_ rfl rfl
        rw [mul_transpose_mulVec, ← mulVec_add]
        exact hF _
      · rfl
      · rfl
  have fake : ∀ G : Pg a m k k', ∑ M : GK a m, ∑ c : V a m, ∑ g : V a m,
      Sc e vin xw zw k k' M 1 c g (circMat (orcG e M c g G) L) ≤ T * (2 / 2 ^ j) := by
    intro G
    refine le_trans (le_of_eq ?_) fb
    rw [← sum_subst (G : GK a m)⁻¹]
    refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun g _ => ?_
    have o : orcG e (M * (G : GK a m)⁻¹) (mat (G : GK a m)⁻¹⁻¹ *ᵥ c)
        ((mat (G : GK a m)⁻¹)ᵀ *ᵥ g) G = orc e m 0 M c g := by
      unfold orcG
      congr 1
      · rw [inv_mul_cancel_right]
      · rw [inv_inv, mat_inv_mulVec]
      · rw [mulVec_mulVec, ← transpose_mul]
        unfold mat
        rw [Units.inv_mul, transpose_one, one_mulVec]
    rw [o]
    have hG := inv_mem G.2
    have hG' : ((G : GK a m)⁻¹)⁻¹ ∈ Pg a m k k' := inv_mem hG
    refine Sc_subst e vin xw zw k k' M (G : GK a m)⁻¹ 1 c g _ (fun x => ?_) (fun X Z => ?_)
    · refine amp_subst k _ 1 c g x fun y => ?_
      rw [th_one, inv_one (G := GK a m)]
      unfold mat
      rw [Units.val_one, one_mulVec]
      exact (Pg_E k k' hG').1 y
    · unfold ev
      rw [th_one, inv_one, Units.val_one, one_mulVec, one_mulVec, transpose_one, one_mulVec,
        one_mulVec, ← mulVec_add, ← mulVec_add]
      exact and_congr ((Pg_E k k' hG').2 _) (Pg_Fa k k' hG _)
  have step : ∀ (G : Pg a m k k') (M : GK a m) (c g : V a m),
      Sc e vin xw zw k k' M 1 c g (circMat (orc e k' k M c g) L) ≤
        2 * Sc e vin xw zw k k' M 1 c g (circMat (orcG e M c g G) L) +
        2 * (4 * L.length * ∑ i : Fin L.length,
          normSq (res (Zd (orcG e M c g G) (orc e k' k M c g) (L.get i))
            (run (fun q => q.mat (orc e k' k M c g)) (L.take i.val) (psi e vin k M 1 c g)))) := by
    intro G M c g
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hyb (orcG e M c g G) (orc e k' k M c g) L hL (psi e vin k M 1 c g)) zero_le_two))
    unfold Sc normSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ => ?_
    set u := (circMat (orc e k' k M c g) L *ᵥ psi e vin k M 1 c g) f with hu
    set w := (circMat (orcG e M c g G) L *ᵥ psi e vin k M 1 c g) f with hw
    have : Complex.normSq u ≤ 2 * Complex.normSq w + 2 * Complex.normSq (w - u) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg (2 * w.re - u.re), sq_nonneg (2 * w.im - u.im)]
    rw [Pi.sub_apply, ← hu, ← hw]
    split_ifs
    · exact this
    · rw [mul_zero, zero_add]
      exact mul_nonneg zero_le_two (Complex.normSq_nonneg _)
  have err : ∀ (M : GK a m) (c g : V a m), ∑ G : Pg a m k k',
      (4 * L.length * ∑ i : Fin L.length,
        normSq (res (Zd (orcG e M c g G) (orc e k' k M c g) (L.get i))
          (run (fun q => q.mat (orc e k' k M c g)) (L.take i.val) (psi e vin k M 1 c g)))) ≤
      4 * (L.length : ℝ) ^ 2 * (P / 2 ^ a) := by
    intro M c g
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ i : Fin L.length, ∑ G : Pg a m k k',
        normSq (res (Zd (orcG e M c g G) (orc e k' k M c g) (L.get i))
          (run (fun q => q.mat (orc e k' k M c g)) (L.take i.val) (psi e vin k M 1 c g))) ≤
        P / 2 ^ a := by
      intro i
      refine (Zd_sum e k k' hk hk' M c g (L.get i) (hQ _ (List.get_mem _ _)) _).trans_eq ?_
      rw [normSq_run _ _ (fun q hq => gate_iso _ q (hL q (List.mem_of_mem_take hq))),
        normSq_psi e vin k hv hkm, mul_one]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => this i)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have total : P * Sr ≤ P * (T * (4 / 2 ^ j + 8 * (L.length : ℝ) ^ 2 / 2 ^ a)) := by
    have c1 : P * Sr = ∑ _G : Pg a m k k', Sr := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [c1]
    refine (Finset.sum_le_sum (g := fun G : Pg a m k k' => ∑ M : GK a m, ∑ c : V a m, ∑ g : V a m,
      (2 * Sc e vin xw zw k k' M 1 c g (circMat (orcG e M c g G) L) +
        2 * (4 * L.length * ∑ i : Fin L.length,
          normSq (res (Zd (orcG e M c g G) (orc e k' k M c g) (L.get i))
            (run (fun q => q.mat (orc e k' k M c g)) (L.take i.val) (psi e vin k M 1 c g))))))
      fun G _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun c _ =>
        Finset.sum_le_sum fun g _ => step G M c g).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 : ℝ))]
    have A : ∑ G : Pg a m k k', ∑ M : GK a m, ∑ c : V a m, ∑ g : V a m,
        Sc e vin xw zw k k' M 1 c g (circMat (orcG e M c g G) L) ≤ P * (T * (2 / 2 ^ j)) := by
      refine (Finset.sum_le_sum fun G _ => fake G).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have B : ∑ G : Pg a m k k', ∑ M : GK a m, ∑ c : V a m, ∑ g : V a m,
        (4 * L.length * ∑ i : Fin L.length,
          normSq (res (Zd (orcG e M c g G) (orc e k' k M c g) (L.get i))
            (run (fun q => q.mat (orc e k' k M c g)) (L.take i.val) (psi e vin k M 1 c g)))) ≤
        T * (4 * (L.length : ℝ) ^ 2 * (P / 2 ^ a)) := by
      rw [Finset.sum_comm]
      have : ∀ M : GK a m, ∑ G : Pg a m k k', ∑ c : V a m, ∑ g : V a m,
          (4 * L.length * ∑ i : Fin L.length,
            normSq (res (Zd (orcG e M c g G) (orc e k' k M c g) (L.get i))
              (run (fun q => q.mat (orc e k' k M c g)) (L.take i.val) (psi e vin k M 1 c g)))) ≤
          (Fintype.card (V a m) : ℝ) ^ 2 * (4 * (L.length : ℝ) ^ 2 * (P / 2 ^ a)) := by
        intro M
        rw [Finset.sum_comm]
        have : ∀ c : V a m, ∑ G : Pg a m k k', ∑ g : V a m,
            (4 * L.length * ∑ i : Fin L.length,
              normSq (res (Zd (orcG e M c g G) (orc e k' k M c g) (L.get i))
                (run (fun q => q.mat (orc e k' k M c g)) (L.take i.val) (psi e vin k M 1 c g)))) ≤
            (Fintype.card (V a m) : ℝ) * (4 * (L.length : ℝ) ^ 2 * (P / 2 ^ a)) := by
          intro c
          rw [Finset.sum_comm]
          refine (Finset.sum_le_sum fun g _ => err M c g).trans_eq ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        refine (Finset.sum_le_sum fun c _ => this c).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      refine (Finset.sum_le_sum fun M _ => this M).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hT]
      ring
    refine (add_le_add (mul_le_mul_of_nonneg_left A zero_le_two)
      (mul_le_mul_of_nonneg_left B zero_le_two)).trans_eq ?_
    ring
  exact le_of_mul_le_mul_left total hP0

end Main

end QubitTracking.Dev.Q713K
end

section
/-! Direct-product hardness of the anchor state. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713K

open QubitTracking.Dev.Q713BCore QubitTracking.Dev.Q713D QubitTracking.Dev.F45
open PPADSIS.SubexpSIS

/-! ### slicing off the untouched anchor register -/

lemma slice {Ne N m0 m1 : ℕ} (A : MSAdv Ne N m0 m1)
    (orc : OracleAssign GOrc (gInLen (N + Ne + N)) (gOutLen m0 m1))
    (gs : GCirc A.W (N + Ne + N) m0 m1) (ψ : Bits (Fin Ne ⊕ A.W) → ℂ) (x : Bits (Fin Ne))
    (w : Bits A.W) :
    (A.gmat orc gs *ᵥ ψ) (Sum.elim x w) =
      (circMat orc gs *ᵥ fun w' => ψ (Sum.elim x w')) w := by
  unfold MSAdv.gmat
  rw [circMat_map Sum.inr_injective, lift_mulVec Sum.inr_injective]
  simp only [mulVec, dotProduct]
  have e1 : (Sum.elim x w : Bits (Fin Ne ⊕ A.W)) ∘ Sum.inr = w := rfl
  refine Finset.sum_congr rfl fun y _ => ?_
  have e2 : ext' (Sum.inr : A.W → Fin Ne ⊕ A.W) y (Sum.elim x w) = Sum.elim x y := by
    funext z
    rcases z with z | z
    · exact ext'_off _ _ _ _ (fun _ h => by cases h)
    · exact ext'_at Sum.inr_injective _ _ z
  rw [e1, e2]

lemma circ_congr0 {d : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (O O' : OracleAssign GOrc (gInLen d) (gOutLen 0 0)) (L : GCirc W d 0 0)
    (h : ∀ g ∈ L, g.mat O = g.mat O') : circMat O L = circMat O' L := by
  unfold circMat
  generalize (1 : Matrix (Bits W) (Bits W) ℂ) = M
  induction L generalizing M with
  | nil => rfl
  | cons g L ih =>
    rw [List.foldl_cons, List.foldl_cons, h g List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

/-! ### the coordinates of the game -/

section Coords

variable {a m d : ℕ} (e : K a m ≃ Fin d)

noncomputable def toGK (U : GL (Fin d) F2) : GK a m :=
  Units.mapEquiv (Matrix.reindexAlgEquiv F2 F2 e.symm).toMulEquiv U

lemma toGK_val (U : GL (Fin d) F2) :
    mat (toGK e U) = (U : Matrix (Fin d) (Fin d) F2).submatrix e e := rfl

lemma toGK_inv_val (U : GL (Fin d) F2) :
    mat (toGK e U)⁻¹ = (↑U⁻¹ : Matrix (Fin d) (Fin d) F2).submatrix e e := rfl

lemma sub_mulVec_comp (A : Matrix (Fin d) (Fin d) F2) (y : Fin d → F2) :
    A.submatrix e e *ᵥ (y ∘ e) = (A *ᵥ y) ∘ e := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

lemma dot_comp (x y : Fin d → F2) : (x ∘ e) ⬝ᵥ (y ∘ e) = x ⬝ᵥ y := by
  simp only [dotProduct, Function.comp]
  exact Equiv.sum_comp e (fun i => x i * y i)

variable (hl : ∀ i, (e (.inl i)).val = i.val) (hmid : ∀ j, (e (.inr (.inl j))).val = a + j.val)
  (hr : ∀ i, (e (.inr (.inr i))).val = a + m + i.val)

include hl hmid hr in
lemma E_val (t : ℕ) (ht : t ≤ m) (y : Fin d → F2) :
    E t (y ∘ e) ↔ ∀ i : Fin d, a + t ≤ i.val → y i = 0 := by
  constructor
  · intro h i hi
    obtain ⟨c, rfl⟩ := e.surjective i
    rcases c with c | c | c
    · rw [hl] at hi
      have := c.2
      omega
    · rw [hmid] at hi
      exact h.2 c (show t ≤ c.val by omega)
    · exact h.1 c
  · intro h
    refine ⟨fun i => h _ ?_, fun j hj => h _ ?_⟩
    · rw [hr]; omega
    · rw [hmid]; omega

include hl hmid hr in
lemma Fa_val (t : ℕ) (ht : t ≤ m) (y : Fin d → F2) :
    Fa t (y ∘ e) ↔ ∀ i : Fin d, i.val < a + t → y i = 0 := by
  constructor
  · intro h i hi
    obtain ⟨c, rfl⟩ := e.surjective i
    rcases c with c | c | c
    · exact h.1 c
    · rw [hmid] at hi
      exact h.2 c (by omega)
    · rw [hr] at hi
      omega
  · intro h
    refine ⟨fun i => h _ ?_, fun j hj => h _ ?_⟩
    · rw [hl]; have := i.2; omega
    · rw [hmid]; omega

end Coords

lemma mem_colSpan {d : ℕ} (U : GL (Fin d) F2) (t : ℕ) (s : Fin d → F2) :
    s ∈ colSpan U t ↔
      ∀ i : Fin d, t ≤ i.val → ((↑U⁻¹ : Matrix (Fin d) (Fin d) F2) *ᵥ s) i = 0 := by
  have col : ∀ j : Fin d, (fun i => (U : Matrix (Fin d) (Fin d) F2) i j) =
      (U : Matrix (Fin d) (Fin d) F2) *ᵥ Pi.single j 1 := by
    intro j
    rw [mulVec_single_one]
    rfl
  constructor
  · intro h
    refine Submodule.span_induction (p := fun s _ => ∀ i : Fin d, t ≤ i.val →
      ((↑U⁻¹ : Matrix (Fin d) (Fin d) F2) *ᵥ s) i = 0) ?_ ?_ ?_ ?_ h
    · rintro x ⟨j, hj, rfl⟩ i hi
      rw [col, mulVec_mulVec, Units.inv_mul, one_mulVec, Pi.single_eq_of_ne]
      rintro rfl; omega
    · intro i _
      rw [mulVec_zero]; rfl
    · intro x y _ _ hx hy i hi
      rw [mulVec_add, Pi.add_apply, hx i hi, hy i hi, add_zero]
    · intro c x _ hx i hi
      rw [mulVec_smul, Pi.smul_apply, hx i hi, smul_zero]
  · intro h
    set y := (↑U⁻¹ : Matrix (Fin d) (Fin d) F2) *ᵥ s with hy
    have es : s = (U : Matrix (Fin d) (Fin d) F2) *ᵥ y := by
      rw [hy, mulVec_mulVec, Units.mul_inv, one_mulVec]
    have e2 : (U : Matrix (Fin d) (Fin d) F2) *ᵥ y =
        ∑ j, y j • (fun i => (U : Matrix (Fin d) (Fin d) F2) i j) := by
      funext i
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [es, e2]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j.val < t
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [h j (not_lt.1 hj), zero_smul]
      exact Submodule.zero_mem _

/-! ### the three-block vectors -/

section Blk

variable {Nh Ne Ns d : ℕ}

lemma blk_add (a a' : Bits (Fin Nh)) (b b' : Bits (Fin Ne)) (c c' : Bits (Fin Ns)) :
    (blk (d := d) (a + a') (b + b') (c + c')) = blk a b c + blk a' b' c' := by
  funext i
  unfold blk
  simp only [Pi.add_apply]
  split_ifs <;> simp

def blk3 (h : d = Nh + Ne + Ns) :
    Bits (Fin Nh) × Bits (Fin Ne) × Bits (Fin Ns) ≃ Bits (Fin d) where
  toFun p := blk p.1 p.2.1 p.2.2
  invFun y := (fun i => y ⟨i.val, by omega⟩, fun i => y ⟨Nh + i.val, by omega⟩,
    fun i => y ⟨Nh + Ne + i.val, by omega⟩)
  left_inv := by
    rintro ⟨a, b, c⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      have := i.2
      simp [blk, this]
    · funext i
      have h1 : ¬ Nh + i.val < Nh := by omega
      have h2 : Nh + i.val < Nh + Ne := by have := i.2; omega
      simp only [blk, dif_neg h1, dif_pos h2]
      exact congrArg b (Fin.ext (by simp))
    · funext i
      have h1 : ¬ Nh + Ne + i.val < Nh := by omega
      have h2 : ¬ Nh + Ne + i.val < Nh + Ne := by omega
      have h3 : Nh + Ne + i.val - Nh - Ne < Ns := by have := i.2; omega
      simp only [blk, dif_neg h1, dif_neg h2, dif_pos h3]
      exact congrArg c (Fin.ext (by simp; omega))
  right_inv y := by
    funext i
    have hi := i.2
    unfold blk
    dsimp only
    split_ifs with h1 h2 h3
    · rfl
    · exact congrArg y (Fin.ext (by simp; omega))
    · exact congrArg y (Fin.ext (by simp; omega))
    · omega

end Blk

/-! ### the game in block coordinates -/

section Game

variable {a m N Ne : ℕ} (e : K a m ≃ Fin (N + Ne + N)) {W : Type} [Fintype W] [DecidableEq W]
  (vin xw zw : Fin (N + Ne + N) → W) (k k' : ℕ)

noncomputable def sig (L : GCirc W (N + Ne + N) 0 0) (M : GK a m) (c g : V a m) : ℝ :=
  Sc e vin xw zw k k' M 1 c g (circMat (orc e k' k M c g) L)

lemma sig_shift (hk : k ≤ k') (L : GCirc W (N + Ne + N) 0 0) (M : GK a m) (c g c' g' : V a m)
    (hc : E k c') (hg : Fa k g') :
    sig e vin xw zw k k' L M (c + c') (g + g') = sig e vin xw zw k k' L M c g := by
  have orc1 : orc e k' k M (c + c') (g + g') = orc e k' k M c g :=
    orc_shift e k' k M c g c' g' (E_mono hk hc) hg
  have Eiff : ∀ t, k ≤ t → ∀ y : V a m, E t (y + (c + c')) ↔ E t (y + c) := by
    intro t ht y
    rw [← add_assoc]
    constructor
    · intro h
      have := E_add h (E_mono ht hc)
      rwa [add_assoc (y + c), vec_add_self, add_zero] at this
    · intro h; exact E_add h (E_mono ht hc)
  have Fadd : ∀ u v : V a m, Fa k u → Fa k v → Fa k (u + v) := fun u v hu hv =>
    ⟨fun i => by rw [Pi.add_apply, hu.1, hv.1, add_zero],
      fun j hj => by rw [Pi.add_apply, hu.2 j hj, hv.2 j hj, add_zero]⟩
  have Fiff : ∀ y : V a m, Fa k (y + (g + g')) ↔ Fa k (y + g) := by
    intro y
    rw [← add_assoc]
    constructor
    · intro h
      have := Fadd _ _ h hg
      rwa [add_assoc (y + g), vec_add_self, add_zero] at this
    · intro h; exact Fadd _ _ h hg
  have st : psi e vin k M 1 (c + c') (g + g') =
      sgn (c' ⬝ᵥ (g + g')) • psi e vin k M 1 c g := by
    have am : ∀ x, amp k 1 (c + c') (g + g') x = sgn (c' ⬝ᵥ (g + g')) * amp k 1 c g x := by
      intro x
      unfold amp
      rw [th_one, inv_one, Units.val_one, one_mulVec, one_mulVec]
      by_cases h : E k (x + c)
      · rw [if_pos h, if_pos ((Eiff k le_rfl x).2 h), ← sgn_add]
        congr 1
        have z : (x + c) ⬝ᵥ g' = 0 := by
          rw [dotProduct_comm]
          exact (Fa_iff k g').1 hg _ h
        rw [← add_assoc x, add_dotProduct, dotProduct_add (x + c), z, add_zero, add_comm]
      · rw [if_neg h, if_neg (fun h' => h ((Eiff k le_rfl x).1 h')), mul_zero]
    funext f
    unfold psi fam
    rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [am]
    split_ifs
    · ring
    · rw [mul_zero]
  unfold sig Sc
  rw [orc1, st]
  refine Finset.sum_congr rfl fun f _ => ?_
  have he : ev k k' 1 (c + c') (g + g') (mat M⁻¹ *ᵥ Xc e xw f) ((mat M)ᵀ *ᵥ Zc e zw f) ↔
      ev k k' 1 c g (mat M⁻¹ *ᵥ Xc e xw f) ((mat M)ᵀ *ᵥ Zc e zw f) := by
    unfold ev
    rw [th_one, inv_one, Units.val_one, one_mulVec, one_mulVec, transpose_one, one_mulVec,
      one_mulVec]
    exact and_congr (Eiff k' hk _) (Fiff _)
  refine if_congr he ?_ rfl
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, normSq_sgn, one_mul]

variable (hl : ∀ i, (e (.inl i)).val = i.val) (hmid : ∀ j, (e (.inr (.inl j))).val = a + j.val)
  (hr : ∀ i, (e (.inr (.inr i))).val = a + m + i.val)

include hl hmid hr in
/-- Summing over all shifts is summing over the shifts of the game, up to a constant. -/
lemma sum_shifts (hk : k ≤ k') (hkm : k ≤ m) (haN : a + k = N)
    (L : GCirc W (N + Ne + N) 0 0) (M : GK a m) :
    ∑ c : V a m, ∑ g : V a m, sig e vin xw zw k k' L M c g =
      (2 : ℝ) ^ N * 2 ^ (Ne + N) *
        ∑ u' : Bits (Fin N), ∑ v' : Bits (Fin N), ∑ α : Bits (Fin Ne),
          sig e vin xw zw k k' L M
            (blk (d := N + Ne + N) (nh := N) (0 : Bits (Fin N)) α v' ∘ e)
            (blk (d := N + Ne + N) u' (0 : Bits (Fin Ne)) (0 : Bits (Fin N)) ∘ e) := by
  set F := sig e vin xw zw k k' L M with hF
  have reidx : ∀ G : V a m → ℝ, ∑ c : V a m, G c =
      ∑ p : Bits (Fin N) × Bits (Fin Ne) × Bits (Fin N), G (blk p.1 p.2.1 p.2.2 ∘ e) := by
    intro G
    rw [← Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl F2)),
      ← Equiv.sum_comp (blk3 (d := N + Ne + N) (Nh := N) (Ne := Ne) (Ns := N) rfl)]
    rfl
  have inner : ∀ g : V a m, ∑ c : V a m, F c g =
      (2 : ℝ) ^ N * ∑ α : Bits (Fin Ne), ∑ v' : Bits (Fin N),
        F (blk (d := N + Ne + N) (nh := N) (0 : Bits (Fin N)) α v' ∘ e) g := by
    intro g
    rw [reidx (fun c => F c g), Fintype.sum_prod_type]
    have t : ∀ h : Bits (Fin N), ∑ q : Bits (Fin Ne) × Bits (Fin N),
        F (blk (d := N + Ne + N) h q.1 q.2 ∘ e) g =
        ∑ α : Bits (Fin Ne), ∑ v' : Bits (Fin N),
          F (blk (d := N + Ne + N) (nh := N) (0 : Bits (Fin N)) α v' ∘ e) g := by
      intro h
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun v' _ => ?_
      have split : (blk (d := N + Ne + N) h α v' ∘ e : V a m) =
          blk (d := N + Ne + N) (nh := N) (0 : Bits (Fin N)) α v' ∘ e +
          blk (d := N + Ne + N) h (0 : Bits (Fin Ne)) (0 : Bits (Fin N)) ∘ e := by
        have := blk_add (d := N + Ne + N) (0 : Bits (Fin N)) h α (0 : Bits (Fin Ne)) v'
          (0 : Bits (Fin N))
        rw [zero_add, add_zero, add_zero] at this
        rw [this]
        rfl
      have mem : E k (blk (d := N + Ne + N) h (0 : Bits (Fin Ne)) (0 : Bits (Fin N)) ∘ e :
          V a m) := by
        rw [E_val e hl hmid hr k hkm]
        intro i hi
        unfold blk
        rw [dif_neg (by omega)]
        split_ifs <;> rfl
      have z : Fa k (0 : V a m) := ⟨fun _ => rfl, fun _ _ => rfl⟩
      have := sig_shift e vin xw zw k k' hk L M
        (blk (d := N + Ne + N) (nh := N) (0 : Bits (Fin N)) α v' ∘ e) g _ 0 mem z
      rw [add_zero] at this
      rw [split, hF, this]
    rw [Finset.sum_congr rfl fun h _ => t h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    simp [ZMod.card]
  have outer : ∀ c : V a m, ∑ g : V a m, F c g =
      (2 : ℝ) ^ (Ne + N) * ∑ u' : Bits (Fin N),
        F c (blk (d := N + Ne + N) u' (0 : Bits (Fin Ne)) (0 : Bits (Fin N)) ∘ e) := by
    intro c
    rw [reidx (fun g => F c g), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have t : ∀ q : Bits (Fin Ne) × Bits (Fin N),
        F c (blk (d := N + Ne + N) u' q.1 q.2 ∘ e) =
        F c (blk (d := N + Ne + N) u' (0 : Bits (Fin Ne)) (0 : Bits (Fin N)) ∘ e) := by
      intro q
      have split : (blk (d := N + Ne + N) u' q.1 q.2 ∘ e : V a m) =
          blk (d := N + Ne + N) u' (0 : Bits (Fin Ne)) (0 : Bits (Fin N)) ∘ e +
          blk (d := N + Ne + N) (0 : Bits (Fin N)) q.1 q.2 ∘ e := by
        have := blk_add (d := N + Ne + N) u' (0 : Bits (Fin N)) (0 : Bits (Fin Ne)) q.1
          (0 : Bits (Fin N)) q.2
        rw [add_zero, zero_add, zero_add] at this
        rw [this]
        rfl
      have mem : Fa k (blk (d := N + Ne + N) (0 : Bits (Fin N)) q.1 q.2 ∘ e : V a m) := by
        rw [Fa_val e hl hmid hr k hkm]
        intro i hi
        unfold blk
        rw [dif_pos (by omega : i.val < N)]
        rfl
      have z : E k (0 : V a m) := ⟨fun _ => rfl, Co_zero _⟩
      have := sig_shift e vin xw zw k k' hk L M c
        (blk (d := N + Ne + N) u' (0 : Bits (Fin Ne)) (0 : Bits (Fin N)) ∘ e) 0 _ z mem
      rw [add_zero] at this
      rw [split, hF, this]
    rw [Finset.sum_congr rfl fun q _ => t q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    simp [ZMod.card, pow_add]
  rw [Finset.sum_congr rfl fun c _ => outer c, ← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun u' _ => inner _, ← Finset.mul_sum, ← mul_assoc,
    mul_comm ((2 : ℝ) ^ (Ne + N))]
  congr 1
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_comm]

end Game

end QubitTracking.Dev.Q713K
end

section
/-! Direct-product hardness of the anchor state. -/

set_option autoImplicit false

open Matrix

namespace QubitTracking.Dev.Q713K

open QubitTracking.Dev.Q713BCore
open PPADSIS.SubexpSIS

lemma mem_perp_colSpan {d : ℕ} (U : GL (Fin d) F2) (t : ℕ) (y : Fin d → F2) :
    y ∈ perp (colSpan U t) ↔
      ∀ i : Fin d, i.val < t → ((U : Matrix (Fin d) (Fin d) F2)ᵀ *ᵥ y) i = 0 := by
  have col : ∀ j : Fin d, ((U : Matrix (Fin d) (Fin d) F2)ᵀ *ᵥ y) j =
      y ⬝ᵥ (fun i => (U : Matrix (Fin d) (Fin d) F2) i j) := by
    intro j
    rw [dotProduct_comm]
    rfl
  constructor
  · intro h i hi
    rw [col]
    exact h _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro h s hs
    refine Submodule.span_induction (p := fun s _ => y ⬝ᵥ s = 0) ?_ ?_ ?_ ?_ hs
    · rintro x ⟨j, hj, rfl⟩
      rw [← col]
      exact h j hj
    · exact dotProduct_zero y
    · intro u v _ _ hu hv
      rw [dotProduct_add, hu, hv, add_zero]
    · intro c u _ hu
      rw [dotProduct_smul, hu, smul_zero]

lemma sqrt_two_pow (N : ℕ) : Real.sqrt (2 ^ N) = Real.sqrt 2 ^ N := by
  have : (2 : ℝ) ^ N = (Real.sqrt 2 ^ N) ^ 2 := by
    rw [← pow_mul, mul_comm N 2, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [this, Real.sqrt_sq (by positivity)]

/-- The block coordinates for given `n = N`, `n_e = Ne` and `a + k = N`. -/
def coords (a m N Ne : ℕ) (h : a + (m + a) = N + Ne + N) : K a m ≃ Fin (N + Ne + N) :=
  ((Equiv.sumCongr (Equiv.refl (Fin a)) finSumFinEquiv).trans finSumFinEquiv).trans (finCongr h)

lemma coords_l (a m N Ne : ℕ) (h : a + (m + a) = N + Ne + N) (i : Fin a) :
    (coords a m N Ne h (.inl i)).val = i.val := rfl

lemma coords_m (a m N Ne : ℕ) (h : a + (m + a) = N + Ne + N) (j : Fin m) :
    (coords a m N Ne h (.inr (.inl j))).val = a + j.val := rfl

lemma coords_r (a m N Ne : ℕ) (h : a + (m + a) = N + Ne + N) (i : Fin a) :
    (coords a m N Ne h (.inr (.inr i))).val = a + m + i.val := by
  show a + (m + i.val) = a + m + i.val
  omega

lemma avg_proj {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Nonempty δ]
    (H : α → β → γ → ℝ) :
    avg (fun ω : α × β × γ × δ => H ω.1 ω.2.1 ω.2.2.1) =
      ((Fintype.card α : ℝ) * Fintype.card β * Fintype.card γ)⁻¹ *
        ∑ x, ∑ y, ∑ z, H x y z := by
  have hd : (Fintype.card δ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold avg
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  field_simp

open Classical in
/-- The bound for one security parameter. -/
lemma game_bound (N Ne : ℕ) (A : MSAdv Ne N 0 0) (hA : A.Valid .search)
    (x z : Fin (N + Ne + N) → A.W) :
    (avg fun ω : GSample Ne N 0 0 =>
        ∑ f : Bits (Fin Ne ⊕ A.W),
          if (fun k => f (Sum.inr (x k))) - anchorV N Ne N ω.1 ω.2.2.1 ∈ anchorT N Ne ω.1 ∧
              (fun k => f (Sum.inr (z k))) - anchorU N Ne N ω.1 ω.2.1 ∈ perp (anchorS N ω.1)
          then Complex.normSq (A.afterM0 .search ω f) else 0) ≤
      4 / 2 ^ (N / 4) + 8 * (A.g0M.length : ℝ) ^ 2 / 2 ^ (N / 4) := by
  obtain ⟨j, hj⟩ : ∃ j, j = N / 4 := ⟨_, rfl⟩
  obtain ⟨k, hk2⟩ : ∃ k, k = 2 * j := ⟨_, rfl⟩
  obtain ⟨a, haN⟩ : ∃ a, a + k = N := ⟨N - k, by omega⟩
  obtain ⟨k', hk'⟩ : ∃ k', k' = k + Ne := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, k' + k = m := ⟨_, rfl⟩
  have hd : a + (m + a) = N + Ne + N := by omega
  have hkk : k ≤ k' := by omega
  have hkm : k ≤ m := by omega
  have hk'm : k' ≤ m := by omega
  set e := coords a m N Ne hd with he
  have hl : ∀ i, (e (.inl i)).val = i.val := coords_l a m N Ne hd
  have hmid : ∀ j, (e (.inr (.inl j))).val = a + j.val := coords_m a m N Ne hd
  have hr : ∀ i, (e (.inr (.inr i))).val = a + m + i.val := coords_r a m N Ne hd
  have hv := hA.vin_inj
  set L : GCirc A.W (N + Ne + N) 0 0 := A.g0M with hLdef
  have hL : ∀ q ∈ L, q.WellFormed := fun q hq => (hA.c0M.1 q hq).1
  have hQ : ∀ q ∈ L, ∀ o, q.Queries o → o = .memT ∨ o = .memS := hA.c0M.2
  set S : GK a m → V a m → V a m → ℝ := sig e A.vin x z k k' L with hS
  set C : Bits (Fin Ne) → Bits (Fin N) → V a m := fun α v' =>
    blk (d := N + Ne + N) (nh := N) (0 : Bits (Fin N)) α v' ∘ e with hC
  set G : Bits (Fin N) → V a m := fun u' =>
    blk (d := N + Ne + N) u' (0 : Bits (Fin Ne)) (0 : Bits (Fin N)) ∘ e with hG
  set c0 : ℂ := ((Real.sqrt 2 : ℂ) ^ Ne)⁻¹ with hc0
  have nc0 : Complex.normSq c0 = ((2 : ℝ) ^ Ne)⁻¹ := by
    rw [hc0, map_inv₀, map_pow, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  have per : ∀ ω : GSample Ne N 0 0,
      (∑ f : Bits (Fin Ne ⊕ A.W),
        if (fun k => f (Sum.inr (x k))) - anchorV N Ne N ω.1 ω.2.2.1 ∈ anchorT N Ne ω.1 ∧
            (fun k => f (Sum.inr (z k))) - anchorU N Ne N ω.1 ω.2.1 ∈ perp (anchorS N ω.1)
        then Complex.normSq (A.afterM0 .search ω f) else 0) ≤
      ((2 : ℝ) ^ Ne)⁻¹ * ∑ α : Bits (Fin Ne), S (toGK e ω.1) (C α ω.2.2.1) (G ω.2.1) := by
    intro ω
    set U := ω.1 with hU
    set u' := ω.2.1 with hu'
    set v' := ω.2.2.1 with hv'
    set M := toGK e U with hM
    have Minv : ∀ y : Fin (N + Ne + N) → F2,
        mat M⁻¹ *ᵥ (y ∘ e) = ((↑U⁻¹ : Matrix _ _ F2) *ᵥ y) ∘ e := fun y => by
      rw [hM, toGK_inv_val, sub_mulVec_comp]
    have Mt : ∀ y : Fin (N + Ne + N) → F2,
        (mat M)ᵀ *ᵥ (y ∘ e) = ((U : Matrix _ _ F2)ᵀ *ᵥ y) ∘ e := fun y => by
      rw [hM, toGK_val, transpose_submatrix, sub_mulVec_comp]
    have hV : (↑U⁻¹ : Matrix _ _ F2) *ᵥ anchorV N Ne N U v' =
        blk (d := N + Ne + N) (nh := N) (ne := Ne) 0 0 v' := by
      unfold anchorV
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    have hUt : (U : Matrix _ _ F2)ᵀ *ᵥ anchorU N Ne N U u' =
        blk (d := N + Ne + N) (ne := Ne) (ns := N) u' 0 0 := by
      unfold anchorU
      rw [mulVec_mulVec, ← transpose_mul, Units.inv_mul, transpose_one, one_mulVec]
    -- the `T + v` side
    have Tside : ∀ (α : Bits (Fin Ne)) (y : Fin (N + Ne + N) → F2),
        y - anchorV N Ne N U v' ∈ anchorT N Ne U ↔ E k' (mat M⁻¹ *ᵥ (y ∘ e) + C α v') := by
      intro α y
      have e1 : mat M⁻¹ *ᵥ (y ∘ e) + C α v' =
          ((↑U⁻¹ : Matrix _ _ F2) *ᵥ y + blk (d := N + Ne + N) (nh := N) 0 α v') ∘ e := by
        rw [Minv]; rfl
      rw [e1, E_val e hl hmid hr k' hk'm]
      unfold anchorT
      rw [mem_colSpan, mulVec_sub, hV]
      have key : ∀ i : Fin (N + Ne + N), N + Ne ≤ i.val →
          ((↑U⁻¹ : Matrix (Fin (N + Ne + N)) (Fin (N + Ne + N)) F2) *ᵥ y -
            (blk (d := N + Ne + N) (nh := N) (ne := Ne) 0 0 v' : Fin (N + Ne + N) → F2)) i =
          ((↑U⁻¹ : Matrix (Fin (N + Ne + N)) (Fin (N + Ne + N)) F2) *ᵥ y +
            (blk (d := N + Ne + N) (nh := N) 0 α v' : Fin (N + Ne + N) → F2)) i := by
        intro i hi
        have h1 : ¬ i.val < N := by omega
        have h2 : ¬ i.val < N + Ne := by omega
        rw [Pi.sub_apply, Pi.add_apply, CharTwo.sub_eq_add]
        congr 1
        unfold blk
        simp only [dif_neg h1, dif_neg h2]
      constructor
      · intro h i hi
        rw [← key i (by omega)]
        exact h i (by omega)
      · intro h i hi
        rw [key i hi]
        exact h i (by omega)
    have Sside : ∀ y : Fin (N + Ne + N) → F2,
        y - anchorU N Ne N U u' ∈ perp (anchorS N U) ↔
          Fa k ((mat M)ᵀ *ᵥ (y ∘ e) + G u') := by
      intro y
      have e1 : (mat M)ᵀ *ᵥ (y ∘ e) + G u' =
          ((U : Matrix _ _ F2)ᵀ *ᵥ y - blk (d := N + Ne + N) (ne := Ne) (ns := N) u' 0 0) ∘ e := by
        rw [Mt, vec_sub_eq_add]; rfl
      rw [e1, Fa_val e hl hmid hr k hkm]
      unfold anchorS
      rw [mem_perp_colSpan, mulVec_sub, hUt, haN]
    have orcEq : ∀ α : Bits (Fin Ne),
        circMat (gOrc .search ω) L = circMat (orc e k' k M (C α v') (G u')) L := by
      intro α
      refine circ_congr0 _ _ L fun q hq => ?_
      cases q with
      | one c W => rfl
      | two c₁ c₂ W => rfl
      | query o inp out =>
        have hq' := hQ _ hq o rfl
        have : gOrc .search ω o = orc e k' k M (C α v') (G u') o := by
          rcases hq' with rfl | rfl
          · funext y i
            exact if_congr (Tside α y) rfl rfl
          · funext y i
            exact if_congr (Sside y) rfl rfl
        show queryMat (gOrc .search ω o) inp out = queryMat (orc e k' k M (C α v') (G u') o) inp out
        rw [this]
    have initEq : ∀ α : Bits (Fin Ne),
        (fun w' => A.init ω (Sum.elim α w')) =
          c0 • psi e A.vin k M 1 (C α v') (G u') := by
      intro α
      funext w'
      set b : Fin (N + Ne + N) → F2 := fun i => w' (A.vin i) with hb
      set x0 : V a m := mat M⁻¹ *ᵥ (b ∘ e) with hx0
      have Mx0 : mat M *ᵥ x0 = b ∘ e := mat_mulVec_inv M _
      have back : (b ∘ e) ∘ e.symm = b := by
        funext i; simp
      have fwd : ∀ y : V a m, w' = emb e A.vin (mat M *ᵥ y) →
          y = x0 ∧ ∀ w, (∀ i, A.vin i ≠ w) → w' w = 0 := by
        intro y hy
        have h1 : b = (mat M *ᵥ y) ∘ e.symm := by
          funext i
          show w' (A.vin i) = _
          rw [hy]
          exact hv.extend_apply _ _ i
        refine ⟨?_, fun w hw => ?_⟩
        · have h2 : b ∘ e = mat M *ᵥ y := by
            rw [h1]; funext i; simp
          rw [hx0, h2, mat_inv_mulVec]
        · rw [hy]
          exact Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => hw i hi)
      have bwd : (∀ w, (∀ i, A.vin i ≠ w) → w' w = 0) → w' = emb e A.vin (mat M *ᵥ x0) := by
        intro h
        rw [Mx0]
        unfold emb
        rw [back]
        funext w
        by_cases hw : ∃ i, A.vin i = w
        · obtain ⟨i, rfl⟩ := hw
          rw [hv.extend_apply]
        · rw [Function.extend_apply' _ _ _ hw]
          exact h w (fun i hi => hw ⟨i, hi⟩)
      have psiv : psi e A.vin k M 1 (C α v') (G u') w' =
          if (∀ w, (∀ i, A.vin i ≠ w) → w' w = 0) then
            amp k 1 (C α v') (G u') x0 * ((Real.sqrt (2 ^ (a + k)) : ℂ))⁻¹ else 0 := by
        unfold psi fam
        split_ifs with h
        · rw [Finset.sum_eq_single x0]
          · rw [if_pos (bwd h)]
          · intro y _ hy
            exact if_neg (fun hc => hy (fwd y hc).1)
          · simp
        · exact Finset.sum_eq_zero fun y _ => if_neg (fun hc => h (fwd y hc).2)
      rw [Pi.smul_apply, smul_eq_mul, psiv]
      have hinit : A.init ω (Sum.elim α w') =
          anchorVec Ne N N U u' v' (α, b) *
            (if ∀ w, (∀ i, A.vin i ≠ w) → w' w = 0 then (1 : ℂ) else 0) := by
        unfold MSAdv.init
        simp only [Sum.elim_inl, Sum.elim_inr]
        congr 1
      rw [hinit]
      by_cases h : ∀ w, (∀ i, A.vin i ≠ w) → w' w = 0
      swap
      · simp only [if_neg h, mul_zero]
      rw [if_pos h, if_pos h, mul_one]
      set s : Fin (N + Ne + N) → F2 := b -
        (U : Matrix _ _ F2) *ᵥ blk (d := N + Ne + N) (nh := N) (ns := N) 0 α 0 -
        anchorV N Ne N U v' with hs
      have Us : (↑U⁻¹ : Matrix _ _ F2) *ᵥ s =
          (↑U⁻¹ : Matrix _ _ F2) *ᵥ b + blk (d := N + Ne + N) (nh := N) 0 α v' := by
        have split : blk (d := N + Ne + N) (nh := N) (0 : Bits (Fin N)) α v' =
            blk (d := N + Ne + N) (nh := N) (ns := N) 0 α 0 +
            blk (d := N + Ne + N) (nh := N) (ne := Ne) 0 0 v' := by
          have := blk_add (d := N + Ne + N) (0 : Bits (Fin N)) 0 α (0 : Bits (Fin Ne))
            (0 : Bits (Fin N)) v'
          rw [add_zero, add_zero, zero_add] at this
          exact this
        rw [hs, mulVec_sub, mulVec_sub, hV, mulVec_mulVec, Units.inv_mul, one_mulVec, split,
          vec_sub_eq_add, vec_sub_eq_add]
        exact add_assoc _ _ _
      have x0c : x0 + C α v' = ((↑U⁻¹ : Matrix _ _ F2) *ᵥ s) ∘ e := by
        rw [Us, hx0, Minv]; rfl
      have mem : s ∈ anchorS N U ↔ E k (x0 + C α v') := by
        rw [x0c, E_val e hl hmid hr k hkm, haN]
        exact mem_colSpan U N s
      have ph : s ⬝ᵥ anchorU N Ne N U u' = (x0 + C α v') ⬝ᵥ G u' := by
        rw [x0c, hG]
        simp only []
        rw [dot_comp]
        unfold anchorU
        rw [dotProduct_mulVec, vecMul_transpose]
      have am : amp k 1 (C α v') (G u') x0 =
          if s ∈ anchorS N U then sgn (s ⬝ᵥ anchorU N Ne N U u') else 0 := by
        unfold amp
        rw [th_one, inv_one, Units.val_one, one_mulVec, ph]
        exact if_congr mem.symm rfl rfl
      show (if s ∈ anchorS N U then
          ((Real.sqrt 2 : ℂ) ^ (Ne + N))⁻¹ * sgn (s ⬝ᵥ anchorU N Ne N U u') else 0) = _
      rw [am, haN, sqrt_two_pow, hc0]
      push_cast
      split_ifs
      · rw [pow_add, mul_inv]; ring
      · rw [zero_mul, mul_zero]
    rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin Ne) A.W F2).symm,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [hS]
    unfold sig Sc
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have es : (Equiv.sumArrowEquivProdArrow (Fin Ne) A.W F2).symm (α, w) = Sum.elim α w := rfl
    rw [es]
    simp only [Sum.elim_inr]
    have hev : ((fun k => w (x k)) - anchorV N Ne N U v' ∈ anchorT N Ne U ∧
        (fun k => w (z k)) - anchorU N Ne N U u' ∈ perp (anchorS N U)) ↔
        ev k k' 1 (C α v') (G u') (mat M⁻¹ *ᵥ Xc e x w) ((mat M)ᵀ *ᵥ Zc e z w) := by
      unfold ev
      rw [th_one, inv_one, Units.val_one, one_mulVec, transpose_one, one_mulVec]
      exact and_congr (Tside α _) (Sside _)
    have val : (A.gmat (gOrc .search ω) A.g0M *ᵥ A.init ω) (Sum.elim α w) =
        c0 * (circMat (orc e k' k M (C α v') (G u')) L *ᵥ
          psi e A.vin k M 1 (C α v') (G u')) w := by
      rw [slice, initEq α, ← hLdef, orcEq α, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have le : Complex.normSq (A.afterM0 .search ω (Sum.elim α w)) ≤
        ((2 : ℝ) ^ Ne)⁻¹ * Complex.normSq ((circMat (orc e k' k M (C α v') (G u')) L *ᵥ
          psi e A.vin k M 1 (C α v') (G u')) w) := by
      rw [← nc0, ← map_mul, ← val]
      unfold MSAdv.afterM0
      split_ifs
      · exact le_rfl
      · rw [map_zero]
        exact Complex.normSq_nonneg _
    refine (le_of_eq (if_congr hev rfl rfl)).trans ?_
    split_ifs
    · exact le
    · rw [mul_zero]
  have avg_le : ∀ f g : GSample Ne N 0 0 → ℝ, (∀ ω, f ω ≤ g ω) → avg f ≤ avg g := by
    intro f g h
    unfold avg
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h ω)
      (inv_nonneg.2 (Nat.cast_nonneg _))
  refine (avg_le _ _ per).trans ?_
  rw [avg_proj (δ := ZMod 2 × ZMod 2 × Bits (Fin 0) × Bits (Fin 0))
    (fun U u' v' => ((2 : ℝ) ^ Ne)⁻¹ * ∑ α : Bits (Fin Ne), S (toGK e U) (C α v') (G u'))]
  set NG := (Fintype.card (GL (Fin (N + Ne + N)) F2) : ℝ) with hNG
  have NG0 : 0 < NG := by
    rw [hNG]; exact_mod_cast Fintype.card_pos
  have cardGK : (Fintype.card (GK a m) : ℝ) = NG := by
    rw [hNG]
    exact_mod_cast (Fintype.card_congr
      (Units.mapEquiv (Matrix.reindexAlgEquiv F2 F2 e.symm).toMulEquiv).toEquiv).symm
  have cN : Fintype.card (Bits (Fin N)) = 2 ^ N := by simp [ZMod.card]
  have cVV : (Fintype.card (V a m) : ℝ) = 2 ^ (N + Ne + N) := by
    rw [card_V, hd]; push_cast; rfl
  have main := coord_bound e A.vin x z k k' hv j hk2 hkk hm L hL hQ
  rw [cardGK, cVV] at main
  have reU : ∑ U : GL (Fin (N + Ne + N)) F2, ∑ c : V a m, ∑ g : V a m, S (toGK e U) c g =
      ∑ M : GK a m, ∑ c : V a m, ∑ g : V a m, S M c g :=
    Fintype.sum_equiv (Units.mapEquiv (Matrix.reindexAlgEquiv F2 F2 e.symm).toMulEquiv).toEquiv
      _ _ fun _ => rfl
  have shifts : ∑ U : GL (Fin (N + Ne + N)) F2, ∑ u' : Bits (Fin N), ∑ v' : Bits (Fin N),
        ((2 : ℝ) ^ Ne)⁻¹ * ∑ α : Bits (Fin Ne), S (toGK e U) (C α v') (G u') =
      (∑ M : GK a m, ∑ c : V a m, ∑ g : V a m, S M c g) *
        (((2 : ℝ) ^ Ne)⁻¹ * ((2 : ℝ) ^ N * 2 ^ (Ne + N))⁻¹) := by
    rw [← reU, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ => ?_
    have := sum_shifts e A.vin x z k k' hl hmid hr hkk hkm haN L (toGK e U)
    rw [← hS] at this
    rw [this]
    simp only [← Finset.mul_sum]
    have h2 : (2 : ℝ) ^ N * 2 ^ (Ne + N) ≠ 0 := by positivity
    simp only [hC, hG]
    field_simp
  rw [shifts, cN, ← hj]
  have bound : 4 / (2 : ℝ) ^ j + 8 * (L.length : ℝ) ^ 2 / 2 ^ a ≤
      4 / 2 ^ j + 8 * (L.length : ℝ) ^ 2 / 2 ^ j := by
    refine add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_trans ?_ bound
  set Sm := ∑ M : GK a m, ∑ c : V a m, ∑ g : V a m, S M c g with hSm
  set R := 4 / (2 : ℝ) ^ j + 8 * (L.length : ℝ) ^ 2 / 2 ^ a with hR
  have main' : Sm ≤ NG * ((2 : ℝ) ^ (N + Ne + N)) ^ 2 * R := main
  have factor : (NG * ((2 ^ N : ℕ) : ℝ) * ((2 ^ N : ℕ) : ℝ))⁻¹ *
      (Sm * (((2 : ℝ) ^ Ne)⁻¹ * ((2 : ℝ) ^ N * 2 ^ (Ne + N))⁻¹)) =
      Sm / (NG * ((2 : ℝ) ^ (N + Ne + N)) ^ 2) := by
    push_cast
    simp only [pow_add]
    field_simp
  rw [factor, div_le_iff₀ (by positivity), mul_comm R]
  exact main'

lemma negl_quarter : Negligible (fun l => ((2 : ℝ) ^ (l / 4))⁻¹) := by
  refine ⟨fun l => by positivity, fun c _ => ?_⟩
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c (Real.log 2 / 4)
    (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have := h'.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  rw [Filter.eventually_atTop] at this
  obtain ⟨a, ha⟩ := this
  refine ⟨max a 1, fun l hl => ?_⟩
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast le_trans (le_max_right _ _) hl
  have hl0 : (0 : ℝ) < l := by linarith
  have h2 := ha l (le_trans (le_max_left _ _) hl)
  simp only [Function.comp] at h2
  have e1 : ((2 : ℝ) ^ (l / 4))⁻¹ ≤ 2 * Real.exp (-(Real.log 2 / 4) * l) := by
    have a1 : ((2 : ℝ) ^ (l / 4))⁻¹ = Real.exp (-(Real.log 2 * ((l / 4 : ℕ) : ℝ))) := by
      rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have a2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    rw [a1]
    conv_rhs => arg 1; rw [a2]
    rw [← Real.exp_add, Real.exp_le_exp]
    have : (l : ℝ) ≤ 4 * ((l / 4 : ℕ) : ℝ) + 4 := by
      have : l ≤ 4 * (l / 4) + 4 := by omega
      exact_mod_cast this
    have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have e2 : (l : ℝ) ^ (-c) * (l : ℝ) ^ c = 1 := by
    rw [← Real.rpow_add hl0, neg_add_cancel, Real.rpow_zero]
  have hp : 0 < (l : ℝ) ^ (-c) := Real.rpow_pos_of_pos hl0 _
  have h3 : Real.exp (-(Real.log 2 / 4) * l) ≤ (l : ℝ) ^ (-c) * (1 / 2) := by
    have := mul_le_mul_of_nonneg_left h2.le hp.le
    rwa [← mul_assoc, e2, one_mul] at this
  show ((2 : ℝ) ^ (l / 4))⁻¹ ≤ (l : ℝ) ^ (-c)
  linarith

lemma negl_poly {q : ℕ → ℕ} {f : ℕ → ℝ} (hq : PolyBounded q) (hf : Negligible f) :
    Negligible (fun l => (q l : ℝ) * f l) := by
  obtain ⟨k, hk⟩ := hq
  refine ⟨fun l => mul_nonneg (by positivity) (hf.1 l), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := hf.2 (c + (k + 1 : ℕ)) (by positivity)
  refine ⟨max (max a (2 ^ k)) 2, fun l hl => ?_⟩
  have h2 : 2 ≤ l := le_trans (le_max_right _ _) hl
  have h2' : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hl0 : (0 : ℝ) < l := by linarith
  have h3 := ha l (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl)
  have h4 : 2 ^ k ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl
  have h5 : q l ≤ l ^ (k + 1) := by
    calc q l ≤ (l + 2) ^ k := hk l
      _ ≤ (2 * l) ^ k := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ k * l ^ k := mul_pow _ _ _
      _ ≤ l * l ^ k := Nat.mul_le_mul_right _ h4
      _ = l ^ (k + 1) := (pow_succ' _ _).symm
  have h6 : (q l : ℝ) ≤ (l : ℝ) ^ (k + 1) := by exact_mod_cast h5
  show (q l : ℝ) * f l ≤ (l : ℝ) ^ (-c)
  refine (mul_le_mul h6 h3 (hf.1 l) (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast (l : ℝ) (k + 1), ← Real.rpow_add hl0]
  congr 1
  ring

lemma negl_add {f g : ℕ → ℝ} (hf : Negligible f) (hg : Negligible g) :
    Negligible (fun l => f l + g l) := by
  refine ⟨fun l => add_nonneg (hf.1 l) (hg.1 l), fun c hc => ?_⟩
  obtain ⟨a, ha⟩ := hf.2 (c + 1) (by linarith)
  obtain ⟨b, hb⟩ := hg.2 (c + 1) (by linarith)
  refine ⟨max (max a b) 2, fun l hl => ?_⟩
  have h2 : 2 ≤ l := le_trans (le_max_right _ _) hl
  have h2' : (2 : ℝ) ≤ l := by exact_mod_cast h2
  have hl0 : (0 : ℝ) < l := by linarith
  have e : (l : ℝ) ^ (-(c + 1)) = (l : ℝ) ^ (-c) * (l : ℝ)⁻¹ := by
    rw [neg_add, Real.rpow_add hl0, Real.rpow_neg_one]
  have h3 := ha l (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl)
  have h4 := hb l (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl)
  have h5 : (l : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2'
  have h6 : 0 ≤ (l : ℝ) ^ (-c) := Real.rpow_nonneg hl0.le _
  have h7 := mul_le_mul_of_nonneg_left h5 h6
  show f l + g l ≤ (l : ℝ) ^ (-c)
  rw [e] at h3 h4
  linarith

end QubitTracking.Dev.Q713K

namespace QubitTracking

open Classical in
theorem chk_anchor_direct_product (n ne : ℕ → ℕ) (hn : PPADSIS.SubexpSIS.PolyBounded n)
    (hne : PPADSIS.SubexpSIS.PolyBounded ne) (hnl : ∀ l, l ≤ n l)
    (A : (l : ℕ) → MSAdv (ne l) (n l) 0 0)
    (hA : MSEfficient (m0 := fun _ => 0) (m1 := fun _ => 0) A .search)
    (hε' : ∃ p : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded p ∧
      ∀ l, (1 : ℝ) ≤ (p l : ℝ) * (A l).notAbortProb .search)
    (x z : (l : ℕ) → Fin (n l + ne l + n l) → (A l).W) :
    ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
      ∀ l,
        (avg fun ω : GSample (ne l) (n l) 0 0 =>
            ∑ f : Bits (Fin (ne l) ⊕ (A l).W),
              if (fun k => f (Sum.inr (x l k))) - anchorV (n l) (ne l) (n l) ω.1 ω.2.2.1 ∈
                    anchorT (n l) (ne l) ω.1 ∧
                  (fun k => f (Sum.inr (z l k))) - anchorU (n l) (ne l) (n l) ω.1 ω.2.1 ∈
                    perp (anchorS (n l) ω.1)
              then Complex.normSq ((A l).afterM0 .search ω f) else 0) /
          (A l).notAbortProb .search ≤ ν l := by
  obtain ⟨p, hp, hAp⟩ := hA
  obtain ⟨q, hq, hqA⟩ := hε'
  set f : ℕ → ℝ := fun l => ((2 : ℝ) ^ (l / 4))⁻¹ with hf
  set ν : ℕ → ℝ := fun l =>
    ((q l * 4 : ℕ) : ℝ) * f l + ((q l * (8 * (p l * p l)) : ℕ) : ℝ) * f l with hν
  have pbc : ∀ c : ℕ, PPADSIS.SubexpSIS.PolyBounded (fun _ => c) := by
    intro c
    refine ⟨c, fun lam => ?_⟩
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)
  have pbm : ∀ g h : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded g → PPADSIS.SubexpSIS.PolyBounded h →
      PPADSIS.SubexpSIS.PolyBounded (fun l => g l * h l) := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun lam => ?_⟩
    rw [pow_add]
    exact Nat.mul_le_mul (ha lam) (hb lam)
  refine ⟨ν, ?_, fun l => ?_⟩
  · exact Dev.Q713K.negl_add (Dev.Q713K.negl_poly (pbm _ _ hq (pbc 4)) Dev.Q713K.negl_quarter)
      (Dev.Q713K.negl_poly (pbm _ _ hq (pbm _ _ (pbc 8) (pbm _ _ hp hp)))
        Dev.Q713K.negl_quarter)
  · have gb := Dev.Q713K.game_bound (n l) (ne l) (A l) (hAp l).1 (x l) (z l)
    set P := (A l).notAbortProb .search with hP
    have h1 := hqA l
    have P0 : 0 < P := by
      rcases le_or_gt P 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (q l)) h
        linarith
      · exact h
    have len : (A l).g0M.length ≤ p l := by
      refine le_trans ?_ (hAp l).2
      unfold MSAdv.size
      omega
    have j4 : l / 4 ≤ n l / 4 := Nat.div_le_div_right (hnl l)
    have B : 4 / (2 : ℝ) ^ (n l / 4) + 8 * ((A l).g0M.length : ℝ) ^ 2 / 2 ^ (n l / 4) ≤
        (4 + 8 * (p l : ℝ) ^ 2) * f l := by
      rw [← add_div, hf]
      simp only [← div_eq_mul_inv]
      have : ((A l).g0M.length : ℝ) ≤ p l := by exact_mod_cast len
      refine div_le_div₀ (by positivity) ?_ (by positivity)
        (pow_le_pow_right₀ (by norm_num) j4)
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
      linarith
    rw [div_le_iff₀ P0]
    refine (gb.trans B).trans ?_
    have f0 : 0 ≤ (4 + 8 * (p l : ℝ) ^ 2) * f l := by rw [hf]; positivity
    have e : ν l * P = ((q l : ℝ) * P) * ((4 + 8 * (p l : ℝ) ^ 2) * f l) := by
      simp only [hν]
      push_cast
      ring
    rw [e]
    exact le_mul_of_one_le_left f0 h1

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_anchor_direct_product := @QubitTracking.chk_anchor_direct_product
