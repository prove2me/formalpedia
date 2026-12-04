-- Prove2me | solution 1 for QubitTracking.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:21:16.736475+00:00
-- url     : https://prove2.me/submissions/6d6515aa-5574-4423-b31f-28826f8fd192

import Definitions.hex_f1.hex_27.Def_QubitTracking_Gate
import Definitions.hex_e1.hex_20.Def_QubitTracking_QueryAlg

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

namespace QubitTracking.Dev.Q713B51

open QubitTracking QubitTracking.Dev.Q713BCore

section Count

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

noncomputable instance : Fintype (Submodule (ZMod 2) V) := Fintype.ofFinite _

open Classical in
noncomputable def above (S W : Submodule (ZMod 2) V) (b : ℕ) : Finset (Submodule (ZMod 2) V) :=
  Finset.univ.filter (fun T => S ≤ T ∧ T ≤ W ∧ Module.finrank (ZMod 2) T = b)

lemma mem_above (S W T : Submodule (ZMod 2) V) (b : ℕ) :
    T ∈ above S W b ↔ S ≤ T ∧ T ≤ W ∧ Module.finrank (ZMod 2) T = b := by
  classical
  simp [above]

open Classical in
lemma card_mem (T : Submodule (ZMod 2) V) :
    (Finset.univ.filter (fun z => z ∈ T)).card = 2 ^ Module.finrank (ZMod 2) T := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := T), Nat.card_zmod]

lemma exists_sub (W : Submodule (ZMod 2) V) (n : ℕ) (h : n ≤ Module.finrank (ZMod 2) W) :
    ∃ N : Submodule (ZMod 2) V, N ≤ W ∧ Module.finrank (ZMod 2) N = n := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ZMod 2) (M := W) h
  have hf' : LinearIndependent (ZMod 2) (W.subtype ∘ f) :=
    hf.map' W.subtype (Submodule.ker_subtype W)
  refine ⟨Submodule.span (ZMod 2) (Set.range (W.subtype ∘ f)), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact (f i).2
  · rw [finrank_span_eq_card hf', Fintype.card_fin]

open Classical in
lemma count_le (S W : Submodule (ZMod 2) V) (b : ℕ) (hSW : S ≤ W) (z z' : V)
    (hz : z ∈ W) (hz' : z' ∈ W) (hzS : z ∉ S) (hzS' : z' ∉ S) :
    ((above S W b).filter (fun T => z ∈ T)).card ≤
      ((above S W b).filter (fun T => z' ∈ T)).card := by
  have two : ∀ x : V, x + x = 0 := by
    intro x
    have : (2 : ZMod 2) • x = 0 := by
      rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]
    rwa [two_smul] at this
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have ex : ∀ y : V, y ∉ S → ∃ f : V →ₗ[ZMod 2] ZMod 2, (∀ s ∈ S, f s = 0) ∧ f y = 1 := by
    intro y hy
    obtain ⟨f, hf, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
    refine ⟨f, fun s hs => ?_, one _ hf⟩
    have : f s ∈ S.map f := Submodule.mem_map_of_mem hs
    rwa [hfS, Submodule.mem_bot] at this
  have exb : ∃ f : V →ₗ[ZMod 2] ZMod 2, (∀ s ∈ S, f s = 0) ∧ f z = 1 ∧ f z' = 1 := by
    obtain ⟨f, hfS, hf⟩ := ex z hzS
    obtain ⟨g, hgS, hg⟩ := ex z' hzS'
    by_cases h1 : f z' = 1
    · exact ⟨f, hfS, hf, h1⟩
    by_cases h2 : g z = 1
    · exact ⟨g, hgS, h2, hg⟩
    have h1' : f z' = 0 := by
      by_contra h; exact h1 (one _ h)
    have h2' : g z = 0 := by
      by_contra h; exact h2 (one _ h)
    refine ⟨f + g, fun s hs => ?_, ?_, ?_⟩
    · simp [hfS s hs, hgS s hs]
    · simp [hf, h2']
    · simp [h1', hg]
  obtain ⟨φ, hφS, hφz, hφz'⟩ := exb
  set δ := z' + z with hδ
  have hφδ : φ δ = 0 := by
    rw [hδ, map_add, hφz, hφz']
    rfl
  have hδW : δ ∈ W := W.add_mem hz' hz
  let g : V →ₗ[ZMod 2] V := LinearMap.id + φ.smulRight δ
  have gapp : ∀ x, g x = x + φ x • δ := fun x => rfl
  have gg : ∀ x, g (g x) = x := by
    intro x
    rw [gapp (g x), gapp x, map_add, map_smul, hφδ, smul_zero, add_zero, add_assoc, two,
      add_zero]
  let e : V ≃ₗ[ZMod 2] V := LinearEquiv.ofLinear g g (LinearMap.ext gg) (LinearMap.ext gg)
  have eapp : ∀ x, e x = g x := fun x => rfl
  have gz : g z = z' := by
    rw [gapp, hφz, one_smul, hδ, add_comm z' z, ← add_assoc, two, zero_add]
  refine Finset.card_le_card_of_injOn (fun T => T.map (e : V →ₗ[ZMod 2] V)) (fun T hT => ?_)
    (fun T₁ _ T₂ _ h => Submodule.map_injective_of_injective e.injective h)
  rw [Finset.coe_filter, Set.mem_setOf_eq] at hT
  rw [Finset.coe_filter, Set.mem_setOf_eq, mem_above]
  rw [mem_above] at hT
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hT
  refine ⟨⟨fun s hs => ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨s, h1 hs, ?_⟩
    show g s = s
    rw [gapp, hφS s hs, zero_smul, add_zero]
  · rintro x ⟨t, ht, rfl⟩
    show g t ∈ W
    rw [gapp]
    exact W.add_mem (h2 ht) (W.smul_mem _ hδW)
  · rw [LinearEquiv.finrank_map_eq, h3]
  · exact ⟨z, h4, gz⟩

open Classical in
lemma count_bound (S W : Submodule (ZMod 2) V) (b : ℕ) (hSW : S ≤ W)
    (hab : Module.finrank (ZMod 2) S ≤ b) (hbc : b < Module.finrank (ZMod 2) W) (z : V) :
    (((above S W b).filter (fun T => z ∈ T ∧ z ∉ S)).card : ℝ) ≤
      (above S W b).card * ((2 : ℝ) ^ b / 2 ^ Module.finrank (ZMod 2) W) := by
  set a := Module.finrank (ZMod 2) S with ha
  set c := Module.finrank (ZMod 2) W with hc
  by_cases hz : z ∈ W ∧ z ∉ S
  swap
  · have : (above S W b).filter (fun T => z ∈ T ∧ z ∉ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT h
      rw [mem_above] at hT
      exact hz ⟨hT.2.1 h.1, h.2⟩
    rw [this, Finset.card_empty, Nat.cast_zero]
    positivity
  have hf : (above S W b).filter (fun T => z ∈ T ∧ z ∉ S) =
      (above S W b).filter (fun T => z ∈ T) :=
    Finset.filter_congr (fun T _ => and_iff_left hz.2)
  rw [hf]
  set n := ((above S W b).filter (fun T => z ∈ T)).card with hn
  set N := (above S W b).card with hN
  set D : Finset V := Finset.univ.filter (fun y => y ∈ W ∧ y ∉ S) with hD
  have diff : ∀ T : Submodule (ZMod 2) V, S ≤ T →
      (Finset.univ.filter (fun y => y ∈ T ∧ y ∉ S)).card + 2 ^ a =
        2 ^ Module.finrank (ZMod 2) T := by
    intro T hST
    have e : Finset.univ.filter (fun y => y ∈ T ∧ y ∉ S) =
        Finset.univ.filter (fun y => y ∈ T) \ Finset.univ.filter (fun y => y ∈ S) := by
      ext y; simp
    have sub : Finset.univ.filter (fun y => y ∈ S) ⊆ Finset.univ.filter (fun y => y ∈ T) := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hST hy.2⟩
    rw [e, ha, ← card_mem T, ← card_mem S, Finset.card_sdiff_add_card_eq_card sub]
  have hconst : ∀ y ∈ D, ((above S W b).filter (fun T => y ∈ T)).card = n := by
    intro y hy
    rw [hD, Finset.mem_filter] at hy
    exact le_antisymm (count_le S W b hSW y z hy.2.1 hz.1 hy.2.2 hz.2)
      (count_le S W b hSW z y hz.1 hy.2.1 hz.2 hy.2.2)
  have double : ∑ y ∈ D, ((above S W b).filter (fun T => y ∈ T)).card =
      ∑ T ∈ above S W b, (Finset.univ.filter (fun y => y ∈ T ∧ y ∉ S)).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (y : V) (T : Submodule (ZMod 2) V) => y ∈ T) (s := D) (t := above S W b)
    unfold Finset.bipartiteAbove Finset.bipartiteBelow at h
    rw [h]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    rw [mem_above] at hT
    congr 1
    ext y
    simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hT.2.1 h.1, h.2⟩, h.1⟩⟩
  have hDc : D.card + 2 ^ a = 2 ^ c := diff W hSW
  have lhs : ∑ y ∈ D, ((above S W b).filter (fun T => y ∈ T)).card = D.card * n := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have rhs : (∑ T ∈ above S W b, (Finset.univ.filter (fun y => y ∈ T ∧ y ∉ S)).card) + N * 2 ^ a =
      N * 2 ^ b := by
    rw [hN, ← smul_eq_mul, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    rw [mem_above] at hT
    rw [diff T hT.1, hT.2.2]
  rw [← double, lhs] at rhs
  have R1 : (D.card : ℝ) + 2 ^ a = 2 ^ c := by exact_mod_cast hDc
  have R2 : (D.card : ℝ) * n + N * 2 ^ a = N * 2 ^ b := by exact_mod_cast rhs
  have hbc' : (2 : ℝ) ^ b ≤ 2 ^ c := pow_le_pow_right₀ (by norm_num) hbc.le
  have hac : (2 : ℝ) ^ a < 2 ^ c := pow_lt_pow_right₀ (by norm_num) (lt_of_le_of_lt hab hbc)
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have hD' : (D.card : ℝ) = 2 ^ c - 2 ^ a := by linarith
  rw [hD'] at R2
  have key : (n : ℝ) * 2 ^ c * (2 ^ c - 2 ^ a) ≤ N * 2 ^ b * (2 ^ c - 2 ^ a) := by
    have e : (n : ℝ) * (2 ^ c - 2 ^ a) = N * (2 ^ b - 2 ^ a) := by linear_combination R2
    have : (n : ℝ) * 2 ^ c * (2 ^ c - 2 ^ a) = N * ((2 ^ b - 2 ^ a) * 2 ^ c) := by
      linear_combination (2 : ℝ) ^ c * e
    rw [this, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h0 : (0 : ℝ) ≤ 2 ^ a := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hbc' h0]
  exact le_of_mul_le_mul_right key (sub_pos.2 hac)

end Count

open Classical in
lemma sum_res_le {β τ : Type} [Fintype β] (s : Finset τ) (Q : τ → β → Prop) (φ : β → ℂ) (C : ℝ)
    (h : ∀ f, ((s.filter (fun t => Q t f)).card : ℝ) ≤ C) :
    ∑ t ∈ s, normSq (res (fun f => Q t f) φ) ≤ C * normSq φ := by
  simp_rw [normSq_res]
  rw [Finset.sum_comm]
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun f _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h f) (Complex.normSq_nonneg _)

lemma normSq_sub_unit {β : Type} [Fintype β] (a b : β → ℂ) (ha : normSq a = 1)
    (hb : normSq b = 1) : normSq (a - b) = 2 * (1 - (inner' a b).re) := by
  have : normSq (a - b) = normSq a + normSq b - 2 * (inner' a b).re := by
    unfold normSq inner'
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Pi.sub_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [this, ha, hb]
  ring

lemma normSq_subspaceState {d : ℕ} (S : Submodule (ZMod 2) (Bits (Fin d))) :
    normSq (subspaceState S) = 1 := by
  classical
  have h : ∀ z, Complex.normSq (subspaceState S z) =
      if z ∈ S then ((Nat.card S : ℝ))⁻¹ else 0 := by
    intro z
    unfold subspaceState
    split_ifs
    · rw [map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · simp
  unfold normSq
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  refine mul_inv_cancel₀ ?_
  have : Nonempty S := ⟨0⟩
  exact_mod_cast (Nat.card_pos (α := S)).ne'

section Alg

variable {d k r : ℕ}

abbrev QG (d k r : ℕ) := Gate (Fin d ⊕ Fin k) Unit (fun _ => d) (fun _ => r + 1)

noncomputable def M (O : Bits (Fin d) → Option (Bits (Fin r))) (g : QG d k r) :
    Matrix (Bits (Fin d ⊕ Fin k)) (Bits (Fin d ⊕ Fin k)) ℂ :=
  g.mat (fun _ q => encOpt (O q))

open Classical in
noncomputable def ini (ψ : Bits (Fin d) → ℂ) : Bits (Fin d ⊕ Fin k) → ℂ :=
  fun f => ψ (fun j => f (Sum.inl j)) * (if ∀ j, f (Sum.inr j) = 0 then 1 else 0)

lemma run_eq (U : QueryAlg d k r) (O : Bits (Fin d) → Option (Bits (Fin r)))
    (ψ : Bits (Fin d) → ℂ) : U.run O ψ = run (M O) U.gates (ini ψ) := by
  unfold QueryAlg.run circMat
  rw [foldl_mul_mulVec, one_mulVec]
  rfl

lemma normSq_ini (ψ : Bits (Fin d) → ℂ) : normSq (ini (k := k) ψ) = normSq ψ := by
  classical
  unfold normSq
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin d) (Fin k) (ZMod 2)).symm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (0 : Fin k → ZMod 2)]
  · simp [ini, Equiv.sumArrowEquivProdArrow]
  · intro y _ hy
    have h : ¬ ∀ j, y j = 0 := fun h => hy (funext h)
    simp [ini, Equiv.sumArrowEquivProdArrow, h]
  · simp

open Classical in
noncomputable def wt (L : List (QG d k r)) (O : Bits (Fin d) → Option (Bits (Fin r)))
    (Z : Bits (Fin d) → Prop) (ψ : Bits (Fin d ⊕ Fin k) → ℂ) (i : Fin L.length) : ℝ :=
  match L[i] with
  | .query _ inp _ => normSq (res (fun f => Z (f ∘ inp)) (run (M O) (L.take i) ψ))
  | _ => 0

lemma dist_bound (L : List (QG d k r)) (hwf : ∀ g ∈ L, g.WellFormed)
    (O O' : Bits (Fin d) → Option (Bits (Fin r))) (Z : Bits (Fin d) → Prop)
    (hZ : ∀ q, ¬ Z q → O' q = O q) (ψ : Bits (Fin d ⊕ Fin k) → ℂ) :
    normSq (run (M O) L ψ - run (M O') L ψ) ≤ 4 * L.length * ∑ i, wt L O Z ψ i := by
  classical
  have hw0 : ∀ i, 0 ≤ wt L O Z ψ i := by
    intro i
    unfold wt
    split
    · exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
    · exact le_rfl
  have hsym : normSq (run (M O) L ψ - run (M O') L ψ) =
      nv (run (M O') L ψ - run (M O) L ψ) ^ 2 := by
    rw [← nv_sq]
    simp only [nv, WithLp.toLp_sub, norm_sub_rev]
  have h : nv (run (M O') L ψ - run (M O) L ψ) ≤ ∑ i, 2 * Real.sqrt (wt L O Z ψ i) := by
    refine hybrid (M O') (M O) L (fun g hg => gate_iso _ g (hwf g hg)) _ _ (fun i => ?_)
    have hg := hwf L[i] (List.getElem_mem _)
    set φ := run (M O) (L.take i) ψ with hφ
    unfold wt
    rw [← hφ]
    unfold M
    generalize L[i] = g at hg ⊢
    cases g with
    | one c U => simp [Gate.mat, nv_zero]
    | two c₁ c₂ U => simp [Gate.mat, nv_zero]
    | query u inp out =>
      simp only [Gate.mat]
      rw [← nv_eq_sqrt]
      exact query_diff _ _ inp out hg Z (fun q hq => by rw [hZ q hq]) φ
  rw [hsym]
  refine le_trans (pow_le_pow_left₀ (nv_nonneg _) h 2) ?_
  refine le_trans sq_sum_le_card_mul_sum_sq (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin]
  simp_rw [mul_pow, Real.sq_sqrt (hw0 _)]
  rw [← Finset.mul_sum]
  ring

end Alg

open Classical in
lemma main {d k r : ℕ} (a b c : ℕ) (hab : a ≤ b) (hbc : b < c)
    (W : Submodule (ZMod 2) (Bits (Fin d))) (hW : Module.finrank (ZMod 2) W = c)
    (U : QueryAlg d k r) (hwf : ∀ g ∈ U.gates, g.WellFormed)
    (OS : Submodule (ZMod 2) (Bits (Fin d)) → Bits (Fin d) → Option (Bits (Fin r)))
    (OST : Submodule (ZMod 2) (Bits (Fin d)) → Submodule (ZMod 2) (Bits (Fin d)) →
      Bits (Fin d) → Option (Bits (Fin r)))
    (hOS : ∀ S z, z ∉ S → OS S z = none)
    (hOST : ∀ S T z, (z ∈ S → OST S T z = OS S z) ∧ (z ∉ T → OST S T z = none)) :
    tdPairs (subspacePairs W a b) (fun S _ => U.run (OS S) (subspaceState S))
        (fun S T => U.run (OST S T) (subspaceState S)) ≤
      2 * (U.gates.length : ℝ) * Real.sqrt ((2 : ℝ) ^ b / 2 ^ c) := by
  set 𝒮 : Finset (Submodule (ZMod 2) (Bits (Fin d))) :=
    Finset.univ.filter (fun S => S ≤ W ∧ Module.finrank (ZMod 2) S = a) with h𝒮
  set P : Finset (Submodule (ZMod 2) (Bits (Fin d)) × Submodule (ZMod 2) (Bits (Fin d))) :=
    Finset.univ.filter (fun p => p.1 ≤ p.2 ∧ p.2 ≤ W ∧ Module.finrank (ZMod 2) p.1 = a ∧
      Module.finrank (ZMod 2) p.2 = b) with hP
  have hset : subspacePairs W a b = ↑P := by
    ext p
    simp [subspacePairs, hP]
  have memP : ∀ p, p ∈ P ↔ p.1 ∈ 𝒮 ∧ p.2 ∈ above p.1 W b := by
    intro p
    simp only [hP, h𝒮, Finset.mem_filter, Finset.mem_univ, true_and, mem_above]
    exact ⟨fun h => ⟨⟨le_trans h.1 h.2.1, h.2.2.1⟩, h.1, h.2.1, h.2.2.2⟩,
      fun h => ⟨h.2.1, h.2.2.1, h.1.2, h.2.2.2⟩⟩
  have hPne : P.Nonempty := by
    obtain ⟨T, hTW, hT⟩ := exists_sub W b (by omega)
    obtain ⟨S, hST, hS⟩ := exists_sub T a (by omega)
    exact ⟨(S, T), by simp [hP, hST, hTW, hS, hT]⟩
  set N : ℝ := (P.card : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]; exact_mod_cast hPne.card_pos
  set ψS : Submodule (ZMod 2) (Bits (Fin d)) → Bits (Fin d ⊕ Fin k) → ℂ :=
    fun S => U.run (OS S) (subspaceState S) with hψS
  set ψT : Submodule (ZMod 2) (Bits (Fin d)) → Submodule (ZMod 2) (Bits (Fin d)) →
      Bits (Fin d ⊕ Fin k) → ℂ := fun S T => U.run (OST S T) (subspaceState S) with hψT
  have hunit : ∀ (O : Bits (Fin d) → Option (Bits (Fin r))) (S), normSq
      (run (M O) U.gates (ini (k := k) (subspaceState S))) = 1 := by
    intro O S
    rw [normSq_run (M O) U.gates (fun g hg => gate_iso _ g (hwf g hg)), normSq_ini,
      normSq_subspaceState]
  have uS : ∀ S, normSq (ψS S) = 1 := fun S => by
    simp only [hψS, run_eq]; exact hunit _ _
  have uT : ∀ S T, normSq (ψT S T) = 1 := fun S T => by
    simp only [hψT, run_eq]; exact hunit _ _
  set n : ℝ := (U.gates.length : ℝ) with hn
  set ρ : ℝ := (2 : ℝ) ^ b / 2 ^ c with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have total : ∑ p ∈ P, normSq (ψS p.1 - ψT p.1 p.2) ≤ 4 * n ^ 2 * ρ * N := by
    set w : Submodule (ZMod 2) (Bits (Fin d)) × Submodule (ZMod 2) (Bits (Fin d)) →
        Fin U.gates.length → ℝ := fun p i =>
      wt U.gates (OS p.1) (fun q => q ∈ p.2 ∧ q ∉ p.1) (ini (subspaceState p.1)) i with hw
    have step1 : ∀ p ∈ P, normSq (ψS p.1 - ψT p.1 p.2) ≤ 4 * n * ∑ i, w p i := by
      intro p hp
      rw [memP, mem_above] at hp
      have hST : p.1 ≤ p.2 := hp.2.1
      simp only [hψS, hψT, run_eq]
      refine dist_bound U.gates hwf (OS p.1) (OST p.1 p.2) (fun q => q ∈ p.2 ∧ q ∉ p.1)
        (fun q hq => ?_) _
      by_cases h1 : q ∈ p.1
      · exact (hOST p.1 p.2 q).1 h1
      · have h2 : q ∉ p.2 := fun h2 => hq ⟨h2, h1⟩
        rw [(hOST p.1 p.2 q).2 h2, hOS p.1 q h1]
    have step2 : ∀ i, ∑ p ∈ P, w p i ≤ ρ * N := by
      intro i
      rw [Finset.sum_finset_product P 𝒮 (fun S => above S W b) memP]
      have hNsum : N = ∑ S ∈ 𝒮, ((above S W b).card : ℝ) := by
        rw [hN, Finset.card_eq_sum_ones,
          Finset.sum_finset_product P 𝒮 (fun S => above S W b) memP]
        push_cast
        simp
      rw [hNsum, Finset.mul_sum]
      refine Finset.sum_le_sum (fun S hS => ?_)
      rw [h𝒮, Finset.mem_filter] at hS
      obtain ⟨-, hSW, hSa⟩ := hS
      have cnt := fun z => count_bound S W b hSW (hSa ▸ hab) (hW ▸ hbc) z
      rw [hW, ← hρ] at cnt
      simp only [hw, wt]
      split
      · rename_i u inp out _
        have hφ : normSq (run (M (OS S)) (U.gates.take i) (ini (k := k) (subspaceState S))) = 1 := by
          rw [normSq_run (M (OS S)) _ (fun g hg => gate_iso _ g (hwf g (List.mem_of_mem_take hg))),
            normSq_ini, normSq_subspaceState]
        refine le_trans (sum_res_le (above S W b) (fun T f => f ∘ inp ∈ T ∧ f ∘ inp ∉ S) _
          (ρ * (above S W b).card) (fun f => ?_)) (le_of_eq ?_)
        · rw [mul_comm]
          convert cnt (f ∘ inp)
        · rw [hφ, mul_one]
      · rw [Finset.sum_const_zero]
        positivity
    calc ∑ p ∈ P, normSq (ψS p.1 - ψT p.1 p.2) ≤ ∑ p ∈ P, 4 * n * ∑ i, w p i :=
          Finset.sum_le_sum step1
      _ = 4 * n * ∑ i, ∑ p ∈ P, w p i := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 4 * n * ∑ _i : Fin U.gates.length, ρ * N := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => step2 i)) ?_
          positivity
      _ = 4 * n ^ 2 * ρ * N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hn]
          ring
  unfold tdPairs
  have hcard : Nat.card (subspacePairs W a b) = P.card := by
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard, hset, finsum_mem_coe_finset]
  set Z : ℂ := ((P.card : ℂ))⁻¹ * ∑ p ∈ P, inner' (ψS p.1) (ψT p.1 p.2) with hZ
  show Real.sqrt (1 - Complex.normSq Z) ≤ _
  have hZre : Z.re = N⁻¹ * ∑ p ∈ P, (inner' (ψS p.1) (ψT p.1 p.2)).re := by
    have : ((P.card : ℂ))⁻¹ = ((N⁻¹ : ℝ) : ℂ) := by rw [hN]; push_cast; rfl
    rw [hZ, this, Complex.re_ofReal_mul, Complex.re_sum]
  have hsum : ∑ p ∈ P, normSq (ψS p.1 - ψT p.1 p.2) = 2 * N * (1 - Z.re) := by
    simp_rw [normSq_sub_unit _ _ (uS _) (uT _ _)]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hN,
      hZre]
    field_simp
  have h2 : 2 * (1 - Z.re) ≤ 4 * n ^ 2 * ρ := by
    rw [hsum] at total
    refine le_of_mul_le_mul_right ?_ hNpos
    linear_combination total
  have h3 : 1 - Complex.normSq Z ≤ 4 * n ^ 2 * ρ := by
    refine le_trans ?_ h2
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (Z.re - 1), mul_self_nonneg Z.im]
  refine le_trans (Real.sqrt_le_sqrt h3) (le_of_eq ?_)
  have e : 4 * n ^ 2 * ρ = (2 * n) ^ 2 * ρ := by ring
  have hn0 : 0 ≤ 2 * n := by positivity
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn0]

end QubitTracking.Dev.Q713B51

namespace QubitTracking

theorem chk_lemma_5_1 (a b c d : ℕ → ℕ) (ha : PPADSIS.SubexpSIS.PolyBounded a)
    (hb : PPADSIS.SubexpSIS.PolyBounded b) (hc : PPADSIS.SubexpSIS.PolyBounded c)
    (hd : PPADSIS.SubexpSIS.PolyBounded d) (habcd : ∀ l, a l ≤ b l ∧ b l < c l ∧ c l ≤ d l)
    (W : (l : ℕ) → Submodule (ZMod 2) (Bits (Fin (d l))))
    (hW : ∀ l, Module.finrank (ZMod 2) (W l) = c l)
    (k r : ℕ → ℕ) (U : (l : ℕ) → QueryAlg (d l) (k l) (r l)) (hU : QAEfficient U)
    (OS : (l : ℕ) → Submodule (ZMod 2) (Bits (Fin (d l))) → Bits (Fin (d l)) → Option (Bits (Fin (r l))))
    (OST : (l : ℕ) → Submodule (ZMod 2) (Bits (Fin (d l))) → Submodule (ZMod 2) (Bits (Fin (d l))) →
      Bits (Fin (d l)) → Option (Bits (Fin (r l))))
    (hOS : ∀ l S z, z ∉ S → OS l S z = none)
    (hOST : ∀ l S T z, (z ∈ S → OST l S T z = OS l S z) ∧ (z ∉ T → OST l S T z = none)) :
    ∃ q : ℕ → ℕ, PPADSIS.SubexpSIS.PolyBounded q ∧
      ∀ l, tdPairs (subspacePairs (W l) (a l) (b l))
          (fun S _ => (U l).run (OS l S) (subspaceState S))
          (fun S T => (U l).run (OST l S T) (subspaceState S)) ≤
        (q l : ℝ) / (2 : ℝ) ^ (((c l : ℝ) - (b l : ℝ)) / 2) := by
  obtain ⟨p, ⟨e, he⟩, h⟩ := hU
  refine ⟨fun l => 2 * p l, ⟨e + 1, fun l => ?_⟩, fun l => ?_⟩
  · rw [pow_succ, mul_comm ((l + 2) ^ e)]
    exact Nat.mul_le_mul (by omega) (he l)
  · refine le_trans (Dev.Q713B51.main (a l) (b l) (c l) (habcd l).1 (habcd l).2.1 (W l) (hW l)
      (U l) (h l).1 (OS l) (OST l) (hOS l) (hOST l)) ?_
    have hs : Real.sqrt ((2 : ℝ) ^ b l / 2 ^ c l) =
        ((2 : ℝ) ^ (((c l : ℝ) - (b l : ℝ)) / 2))⁻¹ := by
      have h2 : (0 : ℝ) ≤ 2 := by norm_num
      rw [← Real.rpow_neg h2, Real.sqrt_eq_rpow, ← Real.rpow_natCast 2 (b l),
        ← Real.rpow_natCast 2 (c l), ← Real.rpow_sub two_pos, ← Real.rpow_mul h2]
      congr 1
      ring
    rw [hs, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (Real.rpow_nonneg (by norm_num) _))
    have : ((U l).gates.length : ℝ) ≤ (p l : ℝ) := by exact_mod_cast (h l).2
    push_cast
    exact mul_le_mul_of_nonneg_left this (by norm_num)

end QubitTracking
end

theorem solution : type_of% @QubitTracking.chk_lemma_5_1 := @QubitTracking.chk_lemma_5_1
