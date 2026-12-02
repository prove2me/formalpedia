-- Prove2me | solution 1 for SymCircMM.theorem_3_5_lower_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:45:45.498183+00:00
-- url     : https://prove2.me/submissions/83f2f9da-6066-4d89-8761-a6b84c80325e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4a.hex_55.Def_SymCircMM_Circuit_IsGSymmetric
import Definitions.hex_17.hex_b2.Def_SymCircMM_WCircuit_IsBilinear
import Definitions.hex_83.hex_fd.Def_SymCircMM_util
import Definitions.hex_d6.hex_3d.Def_SymCircMM_permRep
import Theorems.hex_05.hex_ba.Thm_SymCircMM_proposition_4_2_bilinear_reduction
import Theorems.hex_fc.hex_e1.Thm_SymCircMM_lemma_4_7_utility_count
import Theorems.hex_7a.hex_97.Thm_SymCircMM_lemma_4_8_utility_le_orbit

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymCircMM.Dev.T35

open SymCircMM

section Dual

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] {G : Subgroup (Equiv.Perm ι)}

theorem permRep_apply (g : G) (v : ι → F) (j : ι) :
    permRep F G g v j = v ((g : Equiv.Perm ι).symm j) := rfl

theorem dotForm_invariant (g : G) (x y : ι → F) :
    dotForm (permRep F G g x) (permRep F G g y) = dotForm x y := by
  unfold dotForm
  simp only [permRep_apply]
  exact Equiv.sum_comp (g : Equiv.Perm ι).symm (fun j => x j * y j)

theorem dotForm_inv_left (g : G) (x y : ι → F) :
    dotForm (permRep F G g⁻¹ x) y = dotForm x (permRep F G g y) := by
  rw [← dotForm_invariant g (permRep F G g⁻¹ x) y, ← Module.End.mul_apply, ← map_mul]
  simp

/-- The dot form as a bilinear map. -/
def bil : (ι → F) →ₗ[F] (ι → F) →ₗ[F] F :=
  LinearMap.mk₂ F dotForm
    (by intros; simp [dotForm, add_mul, Finset.sum_add_distrib])
    (by intros; simp [dotForm, Finset.mul_sum, mul_assoc])
    (by intros; simp [dotForm, mul_add, Finset.sum_add_distrib])
    (by intros; simp [dotForm, Finset.mul_sum, mul_left_comm])

/-- `y ↦ ⟨·, y⟩|_W`. -/
def rho (W : Subrepresentation (permRep F G)) : (ι → F) →ₗ[F] Module.Dual F W.toSubmodule :=
  (bil.domRestrict W.toSubmodule).flip

theorem rho_apply (W : Subrepresentation (permRep F G)) (y : ι → F) (w : W.toSubmodule) :
    rho W y w = dotForm (w : ι → F) y := rfl

theorem rho_surj (W : Subrepresentation (permRep F G)) : Function.Surjective (rho W) := by
  intro f
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  refine ⟨fun j => g (Pi.single j 1), ?_⟩
  ext w
  rw [rho_apply]
  have : (w : ι → F) = ∑ j, (w : ι → F) j • (Pi.single j 1 : ι → F) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have h2 : g (w : ι → F) = f w := by
    have := LinearMap.congr_fun hg w
    simpa using this
  rw [← h2]
  conv_rhs => rw [this]
  simp [dotForm, map_sum, mul_comm]

theorem exists_dual [Finite G] (hG : (Nat.card G : F) ≠ 0)
    (W : Subrepresentation (permRep F G)) :
    ∃ W' : Subrepresentation (permRep F G),
      Nonempty (W'.toRepresentation.Equiv W.toRepresentation.dual) := by
  haveI : NeZero (Nat.card G : F) := ⟨hG⟩
  let K : Subrepresentation (permRep F G) :=
    { toSubmodule := LinearMap.ker (rho W)
      apply_mem_toSubmodule := by
        intro g v hv
        rw [LinearMap.mem_ker] at hv ⊢
        ext w
        rw [rho_apply, LinearMap.zero_apply]
        have h1 : (permRep F G g⁻¹ (w : ι → F)) ∈ W.toSubmodule := W.apply_mem_toSubmodule _ w.2
        have h2 := LinearMap.congr_fun hv ⟨_, h1⟩
        rw [rho_apply] at h2
        rw [← dotForm_inv_left]
        simpa using h2 }
  obtain ⟨W', hW'⟩ := exists_isCompl K
  refine ⟨W', ⟨?_⟩⟩
  have hbij : Function.Bijective ((rho W).domRestrict W'.toSubmodule) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      have h1 : (y : ι → F) ∈ K.toSubmodule := by
        show _ ∈ LinearMap.ker (rho W)
        simpa using hy
      have h2 : (y : ι → F) ∈ W'.toSubmodule := y.2
      have : (y : ι → F) ∈ (K ⊓ W').toSubmodule := ⟨h1, h2⟩
      rw [hW'.inf_eq_bot] at this
      exact Subtype.ext this
    · intro f
      obtain ⟨y, hy⟩ := rho_surj W f
      have hy' : y ∈ (K ⊔ W').toSubmodule := by rw [hW'.sup_eq_top]; trivial
      rw [Subrepresentation.toSubmodule_sup, Submodule.mem_sup] at hy'
      obtain ⟨k, hk, w', hw', rfl⟩ := hy'
      refine ⟨⟨w', hw'⟩, ?_⟩
      have : rho W k = 0 := hk
      simpa [this] using hy
  refine Representation.Equiv.mk (LinearEquiv.ofBijective _ hbij) ?_
  intro g
  ext w f
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply,
    LinearMap.domRestrict_apply, Representation.dual_apply, Module.Dual.transpose_apply]
  rw [rho_apply]
  change dotForm (f : ι → F) (permRep F G g (w : ι → F)) = rho W (w : ι → F) _
  rw [rho_apply, ← dotForm_inv_left]
  rfl

end Dual


section Circ

variable {F X γ : Type} [Field F] [Fintype γ]

theorem wval_eq (C : WCircuit F X γ) (g : γ) :
    C.val g = match C.label g with
      | .input x => MvPolynomial.X x
      | .const c => MvPolynomial.C c
      | .add => ∑ c, (C.wire g c : MvPolynomial X F) * MvPolynomial.C (C.coef g c) * C.val c
      | .mul => ∏ c, C.val c ^ C.wire g c := by
  rw [WCircuit.val, WellFounded.fix_eq]
  rcases C.label g with x | c | _ | _
  · rfl
  · rfl
  · refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with h
    · simp [h]
    · rfl
  · refine Finset.prod_congr rfl fun c _ => ?_
    split_ifs with h
    · simp [h]
    · rfl

theorem val_rename (C : WCircuit F X γ) (π : X → X) (φ : γ ≃ γ) (h : C.Extends π φ) (g : γ) :
    C.val (φ g) = MvPolynomial.rename π (C.val g) := by
  induction g using C.toCircuit.wf.induction with
  | _ g IH =>
  have hl := h.1.2 g
  rw [wval_eq C (φ g), wval_eq C g]
  rcases hg : C.label g with x | c | _ | _ <;> rw [hg] at hl <;> simp only [GateLabel.map] at hl <;>
    rw [hl]
  · simp
  · simp
  · rw [map_sum]
    symm
    refine Fintype.sum_equiv φ _ _ (fun c => ?_)
    rw [h.1.1 g c, h.2 g c]
    by_cases hw : C.wire g c = 0
    · simp [hw]
    · rw [IH c hw]; simp [map_mul]
  · rw [map_prod]
    symm
    refine Fintype.prod_equiv φ _ _ (fun c => ?_)
    rw [h.1.1 g c, map_pow]
    by_cases hw : C.wire g c = 0
    · simp [hw]
    · rw [IH c hw]

theorem val_mul_two (C : WCircuit F X γ) (g l r : γ) (hg : (C.label g).isMul = true)
    (hlr : l ≠ r) (hl : C.wire g l = 1) (hr : C.wire g r = 1)
    (h0 : ∀ c, c ≠ l → c ≠ r → C.wire g c = 0) : C.val g = C.val l * C.val r := by
  rw [wval_eq C g]
  rcases hlab : C.label g with x | c | _ | _
  · rw [hlab] at hg; simp [GateLabel.isMul] at hg
  · rw [hlab] at hg; simp [GateLabel.isMul] at hg
  · rw [hlab] at hg; simp [GateLabel.isMul] at hg
  · rw [Fintype.prod_eq_mul l r hlr]
    · simp [hl, hr]
    · intro c hc
      simp [h0 c hc.1 hc.2]

theorem sum_two (C : WCircuit F X γ) (g l r : γ)
    (hlr : l ≠ r) (hl : C.wire g l = 1) (hr : C.wire g r = 1)
    (h0 : ∀ c, c ≠ l → c ≠ r → C.wire g c = 0) :
    ∑ c, (C.wire g c : MvPolynomial X F) * C.val c = C.val l + C.val r := by
  rw [Fintype.sum_eq_add l r hlr]
  · simp [hl, hr]
  · intro c hc
    simp [h0 c hc.1 hc.2]

theorem Sg_rename (C : WCircuit F X γ) (π : X → X) (φ : γ ≃ γ) (h : C.Extends π φ) (g : γ) :
    ∑ c, (C.wire (φ g) c : MvPolynomial X F) * C.val c =
      MvPolynomial.rename π (∑ c, (C.wire g c : MvPolynomial X F) * C.val c) := by
  rw [map_sum]
  symm
  refine Fintype.sum_equiv φ _ _ (fun c => ?_)
  rw [h.1.1 g c, val_rename C π φ h c]
  simp

end Circ


section Forms

variable {ι F : Type} [Fintype ι] [Field F]

/-- The `A`-part linear form of a polynomial: its coefficients at the monomials `A_p`. -/
noncomputable def lA (P : MvPolynomial (MMVar ι) F) : Module.Dual F (Matrix ι ι F) where
  toFun X := ∑ p : ι × ι, MvPolynomial.coeff (Finsupp.single (Sum.inl p) 1) P * X p.1 p.2
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.mul_sum, mul_left_comm]

noncomputable def lB (P : MvPolynomial (MMVar ι) F) : Module.Dual F (Matrix ι ι F) where
  toFun X := ∑ p : ι × ι, MvPolynomial.coeff (Finsupp.single (Sum.inr p) 1) P * X p.1 p.2
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.mul_sum, mul_left_comm]

theorem lA_apply (P : MvPolynomial (MMVar ι) F) (X : Matrix ι ι F) :
    lA P X = ∑ p : ι × ι, MvPolynomial.coeff (Finsupp.single (Sum.inl p) 1) P * X p.1 p.2 := rfl

theorem lB_apply (P : MvPolynomial (MMVar ι) F) (X : Matrix ι ι F) :
    lB P X = ∑ p : ι × ι, MvPolynomial.coeff (Finsupp.single (Sum.inr p) 1) P * X p.1 p.2 := rfl

theorem lA_add (P Q : MvPolynomial (MMVar ι) F) : lA (P + Q) = lA P + lA Q := by
  ext X; simp [lA_apply, add_mul, Finset.sum_add_distrib]

theorem lB_add (P Q : MvPolynomial (MMVar ι) F) : lB (P + Q) = lB P + lB Q := by
  ext X; simp [lB_apply, add_mul, Finset.sum_add_distrib]

theorem weight_single_bideg (x : MMVar ι) : Finsupp.weight bideg (Finsupp.single x 1) = bideg x := by
  simp [Finsupp.weight_single]

theorem lA_of_wh01 (Q : MvPolynomial (MMVar ι) F)
    (hQ : MvPolynomial.IsWeightedHomogeneous bideg Q (0, 1)) : lA Q = 0 := by
  ext X
  rw [lA_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  have : MvPolynomial.coeff (Finsupp.single (Sum.inl p) 1) Q = 0 := by
    by_contra h
    have := hQ h
    rw [weight_single_bideg] at this
    simp [bideg] at this
  simp [this]

theorem lB_of_wh10 (Q : MvPolynomial (MMVar ι) F)
    (hQ : MvPolynomial.IsWeightedHomogeneous bideg Q (1, 0)) : lB Q = 0 := by
  ext X
  rw [lB_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  have : MvPolynomial.coeff (Finsupp.single (Sum.inr p) 1) Q = 0 := by
    by_contra h
    have := hQ h
    rw [weight_single_bideg] at this
    simp [bideg] at this
  simp [this]

theorem weight_sum_eq (s : MMVar ι →₀ ℕ) :
    (Finsupp.weight bideg s).1 + (Finsupp.weight bideg s).2 = s.sum (fun _ n => n) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Finsupp.sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases x with x | x <;> simp [bideg]

theorem wh10_monomial (s : MMVar ι →₀ ℕ) (h : Finsupp.weight bideg s = (1, 0)) :
    ∃ p, s = Finsupp.single (Sum.inl p) 1 := by
  have h1 : s.sum (fun _ n => n) = 1 := by
    rw [← weight_sum_eq, h]; simp
  obtain ⟨a, rfl⟩ := (Finsupp.sum_eq_one_iff _).mp h1
  rcases a with p | p
  · exact ⟨p, rfl⟩
  · rw [weight_single_bideg] at h
    simp [bideg] at h

theorem wh01_monomial (s : MMVar ι →₀ ℕ) (h : Finsupp.weight bideg s = (0, 1)) :
    ∃ p, s = Finsupp.single (Sum.inr p) 1 := by
  have h1 : s.sum (fun _ n => n) = 1 := by
    rw [← weight_sum_eq, h]; simp
  obtain ⟨a, rfl⟩ := (Finsupp.sum_eq_one_iff _).mp h1
  rcases a with p | p
  · rw [weight_single_bideg] at h
    simp [bideg] at h
  · exact ⟨p, rfl⟩

theorem wh10_struct (P : MvPolynomial (MMVar ι) F)
    (hP : MvPolynomial.IsWeightedHomogeneous bideg P (1, 0)) :
    P = ∑ p : ι × ι, MvPolynomial.C (MvPolynomial.coeff (Finsupp.single (Sum.inl p) 1) P) *
      MvPolynomial.X (Sum.inl p) := by
  classical
  ext s
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases hs : MvPolynomial.coeff s P = 0
  · rw [hs]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hps : Finsupp.single (Sum.inl p) 1 = s
    · rw [if_pos hps, hps, hs]; simp
    · rw [if_neg hps]; simp
  · obtain ⟨p, rfl⟩ := wh10_monomial s (hP hs)
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      rw [if_neg]
      · simp
      · intro h
        apply hq
        have := Finsupp.single_left_injective (one_ne_zero) h
        simpa using this
    · simp

theorem wh01_struct (P : MvPolynomial (MMVar ι) F)
    (hP : MvPolynomial.IsWeightedHomogeneous bideg P (0, 1)) :
    P = ∑ p : ι × ι, MvPolynomial.C (MvPolynomial.coeff (Finsupp.single (Sum.inr p) 1) P) *
      MvPolynomial.X (Sum.inr p) := by
  classical
  ext s
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases hs : MvPolynomial.coeff s P = 0
  · rw [hs]
    symm
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases hps : Finsupp.single (Sum.inr p) 1 = s
    · rw [if_pos hps, hps, hs]; simp
    · rw [if_neg hps]; simp
  · obtain ⟨p, rfl⟩ := wh01_monomial s (hP hs)
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq
      rw [if_neg]
      · simp
      · intro h
        apply hq
        have := Finsupp.single_left_injective (one_ne_zero) h
        simpa using this
    · simp

/-- The evaluation point `(X, Y)`. -/
def ev (X Y : Matrix ι ι F) : MMVar ι → F :=
  Sum.elim (fun p => X p.1 p.2) (fun p => Y p.1 p.2)

theorem eval_wh10 (P : MvPolynomial (MMVar ι) F)
    (hP : MvPolynomial.IsWeightedHomogeneous bideg P (1, 0)) (X Y : Matrix ι ι F) :
    MvPolynomial.aeval (ev X Y) P = lA P X := by
  conv_lhs => rw [wh10_struct P hP]
  simp [lA_apply, ev, map_sum]

theorem eval_wh01 (P : MvPolynomial (MMVar ι) F)
    (hP : MvPolynomial.IsWeightedHomogeneous bideg P (0, 1)) (X Y : Matrix ι ι F) :
    MvPolynomial.aeval (ev X Y) P = lB P Y := by
  conv_lhs => rw [wh01_struct P hP]
  simp [lB_apply, ev, map_sum]

theorem lA_rename [DecidableEq ι] (σ : Equiv.Perm ι) (P : MvPolynomial (MMVar ι) F) :
    lA (MvPolynomial.rename (mmAct σ) P) = (lA P).comp (colPerm σ) := by
  ext X
  rw [LinearMap.comp_apply, lA_apply, lA_apply]
  have hc : ∀ p : ι × ι, MvPolynomial.coeff (Finsupp.single (Sum.inl p) 1)
      (MvPolynomial.rename (mmAct σ) P) =
      MvPolynomial.coeff (Finsupp.single (Sum.inl (p.1, σ.symm p.2)) 1) P := by
    intro p
    have := MvPolynomial.coeff_rename_mapDomain (mmAct σ) (mmAct σ).injective P
      (Finsupp.single (Sum.inl (p.1, σ.symm p.2)) 1)
    rw [Finsupp.mapDomain_single] at this
    simpa [mmAct] using this
  simp only [hc]
  refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl ι) σ.symm) _ _ (fun p => ?_)
  have h2 : ∀ a j, colPerm σ X a j = X a (σ j) := fun _ _ => rfl
  simp [h2, Equiv.prodCongr_apply]
  left; rfl

theorem lB_rename [DecidableEq ι] (σ : Equiv.Perm ι) (P : MvPolynomial (MMVar ι) F) :
    lB (MvPolynomial.rename (mmAct σ) P) = (lB P).comp (rowPerm σ) := by
  ext X
  rw [LinearMap.comp_apply, lB_apply, lB_apply]
  have hc : ∀ p : ι × ι, MvPolynomial.coeff (Finsupp.single (Sum.inr p) 1)
      (MvPolynomial.rename (mmAct σ) P) =
      MvPolynomial.coeff (Finsupp.single (Sum.inr (σ.symm p.1, p.2)) 1) P := by
    intro p
    have := MvPolynomial.coeff_rename_mapDomain (mmAct σ) (mmAct σ).injective P
      (Finsupp.single (Sum.inr (σ.symm p.1, p.2)) 1)
    rw [Finsupp.mapDomain_single] at this
    simpa [mmAct] using this
  simp only [hc]
  refine Fintype.sum_equiv (Equiv.prodCongr σ.symm (Equiv.refl ι)) _ _ (fun p => ?_)
  have h2 : ∀ a j, rowPerm σ X a j = X (σ a) j := fun _ _ => rfl
  simp [h2, Equiv.prodCongr_apply]
  left; rfl

end Forms


section Span

variable {ι F γ : Type} [Fintype ι] [Field F] [Fintype γ]

theorem val_mem_span (C : WCircuit F (MMVar ι) γ) (hb : C.IsBilinear) (g : γ)
    (hg : MvPolynomial.IsWeightedHomogeneous bideg (C.val g) (1, 1)) :
    C.val g ∈ Submodule.span F {p | ∃ m, (C.label m).isMul = true ∧ C.val m = p} := by
  classical
  induction g using C.toCircuit.wf.induction with
  | _ g IH =>
  have hcomp : MvPolynomial.weightedHomogeneousComponent bideg (1, 1) (C.val g) = C.val g := by
    rw [MvPolynomial.weightedHomogeneousComponent_of_mem (n := (1, 1)) hg]; simp
  rcases hlab : C.label g with x | c | _ | _
  · exfalso
    have h1 := wval_eq C g
    rw [hlab] at h1
    simp only at h1
    rw [h1] at hg
    have h2 := MvPolynomial.isWeightedHomogeneous_X F bideg x
    have := hg.inj_right (MvPolynomial.X_ne_zero x) h2
    rcases x with x | x <;> simp [bideg] at this
  · have h1 := wval_eq C g
    rw [hlab] at h1
    simp only at h1
    rw [h1] at hg ⊢
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have h2 : MvPolynomial.IsWeightedHomogeneous bideg (MvPolynomial.C c : MvPolynomial (MMVar ι) F) 0 :=
        MvPolynomial.isWeightedHomogeneous_C _ _
      have := hg.inj_right (by simpa using hc) h2
      simp at this
  · -- add gate
    have h1 := wval_eq C g
    rw [hlab] at h1
    simp only at h1
    have key : ∀ c, (C.wire g c : MvPolynomial (MMVar ι) F) * MvPolynomial.C (C.coef g c) * C.val c =
        ((C.wire g c : F) * C.coef g c) • C.val c := by
      intro c
      rw [MvPolynomial.smul_eq_C_mul, map_mul, map_natCast]
    simp only [key] at h1
    rw [← hcomp, h1, map_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [map_smul]
    by_cases hw : C.wire g c = 0
    · rw [hw]; simp
    refine Submodule.smul_mem _ _ ?_
    by_cases hc : MvPolynomial.IsWeightedHomogeneous bideg (C.val c) (1, 1)
    · rw [MvPolynomial.weightedHomogeneousComponent_of_mem (n := (1, 1)) hc]
      simp only [if_true]
      exact IH c hw hc
    · have : MvPolynomial.weightedHomogeneousComponent bideg (1, 1) (C.val c) = 0 := by
        rcases hb c with h | h | h
        · rw [MvPolynomial.weightedHomogeneousComponent_of_mem (n := (1, 0)) h]; simp
        · rw [MvPolynomial.weightedHomogeneousComponent_of_mem (n := (0, 1)) h]; simp
        · exact absurd h hc
      rw [this]; exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨g, by simp [hlab, GateLabel.isMul], rfl⟩

end Span


section Core

variable {ι F γ : Type} [Fintype ι] [Field F] [Fintype γ]

/-- Evaluation of polynomials at `(X, Y)`, as a function of `(X, Y)`. -/
noncomputable def Psi : MvPolynomial (MMVar ι) F →ₗ[F] (Matrix ι ι F → Matrix ι ι F → F) where
  toFun P := fun X Y => MvPolynomial.aeval (ev X Y) P
  map_add' P Q := by funext X Y; simp
  map_smul' c P := by funext X Y; simp

theorem Psi_apply (P : MvPolynomial (MMVar ι) F) (X Y : Matrix ι ι F) :
    Psi P X Y = MvPolynomial.aeval (ev X Y) P := rfl

/-- The sum of the children of a gate. -/
noncomputable def Sg (C : WCircuit F (MMVar ι) γ) (g : γ) : MvPolynomial (MMVar ι) F :=
  ∑ c, (C.wire g c : MvPolynomial (MMVar ι) F) * C.val c

noncomputable def pairOf (C : WCircuit F (MMVar ι) γ) (g : γ) :
    Module.Dual F (Matrix ι ι F) × Module.Dual F (Matrix ι ι F) :=
  (lA (Sg C g), lB (Sg C g))

def PairSet (C : WCircuit F (MMVar ι) γ) :
    Set (Module.Dual F (Matrix ι ι F) × Module.Dual F (Matrix ι ι F)) :=
  Set.range (fun m : {g : γ // (C.label g).isMul = true} => pairOf C m.1)

def act (σ : Equiv.Perm ι) (p : Module.Dual F (Matrix ι ι F) × Module.Dual F (Matrix ι ι F)) :
    Module.Dual F (Matrix ι ι F) × Module.Dual F (Matrix ι ι F) :=
  (p.1.comp (colPerm σ), p.2.comp (rowPerm σ))

theorem act_mem [DecidableEq ι] {G : Subgroup (Equiv.Perm ι)} (C : WCircuit F (MMVar ι) γ)
    (hsym : C.IsGSymmetric G) (σ : G) {p} (hp : p ∈ PairSet C) : act (σ : Equiv.Perm ι) p ∈ PairSet C := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := hp
  obtain ⟨φ, hφ⟩ := hsym σ σ.2
  refine ⟨⟨φ m, ?_⟩, ?_⟩
  · rw [hφ.1.2 m]
    rcases hl : C.label m with x | c | _ | _ <;> simp [hl, GateLabel.map, GateLabel.isMul] at hm ⊢
  · simp only [pairOf, act, Sg]
    rw [Sg_rename C (mmAct (σ : Equiv.Perm ι)) φ hφ m, lA_rename, lB_rename]

theorem colPerm_mul' (σ τ : Equiv.Perm ι) :
    (colPerm (σ * τ) : Matrix ι ι F →ₗ[F] Matrix ι ι F) = (colPerm τ).comp (colPerm σ) :=
  LinearMap.ext fun _ => rfl

theorem rowPerm_mul' (σ τ : Equiv.Perm ι) :
    (rowPerm (σ * τ) : Matrix ι ι F →ₗ[F] Matrix ι ι F) = (rowPerm τ).comp (rowPerm σ) :=
  LinearMap.ext fun _ => rfl

theorem colPerm_one' : (colPerm (1 : Equiv.Perm ι) : Matrix ι ι F →ₗ[F] Matrix ι ι F) = LinearMap.id :=
  LinearMap.ext fun _ => rfl

theorem rowPerm_one' : (rowPerm (1 : Equiv.Perm ι) : Matrix ι ι F →ₗ[F] Matrix ι ι F) = LinearMap.id :=
  LinearMap.ext fun _ => rfl

noncomputable def pairAction [DecidableEq ι] (G : Subgroup (Equiv.Perm ι)) (C : WCircuit F (MMVar ι) γ)
    (hsym : C.IsGSymmetric G) : MulAction G (PairSet C) where
  smul σ p := ⟨act (σ : Equiv.Perm ι) p.1, act_mem C hsym σ p.2⟩
  one_smul p := by
    apply Subtype.ext
    show act ((1 : G) : Equiv.Perm ι) p.1 = p.1
    simp [act, colPerm_one', rowPerm_one']
  mul_smul σ τ p := by
    apply Subtype.ext
    show act (((σ * τ : G)) : Equiv.Perm ι) p.1 = act (σ : Equiv.Perm ι) (act (τ : Equiv.Perm ι) p.1)
    simp [act, colPerm_mul', rowPerm_mul', LinearMap.comp_assoc]

theorem mmEntry_wh (a b : ι) :
    MvPolynomial.IsWeightedHomogeneous bideg (mmEntry F a b) (1, 1) := by
  unfold mmEntry
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
  have := (MvPolynomial.isWeightedHomogeneous_X F bideg (Sum.inl (a, j) : MMVar ι)).mul
    (MvPolynomial.isWeightedHomogeneous_X F bideg (Sum.inr (j, b) : MMVar ι))
  simpa [bideg] using this

theorem Psi_mmEntry (a b : ι) : Psi (mmEntry F a b) = mmForm a b := by
  funext X Y
  simp [Psi_apply, mmEntry, mmForm, ev, map_sum]

theorem Psi_val_mul (C : WCircuit F (MMVar ι) γ) (hfig : C.IsFigure1) (g : γ)
    (hg : (C.label g).isMul = true) (X Y : Matrix ι ι F) :
    Psi (C.val g) X Y = lA (Sg C g) X * lB (Sg C g) Y := by
  obtain ⟨l, r, hlr, hl, hr, h0, hlA, hrB⟩ := hfig g hg
  rw [val_mul_two C g l r hg hlr hl hr h0, Psi_apply, map_mul]
  have hS : Sg C g = C.val l + C.val r := sum_two C g l r hlr hl hr h0
  rw [hS, lA_add, lB_add, lA_of_wh01 _ hrB, lB_of_wh10 _ hlA, eval_wh10 _ hlA, eval_wh01 _ hrB]
  simp

end Core


section Final

variable {ι F γ : Type} [Fintype ι] [DecidableEq ι] [Field F] [Fintype γ]

theorem core (G : Subgroup (Equiv.Perm ι)) (hG : (Nat.card G : F) ≠ 0)
    {r : ℕ} (W : Fin r → Subrepresentation (permRep F G))
    (hW : ∀ s, (W s).toRepresentation.IsIrreducible)
    (hWW : ∀ s t, s ≠ t → IsEmpty ((W s).toRepresentation.Equiv (W t).toRepresentation))
    (C : WCircuit F (MMVar ι) γ) (out : ι × ι → γ) (hsym : C.IsGSymmetric G)
    (hbil : C.IsBilinear) (hfig : C.IsFigure1) (hcomp : C.ComputesMMAt out) :
    Fintype.card ι ^ 2 * ∑ s, Module.finrank F (W s).toSubmodule ≤ C.numMul := by
  classical
  choose W' hW' using fun s => exists_dual hG (W s)
  letI : MulAction G (PairSet C) := pairAction G C hsym
  haveI : Finite (PairSet C) := (Set.finite_range _).to_subtype
  haveI : Fintype (PairSet C) := Fintype.ofFinite _
  let L : PairSet C → Module.Dual F (Matrix ι ι F) := fun p => p.1.1
  let R : PairSet C → Module.Dual F (Matrix ι ι F) := fun p => p.1.2
  have hL : ∀ (σ : G) (m : PairSet C), L (σ • m) = (L m).comp (colPerm (σ : Equiv.Perm ι)) :=
    fun _ _ => rfl
  have hR : ∀ (σ : G) (m : PairSet C), R (σ • m) = (R m).comp (rowPerm (σ : Equiv.Perm ι)) :=
    fun _ _ => rfl
  have hout : ∀ a b, mmForm a b ∈ Submodule.span F (Set.range (gateForm L R)) := by
    intro a b
    have hmem : mmEntry F a b ∈ Submodule.span F {p | ∃ m, (C.label m).isMul = true ∧ C.val m = p} := by
      have h1 := hcomp a b
      have h2 := val_mem_span C hbil (out (a, b)) (by rw [h1]; exact mmEntry_wh a b)
      rwa [h1] at h2
    have h3 := Submodule.apply_mem_span_image_of_mem_span (Psi (ι := ι) (F := F)) hmem
    rw [Psi_mmEntry] at h3
    refine Submodule.span_mono ?_ h3
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    refine ⟨⟨pairOf C m, ⟨m, hm⟩, rfl⟩, ?_⟩
    funext X Y
    exact (Psi_val_mul C hfig m hm X Y).symm
  have h47 := lemma_4_7_utility_count G hG L R hL hR hout W W' hW hWW hW'
  have h48 := fun m => lemma_4_8_utility_le_orbit G hG L R hL hR W W' hW hWW hW' m
  calc Fintype.card ι ^ 2 * ∑ s, Module.finrank F (W s).toSubmodule
      ≤ _ := h47
    _ ≤ ∑ O : MulAction.orbitRel.Quotient G (PairSet C), Nat.card (MulAction.orbit G (Quotient.out O)) :=
        Finset.sum_le_sum fun O _ => h48 _
    _ = Nat.card (PairSet C) := by
        rw [← Nat.card_sigma]
        exact (Nat.card_congr (MulAction.selfEquivSigmaOrbits G (PairSet C))).symm
    _ ≤ Nat.card {g : γ // (C.label g).isMul = true} :=
        Nat.card_le_card_of_surjective (fun m => (⟨pairOf C m.1, m, rfl⟩ : PairSet C))
          (fun p => by
            obtain ⟨p, ⟨m, rfl⟩⟩ := p
            exact ⟨m, rfl⟩)
    _ = C.numMul := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rfl

end Final

end SymCircMM.Dev.T35

namespace SymCircMM

open scoped Classical in
theorem chk_theorem_3_5_lower_bound {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (G : Subgroup (Equiv.Perm ι)) (hG : (Nat.card G : F) ≠ 0)
    {r : ℕ} (W : Fin r → Subrepresentation (permRep F G))
    (hW : ∀ s, (W s).toRepresentation.IsIrreducible)
    (hWW : ∀ s t, s ≠ t → IsEmpty ((W s).toRepresentation.Equiv (W t).toRepresentation))
    {γ : Type} [Fintype γ] (C : Circuit F (MMVar ι) γ) (hC : C.IsGSymmetric G)
    (hMM : C.ComputesMM) :
    Fintype.card ι ^ 2 * ∑ s, Module.finrank F (W s).toSubmodule ≤ 2 * C.size := by
  obtain ⟨out, hout⟩ := hMM
  obtain ⟨K, hK⟩ := proposition_4_2_bilinear_reduction
  obtain ⟨γ', _, C', out', hs, _, hb, hf, hc, _, hnm, _⟩ := hK G C out hC hout
  have := Dev.T35.core G hG W hW hWW C' out' hs hb hf hc
  omega

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_theorem_3_5_lower_bound := @SymCircMM.chk_theorem_3_5_lower_bound
