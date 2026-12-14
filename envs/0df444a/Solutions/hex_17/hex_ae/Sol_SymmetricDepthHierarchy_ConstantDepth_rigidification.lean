-- Prove2me | solution 1 for SymmetricDepthHierarchy.ConstantDepth.rigidification
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:49:09.769439+00:00
-- url     : https://prove2.me/submissions/d6adc34e-e6d6-404f-be2c-d7ef44101201

import Mathlib
import Definitions.hex_b6.hex_33.Def_SymmetricDepthHierarchy_ConstantDepth_Circuit

open scoped Classical

open SymmetricDepthHierarchy.ConstantDepth

namespace P2M_17aecf6f

open SymmetricDepthHierarchy.ConstantDepth Circuit

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {n : ℕ} {V : Type} [Fintype V]

def Cl (F : V → V → Prop) (P : V → Prop) : Prop := ∀ x y, F x y → (P x ↔ P y)

noncomputable def csum (C : Circuit K n V) (g : V) (P : V → Prop) : ℕ :=
  ∑ h, if P h then C.mult g h else 0

def Phi (C : Circuit K n V) (F : V → V → Prop) (g g' : V) : Prop :=
  C.label g = C.label g' ∧ ∀ P : V → Prop, Cl F P → csum C g P = csum C g' P

theorem Phi_mono (C : Circuit K n V) {F G : V → V → Prop} (hFG : ∀ x y, F x y → G x y) :
    ∀ g g', Phi C F g g' → Phi C G g g' := by
  rintro g g' ⟨hl, hs⟩
  exact ⟨hl, fun P hP => hs P (fun x y hxy => hP x y (hFG x y hxy))⟩

def E (C : Circuit K n V) (g g' : V) : Prop :=
  ∃ F : V → V → Prop, (∀ x y, F x y → Phi C F x y) ∧ F g g'

theorem E_coind (C : Circuit K n V) {F : V → V → Prop} (hF : ∀ x y, F x y → Phi C F x y) :
    ∀ x y, F x y → E C x y := fun _ _ h => ⟨F, hF, h⟩

theorem E_post (C : Circuit K n V) : ∀ x y, E C x y → Phi C (E C) x y := by
  rintro x y ⟨F, hF, hxy⟩
  exact Phi_mono C (E_coind C hF) x y (hF x y hxy)

theorem E_pre (C : Circuit K n V) : ∀ x y, Phi C (E C) x y → E C x y :=
  E_coind C (F := Phi C (E C)) (fun x y h => Phi_mono C (E_post C) x y h)

theorem E_refl (C : Circuit K n V) (x : V) : E C x x := by
  apply E_coind C (F := fun a b => a = b)
  · rintro a b rfl
    exact ⟨rfl, fun P _ => rfl⟩
  · rfl

theorem E_symm (C : Circuit K n V) {x y : V} (h : E C x y) : E C y x := by
  apply E_coind C (F := fun a b => E C b a)
  · intro a b hab
    obtain ⟨hl, hs⟩ := E_post C b a hab
    exact ⟨hl.symm, fun P hP => (hs P (fun u v huv => (hP v u huv).symm)).symm⟩
  · exact h

theorem E_trans (C : Circuit K n V) {x y z : V} (h1 : E C x y) (h2 : E C y z) : E C x z := by
  apply E_coind C (F := fun a c => ∃ b, E C a b ∧ E C b c)
  · rintro a c ⟨b, hab, hbc⟩
    obtain ⟨hl1, hs1⟩ := E_post C a b hab
    obtain ⟨hl2, hs2⟩ := E_post C b c hbc
    refine ⟨hl1.trans hl2, fun P hP => ?_⟩
    have hP' : Cl (E C) P := fun u v huv => hP u v ⟨v, huv, E_refl C v⟩
    exact (hs1 P hP').trans (hs2 P hP')
  · exact ⟨y, h1, h2⟩

def Es (C : Circuit K n V) : Setoid V := ⟨E C, ⟨E_refl C, E_symm C, E_trans C⟩⟩

abbrev Q (C : Circuit K n V) := Quotient (Es C)

noncomputable instance instFintypeQ (C : Circuit K n V) : Fintype (Q C) := Quotient.fintype _

def pr (C : Circuit K n V) (h : V) : Q C := Quotient.mk (Es C) h

noncomputable def Cq (C : Circuit K n V) : Circuit K n (Q C) where
  label q := C.label q.out
  mult q r := ∑ h, if pr C h = r then C.mult q.out h else 0
  out := pr C C.out

theorem pr_eq_iff (C : Circuit K n V) (a b : V) : pr C a = pr C b ↔ E C a b :=
  Quotient.eq (r := Es C)

theorem out_E (C : Circuit K n V) (g : V) : E C (pr C g).out g :=
  Quotient.mk_out (s := Es C) g

theorem pr_out (C : Circuit K n V) (q : Q C) : pr C q.out = q := Quotient.out_eq q

theorem label_pr (C : Circuit K n V) (g : V) : (Cq C).label (pr C g) = C.label g :=
  (E_post C _ _ (out_E C g)).1

theorem mult_pr (C : Circuit K n V) (g : V) (r : Q C) :
    (Cq C).mult (pr C g) r = ∑ h, if pr C h = r then C.mult g h else 0 := by
  have := (E_post C _ _ (out_E C g)).2 (fun h => pr C h = r) (by
    intro x y hxy
    show pr C x = r ↔ pr C y = r
    rw [(pr_eq_iff C x y).2 hxy])
  simp only [csum] at this
  show (∑ h, if pr C h = r then C.mult (pr C g).out h else 0) = _
  convert this


theorem pr_surj (C : Circuit K n V) (q : Q C) : ∃ g, pr C g = q := ⟨q.out, pr_out C q⟩

theorem wire_pr (C : Circuit K n V) {h g : V} (hw : C.Wire h g) :
    (Cq C).Wire (pr C h) (pr C g) := by
  unfold Circuit.Wire at *
  rw [mult_pr]
  refine lt_of_lt_of_le hw ?_
  have := Finset.single_le_sum (f := fun x => if pr C x = pr C h then C.mult g x else 0)
    (fun x _ => Nat.zero_le _) (Finset.mem_univ h)
  simpa using this

theorem wire_lift (C : Circuit K n V) {r : Q C} {g : V} (hw : (Cq C).Wire r (pr C g)) :
    ∃ h, pr C h = r ∧ C.Wire h g := by
  unfold Circuit.Wire at *
  rw [mult_pr] at hw
  by_contra hne
  push Not at hne
  have : (∑ h, if pr C h = r then C.mult g h else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with hx
    · exact Nat.le_zero.mp (hne x hx)
    · rfl
  omega

theorem isInput_pr (C : Circuit K n V) (g : V) : (Cq C).IsInput (pr C g) ↔ C.IsInput g := by
  unfold Circuit.IsInput
  rw [label_pr]

/-! ### levels -/

noncomputable def desc {W : Type} [Fintype W] (D : Circuit K n W) (g : W) : Finset W :=
  Finset.univ.filter (fun h => Relation.TransGen D.Wire h g)

noncomputable def lvl {W : Type} [Fintype W] (D : Circuit K n W) (g : W) : ℕ := (desc D g).card

theorem lvl_lt {W : Type} [Fintype W] (D : Circuit K n W)
    (hac : ∀ g, ¬ Relation.TransGen D.Wire g g) {h g : W} (hhg : Relation.TransGen D.Wire h g) :
    lvl D h < lvl D g := by
  unfold lvl
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨h, ?_, ?_⟩
    · simp [desc, hhg]
    · simp [desc, hac h]
  · intro x hx
    simp only [desc, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans hhg

theorem lvl_lt_card {W : Type} [Fintype W] (D : Circuit K n W)
    (hac : ∀ g, ¬ Relation.TransGen D.Wire g g) (g : W) : lvl D g < Fintype.card W := by
  unfold lvl
  apply Finset.card_lt_univ_of_notMem (x := g)
  simp [desc, hac g]

theorem transGen_lift (C : Circuit K n V) {r q : Q C} (h : Relation.TransGen (Cq C).Wire r q) :
    ∀ g, pr C g = q → ∃ x, pr C x = r ∧ Relation.TransGen C.Wire x g := by
  induction h with
  | single hw =>
    intro g hg
    subst hg
    obtain ⟨x, hx, hw'⟩ := wire_lift C hw
    exact ⟨x, hx, .single hw'⟩
  | tail _ hw ih =>
    intro g hg
    subst hg
    obtain ⟨y, hy, hw'⟩ := wire_lift C hw
    obtain ⟨x, hx, ht⟩ := ih y hy
    exact ⟨x, hx, ht.tail hw'⟩

theorem acyclic_q (C : Circuit K n V) (hC : C.WellFormed) :
    ∀ q, ¬ Relation.TransGen (Cq C).Wire q q := by
  intro q hq
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun g => pr C g = q))
    (lvl C) ⟨q.out, by simp [pr_out]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg hmin
  obtain ⟨x, hx, ht⟩ := transGen_lift C hq g hg
  have h1 := lvl_lt C hC.acyclic ht
  have h2 := hmin x hx
  omega

theorem wf_q (C : Circuit K n V) (hC : C.WellFormed) : (Cq C).WellFormed where
  input_no_wire := by
    intro q r hq
    obtain ⟨g, rfl⟩ := pr_surj C q
    rw [isInput_pr] at hq
    rw [mult_pr]
    apply Finset.sum_eq_zero
    intro x _
    simp [hC.input_no_wire g x hq]
  acyclic := acyclic_q C hC
  input_inj := by
    intro q q' hq hq' hl
    have := hC.input_inj q.out q'.out hq hq' hl
    rw [← pr_out C q, ← pr_out C q', this]
  reach_out := by
    intro q
    obtain ⟨g, rfl⟩ := pr_surj C q
    exact Relation.ReflTransGen.lift (pr C) (fun a b h => wire_pr C h) _ _ (hC.reach_out g)

theorem csum_eq (C : Circuit K n V) {P : V → Prop} (hP : Cl (E C) P) (g : V) :
    csum C g P = ∑ r, if P r.out then (Cq C).mult (pr C g) r else 0 := by
  unfold csum
  simp_rw [mult_pr]
  have : ∀ r : Q C, (if P r.out then ∑ h, (if pr C h = r then C.mult g h else 0) else 0) =
      ∑ h, if pr C h = r then (if P r.out then C.mult g h else 0) else 0 := by
    intro r
    split_ifs with hr
    · rfl
    · simp
  simp_rw [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  have := hP _ _ (out_E C x)
  by_cases hx : P x
  · rw [if_pos hx, if_pos (this.2 hx)]
  · rw [if_neg hx, if_neg (fun h => hx (this.1 h))]

theorem reduced_q (C : Circuit K n V) (hC : C.WellFormed) : (Cq C).Reduced := by
  refine ⟨(wf_q C hC).input_inj, ?_⟩
  intro q q' _ _ hl hm
  obtain ⟨g, rfl⟩ := pr_surj C q
  obtain ⟨g', rfl⟩ := pr_surj C q'
  rw [pr_eq_iff]
  apply E_pre
  refine ⟨by rw [← label_pr C g, ← label_pr C g', hl], fun P hP => ?_⟩
  rw [csum_eq C hP, csum_eq C hP]
  simp_rw [hm]


/-! ### automorphisms -/

theorem ainv {W : Type} (σ : Equiv.Perm W) (x : W) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

theorem actLabel_inv (γ : Gamma n) (L : GateLabel K n) : actLabel γ⁻¹ (actLabel γ L) = L := by
  cases L <;> simp [actLabel]

theorem ext_inv (C : Circuit K n V) {γ : Gamma n} {σ : Equiv.Perm V} (h : C.IsExtension γ σ) :
    C.IsExtension γ⁻¹ σ⁻¹ := by
  refine ⟨fun g k => ?_, fun g => ?_⟩
  · have := h.1 (σ⁻¹ g) (σ⁻¹ k)
    rw [ainv, ainv] at this
    exact this.symm
  · have := h.2 (σ⁻¹ g)
    rw [ainv] at this
    rw [this, actLabel_inv]

theorem csum_perm (C : Circuit K n V) {γ : Gamma n} {σ : Equiv.Perm V} (h : C.IsExtension γ σ)
    (x : V) (P : V → Prop) : csum C x P = csum C (σ⁻¹ x) (fun z => P (σ z)) := by
  unfold csum
  rw [← Equiv.sum_comp σ (fun z => if P z then C.mult x z else 0)]
  apply Finset.sum_congr rfl
  intro w _
  have := h.1 (σ⁻¹ x) w
  rw [ainv] at this
  simp only [this]

theorem E_map (C : Circuit K n V) {γ : Gamma n} {σ : Equiv.Perm V} (h : C.IsExtension γ σ)
    {a b : V} (hab : E C a b) : E C (σ a) (σ b) := by
  refine E_coind C (F := fun x y => E C (σ⁻¹ x) (σ⁻¹ y)) ?_ (σ a) (σ b) (by simpa using hab)
  intro x y hxy
  obtain ⟨hl, hs⟩ := E_post C _ _ hxy
  refine ⟨?_, fun P hP => ?_⟩
  · have h1 := h.2 (σ⁻¹ x)
    have h2 := h.2 (σ⁻¹ y)
    rw [ainv] at h1 h2
    rw [h1, h2, hl]
  · have hP' : Cl (E C) (fun z => P (σ z)) := fun u v huv => hP (σ u) (σ v) (by simpa using huv)
    rw [csum_perm C h x P, csum_perm C h y P]
    exact hs _ hP'

theorem E_map_iff (C : Circuit K n V) {γ : Gamma n} {σ : Equiv.Perm V} (h : C.IsExtension γ σ)
    (a b : V) : E C a b ↔ E C (σ a) (σ b) :=
  ⟨E_map C h, fun hab => by simpa using E_map C (ext_inv C h) hab⟩

noncomputable def descend (C : Circuit K n V) {γ : Gamma n} {σ : Equiv.Perm V}
    (h : C.IsExtension γ σ) : Equiv.Perm (Q C) :=
  Quotient.congr σ (E_map_iff C h)

theorem descend_pr (C : Circuit K n V) {γ : Gamma n} {σ : Equiv.Perm V}
    (h : C.IsExtension γ σ) (g : V) : descend C h (pr C g) = pr C (σ g) := rfl

theorem descend_ext (C : Circuit K n V) {γ : Gamma n} {σ : Equiv.Perm V}
    (h : C.IsExtension γ σ) : (Cq C).IsExtension γ (descend C h) := by
  refine ⟨fun q r => ?_, fun q => ?_⟩
  · obtain ⟨g, rfl⟩ := pr_surj C q
    obtain ⟨k, rfl⟩ := pr_surj C r
    rw [descend_pr, descend_pr, mult_pr, mult_pr]
    rw [← Equiv.sum_comp σ (fun x => if pr C x = pr C (σ k) then C.mult (σ g) x else 0)]
    apply Finset.sum_congr rfl
    intro w _
    have e1 : pr C (σ w) = pr C (σ k) ↔ pr C w = pr C k := by
      rw [pr_eq_iff, pr_eq_iff]
      exact (E_map_iff C h w k).symm
    simp only [e1, h.1]
  · obtain ⟨g, rfl⟩ := pr_surj C q
    rw [descend_pr, label_pr, label_pr, h.2]

theorem symm_q (C : Circuit K n V) (hsym : C.MatrixSymmetric) : (Cq C).MatrixSymmetric := by
  intro γ
  obtain ⟨σ, hσ⟩ := hsym γ
  exact ⟨descend C hσ, descend_ext C hσ⟩

theorem ext_unique {W : Type} [Fintype W] (D : Circuit K n W)
    (hac : ∀ g, ¬ Relation.TransGen D.Wire g g) (hred : D.Reduced) {γ : Gamma n}
    {σ1 σ2 : Equiv.Perm W} (h1 : D.IsExtension γ σ1) (h2 : D.IsExtension γ σ2) : σ1 = σ2 := by
  suffices H : ∀ N, ∀ q, lvl D q = N → σ1 q = σ2 q by
    ext q; exact H _ q rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro q hq
    have hch : ∀ k, D.Wire k q → σ1 k = σ2 k := fun k hw =>
      ih _ (hq ▸ lvl_lt D hac (.single hw)) k rfl
    have hlab : D.label (σ1 q) = D.label (σ2 q) := by rw [h1.2, h2.2]
    have hmult : ∀ y, D.mult (σ1 q) y = D.mult (σ2 q) y := by
      intro y
      have e1 : D.mult (σ1 q) y = D.mult q (σ1⁻¹ y) := by
        have := h1.1 q (σ1⁻¹ y)
        rw [ainv] at this
        exact this
      have e2 : D.mult (σ2 q) y = D.mult q (σ2⁻¹ y) := by
        have := h2.1 q (σ2⁻¹ y)
        rw [ainv] at this
        exact this
      rw [e1, e2]
      by_cases ha : 0 < D.mult q (σ1⁻¹ y)
      · have := hch _ ha
        rw [ainv] at this
        have : σ2⁻¹ y = σ1⁻¹ y := Equiv.Perm.inv_eq_iff_eq.mpr this
        rw [this]
      · by_cases hb : 0 < D.mult q (σ2⁻¹ y)
        · have := hch _ hb
          rw [ainv] at this
          have : σ1⁻¹ y = σ2⁻¹ y := Equiv.Perm.inv_eq_iff_eq.mpr this.symm
          rw [this]
        · omega
    have hin : D.IsInput (σ1 q) ↔ D.IsInput (σ2 q) := by
      unfold Circuit.IsInput
      rw [hlab]
    by_cases hi : D.IsInput (σ1 q)
    · exact hred.1 _ _ hi (hin.1 hi) hlab
    · exact hred.2 _ _ hi (fun h => hi (hin.2 h)) hlab hmult

/-! ### values -/

theorem evalStep_congr {W : Type} [Fintype W] (D : Circuit K n W)
    (f f' : W → MvPolynomial (Fin n × Fin n) K) (g : W) (hff : ∀ h, D.Wire h g → f h = f' h) :
    D.evalStep f g = D.evalStep f' g := by
  unfold Circuit.evalStep
  split
  · rfl
  · rfl
  · apply Finset.sum_congr rfl
    intro h _
    by_cases hw : D.Wire h g
    · rw [hff h hw]
    · have : D.mult g h = 0 := Nat.eq_zero_of_not_pos hw
      simp [this]
  · apply Finset.prod_congr rfl
    intro h _
    by_cases hw : D.Wire h g
    · rw [hff h hw]
    · have : D.mult g h = 0 := Nat.eq_zero_of_not_pos hw
      simp [this]

theorem stab_value {W : Type} [Fintype W] (D : Circuit K n W) (ℓ : W → ℕ)
    (hℓ : ∀ h g, D.Wire h g → ℓ h < ℓ g) :
    ∀ N g, ℓ g ≤ N → ∀ k k', N ≤ k → N ≤ k' → D.valueAux k g = D.valueAux k' g := by
  intro N
  induction N with
  | zero =>
    intro g hg k k' _ _
    have hnc : ∀ h, D.Wire h g → False := fun h hw => by have := hℓ h g hw; omega
    cases k <;> cases k' <;> simp only [Circuit.valueAux] <;>
      exact evalStep_congr D _ _ g (fun h hw => (hnc h hw).elim)
  | succ N ih =>
    intro g hg k k' hk hk'
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', k' = j' + 1 := ⟨k' - 1, by omega⟩
    simp only [Circuit.valueAux]
    apply evalStep_congr
    intro h hw
    have := hℓ h g hw
    exact ih h (by omega) j j' (by omega) (by omega)

theorem evalStep_pr (C : Circuit K n V) (f : V → MvPolynomial (Fin n × Fin n) K)
    (f' : Q C → MvPolynomial (Fin n × Fin n) K) (hf : ∀ h, f' (pr C h) = f h) (g : V) :
    (Cq C).evalStep f' (pr C g) = C.evalStep f g := by
  unfold Circuit.evalStep
  rw [label_pr]
  split
  · rfl
  · rfl
  · simp_rw [mult_pr, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_ite_eq]
    simp [hf]
  · simp_rw [mult_pr, ← Finset.prod_pow_eq_pow_sum, pow_ite, pow_zero]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro x _
    rw [Finset.prod_ite_eq]
    simp [hf]

theorem valueAux_pr (C : Circuit K n V) :
    ∀ k g, (Cq C).valueAux k (pr C g) = C.valueAux k g := by
  intro k
  induction k with
  | zero => intro g; exact evalStep_pr C _ _ (fun _ => rfl) g
  | succ k ih => intro g; exact evalStep_pr C _ _ ih g

theorem card_q_le (C : Circuit K n V) : Fintype.card (Q C) ≤ Fintype.card V :=
  Fintype.card_le_of_surjective (pr C) (fun q => pr_surj C q)

theorem value_q (C : Circuit K n V) (hC : C.WellFormed) :
    (Cq C).value (Cq C).out = C.value C.out := by
  unfold Circuit.value
  show (Cq C).valueAux (Fintype.card (Q C)) (pr C C.out) = _
  rw [valueAux_pr]
  apply stab_value C (fun g => lvl (Cq C) (pr C g))
    (fun h g hw => lvl_lt _ (acyclic_q C hC) (.single (wire_pr C hw)))
    (lvl (Cq C) (pr C C.out)) C.out le_rfl
  · exact (lvl_lt_card _ (acyclic_q C hC) _).le
  · exact (lvl_lt_card _ (acyclic_q C hC) _).le.trans (card_q_le C)

/-! ### depth -/

theorem stab_depth {W : Type} [Fintype W] (D : Circuit K n W) (ℓ : W → ℕ)
    (hℓ : ∀ h g, D.Wire h g → ℓ h < ℓ g) :
    ∀ N g, ℓ g ≤ N → ∀ k k', N ≤ k → N ≤ k' →
      D.inputDepthAux k g = D.inputDepthAux k' g := by
  have base : ∀ g, (∀ h, ¬ D.Wire h g) → ∀ k, D.inputDepthAux k g = D.inputDepthAux 0 g := by
    intro g hnc k
    cases k with
    | zero => rfl
    | succ k =>
      simp only [Circuit.inputDepthAux, hnc, if_false, Finset.sup_bot]
  intro N
  induction N with
  | zero =>
    intro g hg k k' _ _
    have hnc : ∀ h, ¬ D.Wire h g := fun h hw => by have := hℓ h g hw; omega
    rw [base g hnc k, base g hnc k']
  | succ N ih =>
    intro g hg k k' hk hk'
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', k' = j' + 1 := ⟨k' - 1, by omega⟩
    simp only [Circuit.inputDepthAux]
    by_cases hi : D.IsInput g
    · simp [hi]
    · simp only [hi, if_false]
      apply Finset.sup_congr rfl
      intro h _
      split_ifs with hw
      · have := hℓ h g hw
        rw [ih h (by omega) j j' (by omega) (by omega)]
      · rfl

theorem iDA_pr (C : Circuit K n V) :
    ∀ k g, (Cq C).inputDepthAux k (pr C g) = C.inputDepthAux k g := by
  intro k
  induction k with
  | zero => intro g; simp only [Circuit.inputDepthAux, isInput_pr]
  | succ k ih =>
    intro g
    simp only [Circuit.inputDepthAux, isInput_pr]
    by_cases hi : C.IsInput g
    · simp [hi]
    · simp only [hi, if_false]
      apply le_antisymm
      · apply Finset.sup_le
        intro r _
        split_ifs with hw
        · obtain ⟨h, rfl, hw'⟩ := wire_lift C hw
          rw [ih h]
          exact Finset.le_sup_of_le (Finset.mem_univ h) (le_of_eq (if_pos hw').symm)
        · exact bot_le
      · apply Finset.sup_le
        intro h _
        split_ifs with hw
        · refine Finset.le_sup_of_le (Finset.mem_univ (pr C h)) (le_of_eq ?_)
          rw [if_pos (wire_pr C hw), ih h]
        · exact bot_le

theorem depth_q (C : Circuit K n V) (hC : C.WellFormed) : (Cq C).depth = C.depth := by
  unfold Circuit.depth
  show ((Cq C).inputDepthAux (Fintype.card (Q C)) (pr C C.out)).unbotD 0 = _
  rw [iDA_pr]
  congr 1
  apply stab_depth C (fun g => lvl (Cq C) (pr C g))
    (fun h g hw => lvl_lt _ (acyclic_q C hC) (.single (wire_pr C hw)))
    (lvl (Cq C) (pr C C.out)) C.out le_rfl
  · exact (lvl_lt_card _ (acyclic_q C hC) _).le
  · exact (lvl_lt_card _ (acyclic_q C hC) _).le.trans (card_q_le C)

/-! ### size -/

theorem size_q (C : Circuit K n V) : (Cq C).size ≤ C.size := by
  unfold Circuit.size
  have h1 := card_q_le C
  have h2 : ∀ q : Q C, ∑ r, (Cq C).mult q r = ∑ h, C.mult q.out h := by
    intro q
    show ∑ r, (∑ h, if pr C h = r then C.mult q.out h else 0) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_ite_eq]
    simp
  have h3 : ∑ q : Q C, ∑ h, C.mult q.out h ≤ ∑ g, ∑ h, C.mult g h := by
    rw [← Finset.sum_image (f := fun g => ∑ h, C.mult g h) (s := Finset.univ) (g := Quotient.out)
      (fun a _ b _ hab => by rw [← pr_out C a, ← pr_out C b]; exact congrArg (pr C) hab)]
    apply Finset.sum_le_sum_of_subset
    exact Finset.subset_univ _
  simp_rw [h2]
  omega

/-! ### orbits -/

theorem maxOrb_q (C : Circuit K n V) (hC : C.WellFormed) (hsym : C.MatrixSymmetric) :
    (Cq C).maxOrb ≤ C.maxOrb := by
  unfold Circuit.maxOrb
  apply Finset.sup_le
  intro q _
  have hsub : (Cq C).orbit q ⊆ (C.orbit q.out).image (pr C) := by
    intro q'' hq''
    simp only [Circuit.orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hq''
    obtain ⟨γ, σ', hext, rfl⟩ := hq''
    obtain ⟨σ, hσ⟩ := hsym γ
    have := ext_unique (Cq C) (acyclic_q C hC) (reduced_q C hC) hext (descend_ext C hσ)
    subst this
    rw [Finset.mem_image]
    refine ⟨σ q.out, ?_, ?_⟩
    · simp only [Circuit.orbit, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨γ, σ, hσ, rfl⟩
    · conv_rhs => rw [← pr_out C q]
      rfl
  calc ((Cq C).orbit q).card ≤ ((C.orbit q.out).image (pr C)).card := Finset.card_le_card hsub
    _ ≤ (C.orbit q.out).card := Finset.card_image_le
    _ ≤ Finset.univ.sup fun g => (C.orbit g).card :=
      Finset.le_sup (f := fun g => (C.orbit g).card) (Finset.mem_univ _)

end P2M_17aecf6f

theorem solution {K : Type} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    {V : Type} [Fintype V] (C : Circuit K n V) (hC : C.WellFormed) (hsym : C.MatrixSymmetric) :
    ∃ (V' : Type) (_ : Fintype V') (C' : Circuit K n V'),
      C'.WellFormed ∧ C'.MatrixSymmetric ∧ C'.Reduced ∧
      C'.value C'.out = C.value C.out ∧
      C'.size ≤ C.size ∧ C'.depth ≤ C.depth ∧ C'.maxOrb ≤ C.maxOrb :=
  ⟨P2M_17aecf6f.Q C, inferInstance, P2M_17aecf6f.Cq C, P2M_17aecf6f.wf_q C hC,
    P2M_17aecf6f.symm_q C hsym, P2M_17aecf6f.reduced_q C hC, P2M_17aecf6f.value_q C hC,
    P2M_17aecf6f.size_q C, (P2M_17aecf6f.depth_q C hC).le, P2M_17aecf6f.maxOrb_q C hC hsym⟩
