-- Prove2me | solution 1 for MeloHernandez2026.perp_left_ideal
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:56:47.083206+00:00
-- url     : https://prove2.me/submissions/15ed5185-a20c-4e19-a118-c20caf5dfa1d

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
set_option autoImplicit false

set_option autoImplicit false

namespace MeloHernandez2026

open MonoidAlgebra

/-- Lemma 1(2). -/
theorem lcd1_idem {A : Type*} [Ring A] (e : A) (he : e * e = e) :
    IsDirectSum (leftMul e) (leftMul (1 - e)) := by
  refine ⟨fun x => ⟨x * e, ⟨x, rfl⟩, x * (1 - e), ⟨x, rfl⟩, by noncomm_ring⟩, ?_⟩
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  simp only at hb ⊢
  have h1 : a * e = a * e * e := by rw [mul_assoc, he]
  rw [h1, ← hb, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero]

/-- Lemma 1(1). -/
theorem lcd1_split {A : Type*} [Ring A] (A₁ A₂ : Submodule A A)
    (h : IsDirectSum (A₁ : Set A) (A₂ : Set A)) :
    ∃ e : A, e * e = e ∧ (A₁ : Set A) = leftMul e ∧ (A₂ : Set A) = leftMul (1 - e) := by
  obtain ⟨u, hu, v, hv, h1⟩ := h.1 1
  have hv' : v = 1 - u := by rw [h1]; abel
  -- every x ∈ A₁ satisfies x * v = 0, every y ∈ A₂ satisfies y * u = 0
  have k1 : ∀ x ∈ A₁, x * v = 0 := by
    intro x hx
    apply h.2
    · have : x * v = x - x * u := by rw [hv']; noncomm_ring
      rw [this]
      exact A₁.sub_mem hx (by simpa [smul_eq_mul] using A₁.smul_mem x hu)
    · simpa [smul_eq_mul] using A₂.smul_mem x hv
  have k2 : ∀ y ∈ A₂, y * u = 0 := by
    intro y hy
    apply h.2
    · simpa [smul_eq_mul] using A₁.smul_mem y hu
    · have : y * u = y - y * v := by rw [hv']; noncomm_ring
      rw [this]
      exact A₂.sub_mem hy (by simpa [smul_eq_mul] using A₂.smul_mem y hv)
  refine ⟨u, ?_, ?_, ?_⟩
  · have := k1 u hu
    rw [hv', mul_sub, mul_one, sub_eq_zero] at this
    exact this.symm
  · ext x
    constructor
    · intro hx
      refine ⟨x, ?_⟩
      have := k1 x hx
      rw [hv', mul_sub, mul_one, sub_eq_zero] at this
      exact this.symm
    · rintro ⟨a, rfl⟩
      simpa [smul_eq_mul] using A₁.smul_mem a hu
  · rw [← hv']
    ext y
    constructor
    · intro hy
      refine ⟨y, ?_⟩
      have := k2 y hy
      have e2 : y * v = y - y * u := by rw [hv']; noncomm_ring
      show y * v = y
      rw [e2, this, sub_zero]
    · rintro ⟨a, rfl⟩
      simpa [smul_eq_mul] using A₂.smul_mem a hv

section IIPA

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Section 2: the dual of a left ideal is a left ideal. -/
theorem perp_left_ideal_arch (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) (I : Submodule A A) :
    (0 : A) ∈ perp B (I : Set A) ∧
    (∀ x ∈ perp B (I : Set A), ∀ y ∈ perp B (I : Set A), x - y ∈ perp B (I : Set A)) ∧
    ∀ x ∈ perp B (I : Set A), ∀ a : A, a * x ∈ perp B (I : Set A) := by
  refine ⟨fun b _ => by simp, fun x hx y hy b hb => ?_, fun x hx a b hb => ?_⟩
  · rw [LinearMap.map_sub₂, hx b hb, hy b hb, sub_zero]
  · rw [(hB.2.2 a x b).2]
    exact hx _ (by simpa [smul_eq_mul] using I.smul_mem (s a) hb)

lemma perp_smul_mem (B : LinearMap.BilinForm R A) (I : Set A) (r : R) (w : A)
    (hw : w ∈ perp B I) : r • w ∈ perp B I := by
  intro b hb
  rw [LinearMap.map_smul₂, hw b hb, smul_zero]

/-- Remark 1. -/
theorem perp_leftMul (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) (e : A) (he : e * e = e) (hse : s e = e) :
    perp B (leftMul e) = leftMul (1 - e) := by
  obtain ⟨_, ⟨hsymm, hnd⟩, hc⟩ := hB
  ext x
  constructor
  · intro hx
    have hxe : x * e = 0 := by
      apply hnd
      intro a
      rw [hsymm, ← hse, ← (hc a e x).1]
      rw [hsymm]
      exact hx (a * e) ⟨a, rfl⟩
    exact ⟨x, by show x * (1 - e) = x; rw [mul_sub, mul_one, hxe, sub_zero]⟩
  · rintro ⟨c, rfl⟩ b ⟨a, rfl⟩
    rw [hsymm, (hc a e _).1, hse, mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero,
      map_zero]

/-- Theorem 1. -/
theorem thm_main (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) (I : Submodule A A) :
    IsDirectSum (I : Set A) (perp B (I : Set A)) ↔
      ∃ e : A, e * e = e ∧ s e = e ∧ (I : Set A) = leftMul e := by
  constructor
  · intro h
    obtain ⟨h0, -, hmul⟩ := perp_left_ideal_arch s B hB I
    let P : Submodule A A :=
      { carrier := perp B (I : Set A)
        add_mem' := fun {x y} hx hy b hb => by
          rw [LinearMap.map_add₂, hx b hb, hy b hb, add_zero]
        zero_mem' := h0
        smul_mem' := fun a x hx => by simpa [smul_eq_mul] using hmul x hx a }
    obtain ⟨e, he, hI, hP⟩ := lcd1_split I P h
    refine ⟨e, he, ?_, hI⟩
    obtain ⟨hinv, ⟨hsymm, hnd⟩, hc⟩ := hB
    have h1e : (1 - e) ∈ perp B (I : Set A) := by
      change (1 - e) ∈ (P : Set A)
      rw [hP]; exact ⟨1, one_mul _⟩
    have hz : (1 - e) * s e = 0 := by
      apply hnd
      intro a
      rw [hsymm, ← (hc a e (1 - e)).1, hsymm]
      exact h1e _ (by rw [hI]; exact ⟨a, rfl⟩)
    have hse : s e = e * s e := by
      rw [sub_mul, one_mul, sub_eq_zero] at hz; exact hz
    have h2 : s (s e) = s (e * s e) := congrArg s hse
    rw [hinv.invol, hinv.map_mul, hinv.invol] at h2
    exact (h2.trans hse.symm).symm
  · rintro ⟨e, he, hse, hI⟩
    rw [hI, perp_leftMul s B hB e he hse]
    exact lcd1_idem e he

end IIPA


section Comm

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Example 3. -/
theorem ex_comm (B : LinearMap.BilinForm R A) (hB : IsInnerProductAlgebra B) :
    IsIIPA (fun x : A => x) B :=
  ⟨⟨fun _ _ => rfl, fun a b => mul_comm a b, fun _ _ => rfl, fun _ => rfl⟩, hB.1, hB.2⟩

/-- Corollary 1. -/
theorem cor_comm (B : LinearMap.BilinForm R A) (hB : IsInnerProductAlgebra B) (I : Submodule A A) :
    IsDirectSum (I : Set A) (perp B (I : Set A)) ↔
      ∃ e : A, e * e = e ∧ (I : Set A) = leftMul e := by
  rw [thm_main (fun x : A => x) B (ex_comm B hB) I]
  exact ⟨fun ⟨e, he, _, hI⟩ => ⟨e, he, hI⟩, fun ⟨e, he, hI⟩ => ⟨e, he, rfl, hI⟩⟩

/-- Lemma 2. -/
theorem inner_i (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) :
    ∃ Bi : LinearMap.BilinForm R A, (∀ x y : A, Bi x y = B x (s y)) ∧ IsInnerProductAlgebra Bi := by
  obtain ⟨hinv, ⟨hsymm, hnd⟩, hc⟩ := hB
  let sL : A →ₗ[R] A := { toFun := s, map_add' := hinv.map_add, map_smul' := hinv.map_smul }
  -- `B x c = B 1 (c * s x)`
  have key : ∀ x c : A, B x c = B 1 (c * s x) := fun x c => by
    rw [← (hc 1 x c).1, one_mul]
  refine ⟨B.compl₂ sL, fun x y => rfl, ⟨fun x y => ?_, fun x hx => ?_⟩, fun a b c => ⟨?_, ?_⟩⟩
  · change B x (s y) = B y (s x)
    rw [key, key y, ← hinv.map_mul, ← hinv.map_mul, mul_comm]
  · apply hnd
    intro a
    have := hx (s a)
    change B x (s (s a)) = 0 at this
    rwa [hinv.invol] at this
  · change B (a * b) (s c) = B a (s (c * b))
    rw [(hc a b (s c)).1, hinv.map_mul, mul_comm]
  · change B (a * b) (s c) = B b (s (a * c))
    rw [(hc a b (s c)).2, hinv.map_mul, mul_comm]

end Comm

section Families

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

lemma inv_sum {s : A → A} (hs : IsInvolution R s) {ι : Type*} (J : Finset ι) (f : ι → A) :
    s (∑ j ∈ J, f j) = ∑ j ∈ J, s (f j) := by
  classical
  have h0 : s 0 = 0 := by
    have := hs.map_add 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  induction J using Finset.induction_on with
  | empty => simpa using h0
  | insert i J hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hs.map_add, ih]

/-- Propositions 3 and 6 (abstract form). -/
theorem prop_sum_LCD (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) {ι : Type*} [Fintype ι] (e : ι → A)
    (hidem : ∀ i, e i * e i = e i) (hsa : ∀ i, s (e i) = e i)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (J : Finset ι) :
    IsDirectSum {x : A | ∃ y : ι → A, x = ∑ j ∈ J, y j * e j}
      (perp B {x : A | ∃ y : ι → A, x = ∑ j ∈ J, y j * e j}) := by
  classical
  set E := ∑ j ∈ J, e j with hE
  have hjE : ∀ j ∈ J, e j * E = e j := by
    intro j hj
    rw [hE, Finset.mul_sum, Finset.sum_eq_single j]
    · exact hidem j
    · intro i _ hij; exact horth j i (Ne.symm hij)
    · intro h; exact absurd hj h
  have hEE : E * E = E := by
    conv_lhs => rw [hE]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hjE
  have hsE : s E = E := by rw [hE, inv_sum hB.1, Finset.sum_congr rfl (fun j _ => hsa j)]
  have hC : {x : A | ∃ y : ι → A, x = ∑ j ∈ J, y j * e j} = leftMul E := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨∑ j ∈ J, y j * e j, ?_⟩
      simp only
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j hj => by rw [mul_assoc, hjE j hj])
    · rintro ⟨a, rfl⟩
      exact ⟨fun _ => a, by simp only; rw [hE, Finset.mul_sum]⟩
  rw [hC, perp_leftMul s B hB E hEE hsE]
  exact lcd1_idem E hEE

/-- Proposition 7 (abstract form). -/
theorem prop_not_LCD (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) {ι : Type*} [Fintype ι] (e : ι → A)
    (hidem : ∀ i, e i * e i = e i) (hsa : ∀ i, s (e i) = e i)
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (a : R) (t : ℕ) (ha : a ^ t = 0) (k : ι → ℕ)
    (l : ι) (hk0 : 0 < k l) (hkt : k l < t) (hne : ∀ j < t, a ^ j • e l ≠ 0) :
    ¬ IsDirectSum {x : A | ∃ y : ι → A, x = ∑ i, y i * (a ^ k i • e i)}
      (perp B {x : A | ∃ y : ι → A, x = ∑ i, y i * (a ^ k i • e i)}) := by
  classical
  have _h := hidem
  intro hDS
  obtain ⟨hinv, ⟨hsymm, _⟩, hc⟩ := hB
  set C := {x : A | ∃ y : ι → A, x = ∑ i, y i * (a ^ k i • e i)} with hCdef
  set w : A := a ^ (t - k l) • e l with hw
  -- `w ∈ C^⊥`
  have hwperp : w ∈ perp B C := by
    rintro b ⟨y, rfl⟩
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [hsymm, (hc (y i) _ w).1, hinv.map_smul, hsa i, smul_mul_smul_comm]
    by_cases hil : l = i
    · subst hil
      rw [← pow_add, Nat.sub_add_cancel hkt.le, ha, zero_smul, map_zero]
    · rw [horth l i hil, smul_zero, map_zero]
  -- the generator `y_l * (a^{k_l} e_l)` lies in `C`
  have hgen : ∀ c : A, c * (a ^ k l • e l) ∈ C := by
    intro c
    refine ⟨fun i => if i = l then c else 0, ?_⟩
    rw [Finset.sum_eq_single l]
    · simp
    · intro i _ hil; simp [hil]
    · intro h; exact absurd (Finset.mem_univ l) h
  by_cases hcase : k l < t - k l
  · -- `w = a^{t - 2k} • (a^k e_l) ∈ C`
    have hwC : w ∈ C := by
      have := hgen (a ^ (t - k l - k l) • 1)
      rwa [smul_mul_assoc, one_mul, smul_smul, ← pow_add, Nat.sub_add_cancel hcase.le] at this
    exact hne (t - k l) (by omega) (hDS.2 w hwC hwperp)
  · -- `a^k e_l = a^{2k - t} • w ∈ C^⊥`
    push Not at hcase
    have hvperp : a ^ k l • e l ∈ perp B C := by
      have := perp_smul_mem B C (a ^ (k l - (t - k l))) w hwperp
      rwa [hw, smul_smul, ← pow_add, Nat.sub_add_cancel hcase] at this
    have hvC : a ^ k l • e l ∈ C := by simpa using hgen 1
    exact hne (k l) hkt (hDS.2 _ hvC hvperp)

end Families

section GroupAlg

variable {R G : Type*} [CommRing R] [Group G] [Fintype G]

lemma coeff_mul_fin (x y : MonoidAlgebra R G) (g : G) :
    (x * y).coeff g = ∑ h : G, x.coeff h * y.coeff (h⁻¹ * g) := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype]
  intro h; simp

omit [Fintype G] in
lemma gStar_coeff (x : MonoidAlgebra R G) (g : G) : (gStar x).coeff g = x.coeff g⁻¹ := by
  simp [gStar, Finsupp.equivMapDomain_apply]

omit [Group G] in
lemma gInner_apply (x y : MonoidAlgebra R G) :
    gInner R G x y = ∑ g : G, x.coeff g * y.coeff g := rfl

omit [Group G] [Fintype G] in
lemma ext_coeff {x y : MonoidAlgebra R G} (h : ∀ g, x.coeff g = y.coeff g) : x = y := by
  cases x; cases y; congr 1; ext g; exact h g

variable (R G) in
/-- Example 2. -/
theorem ex_group : IsIIPA (gStar : MonoidAlgebra R G → MonoidAlgebra R G) (gInner R G) := by
  classical
  refine ⟨⟨fun a b => ?_, fun a b => ?_, fun r a => ?_, fun a => ?_⟩, ⟨fun x y => ?_, fun x hx => ?_⟩,
    fun a b c => ⟨?_, ?_⟩⟩
  · exact ext_coeff fun g => by simp [gStar_coeff, coeff_add]
  · refine ext_coeff fun g => ?_
    rw [gStar_coeff, coeff_mul_fin, coeff_mul_fin]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
    simp only [Equiv.coe_mulLeft, gStar_coeff, mul_inv_rev, inv_inv, inv_mul_cancel_right]
    ring
  · exact ext_coeff fun g => by simp [gStar_coeff]
  · exact ext_coeff fun g => by simp [gStar_coeff]
  · simp only [gInner_apply]
    exact Fintype.sum_congr _ _ fun g => mul_comm _ _
  · refine ext_coeff fun g => ?_
    have := hx (single g 1)
    simp only [gInner_apply, coeff_single, Finsupp.single_apply] at this
    simpa using this
  · simp only [gInner_apply, coeff_mul_fin, gStar_coeff, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun h => Fintype.sum_congr _ _ fun k => ?_
    simp only [mul_inv_rev, inv_inv]
    ring
  · simp only [gInner_apply, coeff_mul_fin, gStar_coeff, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have step : ∀ h : G, ∑ g : G, a.coeff h * b.coeff (h⁻¹ * g) * c.coeff g =
        ∑ m : G, a.coeff h * b.coeff m * c.coeff (h * m) := fun h =>
      Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g => by simp
    rw [Fintype.sum_congr _ _ step, Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun m => Fintype.sum_equiv (Equiv.inv G) _ _ fun h => ?_
    simp only [Equiv.inv_apply, inv_inv]
    ring

/-- Theorem 2. -/
theorem thm_LCD (C : Submodule (MonoidAlgebra R G) (MonoidAlgebra R G)) :
    IsDirectSum (C : Set (MonoidAlgebra R G)) (perp (gInner R G) (C : Set (MonoidAlgebra R G))) ↔
      ∃ e : MonoidAlgebra R G, e * e = e ∧ gStar e = e ∧ (C : Set (MonoidAlgebra R G)) = leftMul e :=
  thm_main gStar (gInner R G) (ex_group R G) C

lemma hat_coeff (H : Subgroup G) [DecidablePred (· ∈ H)] (u : R) (g : G) :
    (hat H u).coeff g = if g ∈ H then u else 0 := by
  classical
  simp [hat, coeff_sum, coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']

/-- Section 3.1: `Ĥ` is a self-adjoint idempotent. -/
theorem hat_selfadj_idem
    (H : Subgroup G) [DecidablePred (· ∈ H)] (u : R) (hu : u * (Nat.card H : R) = 1) :
    hat H u * hat H u = hat H u ∧ gStar (hat H u) = hat H u := by
  classical
  have hcard : (Finset.univ.filter (· ∈ H)).card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨ext_coeff fun g => ?_, ext_coeff fun g => ?_⟩
  · rw [coeff_mul_fin, hat_coeff]
    simp only [hat_coeff]
    by_cases hg : g ∈ H
    · rw [if_pos hg]
      have : ∀ h : G, (if h ∈ H then u else 0) * (if h⁻¹ * g ∈ H then u else 0) =
          if h ∈ H then u * u else 0 := by
        intro h
        by_cases hh : h ∈ H
        · rw [if_pos hh, if_pos (H.mul_mem (H.inv_mem hh) hg), if_pos hh]
        · rw [if_neg hh, if_neg hh, zero_mul]
      rw [Fintype.sum_congr _ _ this, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul,
        ← mul_assoc, mul_comm (Nat.card H : R), mul_assoc, mul_comm (Nat.card H : R), hu, mul_one]
    · rw [if_neg hg]
      apply Finset.sum_eq_zero
      intro h _
      by_cases hh : h ∈ H
      · have : h⁻¹ * g ∉ H := fun hm => hg (by simpa using H.mul_mem hh hm)
        rw [if_neg this, mul_zero]
      · rw [if_neg hh, zero_mul]
  · rw [gStar_coeff, hat_coeff, hat_coeff]
    simp [inv_mem_iff]

end GroupAlg

section CommGroupAlg

variable {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]

lemma idem_coeff_one (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x) :
    x.coeff 1 = x.coeff 1 * x.coeff 1 +
      ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g * x.coeff g⁻¹ := by
  conv_lhs => rw [← hx, coeff_mul_fin]
  rw [Finset.sum_filter, show x.coeff 1 * x.coeff 1 =
    ∑ a : G, if a = 1 then x.coeff a * x.coeff a⁻¹ else 0 by simp, ← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun g => ?_
  simp only [mul_one]
  by_cases h1 : g = 1
  · subst h1; simp
  · by_cases hH : g ∈ H
    · simp [h1, hH]
    · simp [h1, hH, hsupp g hH]

/-- Corollary 2. -/
theorem cor_identity (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x) :
    (1 - x.coeff 1) * x.coeff 1 =
      ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g * x.coeff g⁻¹ := by
  have := idem_coeff_one H x hsupp hx
  linear_combination this

/-- Corollary 3(1). -/
theorem cor_const (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x) (α : R) (hα : IsUnit α)
    (hconst : ∀ g ∈ H, x.coeff g = α) :
    IsUnit ((Nat.card H : ℕ) : R) ∧ α * (Nat.card H : R) = 1 := by
  classical
  have hid := cor_identity H x hsupp hx
  rw [hconst 1 H.one_mem] at hid
  have hsum : ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g * x.coeff g⁻¹ =
      ((Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1)).card : R) * (α * α) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun g hg => ?_
    simp only [Finset.mem_filter] at hg
    rw [hconst g hg.2.1, hconst _ (H.inv_mem hg.2.1)]
  have hcard : ((Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1)).card : R) + 1 = (Nat.card H : R) := by
    have e1 : Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1) = (Finset.univ.filter (· ∈ H)).erase 1 := by
      ext g; simp [and_comm]
    have e2 : (Finset.univ.filter (· ∈ H)).card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hmem : (1 : G) ∈ Finset.univ.filter (· ∈ H) := by simp [H.one_mem]
    rw [e1, ← e2, ← Finset.card_erase_add_one hmem, Nat.cast_add, Nat.cast_one]
  rw [hsum] at hid
  have key : α * (Nat.card H : R) = 1 := by
    obtain ⟨v, rfl⟩ := hα
    have h2 : ((v : R) * (Nat.card H : R) - 1) * v = 0 := by
      rw [← hcard]; linear_combination -hid
    have := congrArg (· * (↑v⁻¹ : R)) h2
    simpa [mul_assoc, sub_eq_zero] using this
  exact ⟨IsUnit.of_mul_eq_one_right _ key, key⟩

/-- Corollary 3(2). -/
theorem cor_idem_coeff (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x)
    (he : x.coeff 1 * x.coeff 1 = x.coeff 1) :
    ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g * x.coeff g⁻¹ = 0 := by
  rw [← cor_identity H x hsupp hx]
  linear_combination -he

/-- Corollary 3(3). -/
theorem cor_selfadj_coeff (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x) (hs : gStar x = x)
    (hidem : ∀ g ∈ H, x.coeff g * x.coeff g = x.coeff g) :
    ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g = 0 := by
  rw [← cor_idem_coeff H x hsupp hx (hidem 1 H.one_mem)]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp only [Finset.mem_filter] at hg
  have hinv : x.coeff g⁻¹ = x.coeff g := by rw [← gStar_coeff, hs]
  rw [hinv, hidem g hg.2.1]

end CommGroupAlg


section MatrixEx

lemma matInner_apply (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n]
    (S T : Matrix n n R) : matInner R n S T = Matrix.trace (T.transpose * S) := rfl

/-- Example 1. -/
theorem ex_matrix (R : Type*) [CommRing R] (n : Type*) [Fintype n] [DecidableEq n] :
    IsIIPA (fun S : Matrix n n R => S.transpose) (matInner R n) := by
  refine ⟨⟨fun a b => Matrix.transpose_add a b, fun a b => Matrix.transpose_mul a b,
    fun r a => Matrix.transpose_smul r a, fun a => Matrix.transpose_transpose a⟩,
    ⟨fun x y => ?_, fun x hx => ?_⟩, fun a b c => ⟨?_, ?_⟩⟩
  · rw [matInner_apply, matInner_apply, ← Matrix.trace_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · ext i j
    have := hx (Matrix.of fun a b => if a = i ∧ b = j then 1 else 0)
    rw [matInner_apply] at this
    simpa [Matrix.trace, Matrix.mul_apply, ite_and] using this
  · simp only [matInner_apply, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  · simp only [matInner_apply, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

end MatrixEx


section Z7C3

/-- The group `C_3`, written multiplicatively. -/
abbrev M3 := Multiplicative (ZMod 3)

lemma univ_M3 : (Finset.univ : Finset M3) = {1, gC3, gC3 * gC3} := by decide

lemma M3_cases : ∀ m : M3, m = 1 ∨ m = gC3 ∨ m = gC3 * gC3 := by decide

lemma c3_coeff (a b c : ZMod 7) (m : M3) : (c3 a b c).coeff m =
    (if m = 1 then a else 0) + (if m = gC3 then b else 0) + (if m = gC3 * gC3 then c else 0) := by
  simp [c3, coeff_add, coeff_single, Finsupp.single_apply, eq_comm]

lemma c3_mul (a b c a' b' c' : ZMod 7) : c3 a b c * c3 a' b' c' =
    c3 (a * a' + b * c' + c * b') (a * b' + b * a' + c * c') (a * c' + b * b' + c * a') := by
  refine ext_coeff fun m => ?_
  rw [coeff_mul_fin, univ_M3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [c3_coeff]
  rcases M3_cases m with rfl | rfl | rfl <;> simp (config := {decide := true}) <;> ring

lemma c3_inj (a b c a' b' c' : ZMod 7) :
    c3 a b c = c3 a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x.coeff 1) h
    have h2 := congrArg (fun x => x.coeff gC3) h
    have h3 := congrArg (fun x => x.coeff (gC3 * gC3)) h
    simp only [c3_coeff] at h1 h2 h3
    simp (config := {decide := true}) at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma c3_eta (x : MonoidAlgebra (ZMod 7) M3) :
    x = c3 (x.coeff 1) (x.coeff gC3) (x.coeff (gC3 * gC3)) := by
  refine ext_coeff fun m => ?_
  rw [c3_coeff]
  rcases M3_cases m with rfl | rfl | rfl <;> simp (config := {decide := true})

lemma gStar_c3 (a b c : ZMod 7) : gStar (c3 a b c) = c3 a c b := by
  refine ext_coeff fun m => ?_
  rw [gStar_coeff, c3_coeff, c3_coeff]
  rcases M3_cases m with rfl | rfl | rfl <;> simp (config := {decide := true})

lemma idem_table : ∀ a b c : ZMod 7,
    (a * a + b * c + c * b = a ∧ a * b + b * a + c * c = b ∧ a * c + b * b + c * a = c) ↔
      ((a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 3 ∧ b = 1 ∧ c = 4) ∨
        (a = 3 ∧ b = 2 ∧ c = 2) ∨ (a = 3 ∧ b = 4 ∧ c = 1) ∨ (a = 5 ∧ b = 6 ∧ c = 3) ∨
        (a = 5 ∧ b = 5 ∧ c = 5) ∨ (a = 5 ∧ b = 3 ∧ c = 6)) := by
  decide

lemma sa_table : ∀ a b c : ZMod 7,
    ((a * a + b * c + c * b = a ∧ a * b + b * a + c * c = b ∧ a * c + b * b + c * a = c) ∧
      (True ∧ c = b ∧ b = c)) ↔
      ((a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 3 ∧ b = 2 ∧ c = 2) ∨
        (a = 5 ∧ b = 5 ∧ c = 5)) := by
  decide

/-- Example 4: the idempotents of `ℤ₇C₃`. -/
theorem ex_Z7C3_idempotents :
    {x : MonoidAlgebra (ZMod 7) (Multiplicative (ZMod 3)) | x * x = x} =
      {c3 0 0 0, c3 1 0 0, c3 3 1 4, c3 3 2 2, c3 3 4 1, c3 5 6 3, c3 5 5 5, c3 5 3 6} := by
  ext x
  rw [c3_eta x]
  generalize x.coeff 1 = a
  generalize x.coeff gC3 = b
  generalize x.coeff (gC3 * gC3) = c
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, c3_mul, c3_inj]
  exact idem_table a b c

/-- Example 4: the self-adjoint idempotents of `ℤ₇C₃`. -/
theorem ex_Z7C3_selfadjoint :
    {x : MonoidAlgebra (ZMod 7) (Multiplicative (ZMod 3)) | x * x = x ∧ gStar x = x} =
      {c3 0 0 0, c3 1 0 0, c3 3 2 2, c3 5 5 5} := by
  ext x
  rw [c3_eta x]
  generalize x.coeff 1 = a
  generalize x.coeff gC3 = b
  generalize x.coeff (gC3 * gC3) = c
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, c3_mul, c3_inj,
    gStar_c3]
  exact sa_table a b c

end Z7C3

end MeloHernandez2026

open MonoidAlgebra

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open MeloHernandez2026 in
theorem solution {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (s : A → A)
    (B : LinearMap.BilinForm R A) (hB : IsIIPA s B) (I : Submodule A A) :
    (0 : A) ∈ perp B (I : Set A) ∧
    (∀ x ∈ perp B (I : Set A), ∀ y ∈ perp B (I : Set A), x - y ∈ perp B (I : Set A)) ∧
    ∀ x ∈ perp B (I : Set A), ∀ a : A, a * x ∈ perp B (I : Set A) := by
  apply MeloHernandez2026.perp_left_ideal_arch <;> assumption
