-- Prove2me | solution 1 for AdvFTQC.Gadgets.lemma_3_17
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:11:14.441277+00:00
-- url     : https://prove2.me/submissions/07c4451d-d555-4833-81ec-0e323d841006

import Mathlib
import Definitions.hex_5b.hex_cf.Def_AdvFTQC_Gadgets_Qudits

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open scoped BigOperators Matrix

open AdvFTQC.Gadgets

namespace L317

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma exp_mod (a p : ℕ) (hp : p ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((a % p : ℕ) : ℂ) / (p : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ)) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have h3 : a % p + p * (a / p) = a := Nat.mod_add_div a p
  have h4 : (((a % p : ℕ) : ℂ)) + (p : ℂ) * ((a / p : ℕ) : ℂ) = (a : ℂ) := by exact_mod_cast h3
  have h5 : 2 * Real.pi * Complex.I * (a : ℂ) / (p : ℂ) =
      2 * Real.pi * Complex.I * ((a % p : ℕ) : ℂ) / (p : ℂ) +
        ((a / p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← h4]
    field_simp
  rw [h5, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma traceChar_add (x y : F) : traceChar F (x + y) = traceChar F x * traceChar F y := by
  letI := ZMod.algebra F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  unfold traceChar
  rw [map_add, ZMod.val_add, exp_mod _ _ (Fact.out : (ringChar F).Prime).ne_zero,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma traceChar_zero : traceChar F 0 = 1 := by
  unfold traceChar
  simp

lemma traceChar_mul_neg (x : F) : traceChar F x * traceChar F (-x) = 1 := by
  rw [← traceChar_add, add_neg_cancel, traceChar_zero]

lemma norm_traceChar (x : F) : ‖traceChar F x‖ = 1 := by
  letI := ZMod.algebra F (ringChar F)
  unfold traceChar
  set v := (Algebra.trace (ZMod (ringChar F)) F x).val
  have heq : 2 * ↑Real.pi * Complex.I * (v : ℂ) / (ringChar F : ℂ) =
      (((2 * Real.pi * v / ringChar F : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

lemma star_traceChar (x : F) : star (traceChar F x) = traceChar F (-x) := by
  have h1 : traceChar F x * star (traceChar F x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_traceChar]
    simp
  have h2 := traceChar_mul_neg x
  have hne : traceChar F x ≠ 0 := by
    intro h
    have := norm_traceChar x
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma traceChar_nontrivial (c : F) (hc : c ≠ 0) : ∃ t, traceChar F (c * t) ≠ 1 := by
  letI := ZMod.algebra F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  obtain ⟨t, ht⟩ := FiniteField.trace_to_zmod_nondegenerate F hc
  refine ⟨t, ?_⟩
  unfold traceChar
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  set v := (Algebra.trace (ZMod (ringChar F)) F (c * t)).val with hv
  set p := ringChar F
  have hvpos : 0 < v := by
    rw [hv]
    exact Nat.pos_of_ne_zero (fun h => ht ((ZMod.val_eq_zero _).mp h))
  have hvlt : v < p := ZMod.val_lt _
  have hp : (p : ℂ) ≠ 0 := by
    have := (Fact.out : p.Prime).pos
    exact_mod_cast this.ne'
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : (v : ℂ) = m * p := by
    have h1 : (2 * Real.pi * Complex.I) * ((v : ℂ) / p) = (2 * Real.pi * Complex.I) * m := by
      rw [← mul_div_assoc]
      rw [hm]
      ring
    have h2 := mul_left_cancel₀ hπ h1
    rw [div_eq_iff hp] at h2
    exact h2
  have hm'' : (v : ℤ) = m * p := by exact_mod_cast hm'
  have hm0 : 0 < m := by
    have : (0 : ℤ) < m * p := by rw [← hm'']; exact_mod_cast hvpos
    have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact pos_of_mul_pos_left this hp0.le
  have : (p : ℤ) ≤ v := by
    rw [hm'']
    have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    nlinarith
  have : p ≤ v := by exact_mod_cast this
  omega

lemma sum_traceChar (c : F) :
    ∑ t : F, traceChar F (c * t) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    simp [traceChar_zero]
  · obtain ⟨t0, ht0⟩ := traceChar_nontrivial c hc
    set S := ∑ t : F, traceChar F (c * t)
    have h1 : traceChar F (c * t0) * S = S := by
      rw [Finset.mul_sum]
      have : ∀ t, traceChar F (c * t0) * traceChar F (c * t) = traceChar F (c * (t0 + t)) := by
        intro t
        rw [← traceChar_add, mul_add]
      simp only [this]
      exact Equiv.sum_comp (Equiv.addLeft t0) (fun t => traceChar F (c * t))
    have h2 : (traceChar F (c * t0) - 1) * S = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (sub_eq_zero.mp h) ht0
    · exact h

lemma traceChar_sum {ι : Type} (s : Finset ι) (f : ι → F) :
    traceChar F (∑ i ∈ s, f i) = ∏ i ∈ s, traceChar F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceChar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, traceChar_add, ih]

lemma sum_traceChar_dot {X : Type} [Fintype X] [DecidableEq X] (c : X → F) :
    ∑ x : X → F, traceChar F (c ⬝ᵥ x) =
      if c = 0 then (Fintype.card F : ℂ) ^ Fintype.card X else 0 := by
  have h1 : ∀ x : X → F, traceChar F (c ⬝ᵥ x) = ∏ v, traceChar F (c v * x v) := by
    intro x
    rw [dotProduct, traceChar_sum]
  simp only [h1]
  rw [← Fintype.prod_sum (fun v t => traceChar F (c v * t))]
  simp only [sum_traceChar]
  split_ifs with hc
  · subst hc
    simp
  · obtain ⟨v, hv⟩ : ∃ v, c v ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

section Paulis

variable {X : Type} [Fintype X] [DecidableEq X]

lemma pauli_apply (a b y x : X → F) :
    pauli a b y x = if y = x + a then traceChar F (b ⬝ᵥ x) else 0 := rfl

lemma trace_pauli (a b a' b' : X → F) :
    Matrix.trace ((pauli a b)ᴴ * pauli a' b') =
      if (a, b) = (a', b') then (Fintype.card F : ℂ) ^ Fintype.card X else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, pauli_apply]
  have h1 : ∀ x : X → F, (∑ y : X → F, star (if y = x + a then traceChar F (b ⬝ᵥ x) else 0) *
      (if y = x + a' then traceChar F (b' ⬝ᵥ x) else 0)) =
        if a = a' then traceChar F ((b' - b) ⬝ᵥ x) else 0 := by
    intro x
    rw [Finset.sum_eq_single (x + a)]
    · rw [if_pos rfl]
      by_cases haa : a = a'
      · subst haa
        rw [if_pos rfl, if_pos rfl, star_traceChar, ← traceChar_add, sub_dotProduct]
        congr 1
        ring
      · rw [if_neg (fun h => haa (add_left_cancel h)), if_neg haa, mul_zero]
    · intro y _ hy
      rw [if_neg hy, star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [h1]
  by_cases haa : a = a'
  · subst haa
    rw [Finset.sum_congr rfl (fun x _ => if_pos rfl), sum_traceChar_dot]
    by_cases hbb : b = b'
    · subst hbb
      simp
    · rw [if_neg (sub_ne_zero.mpr (Ne.symm hbb)),
        if_neg (fun h => hbb (Prod.mk.inj h).2)]
  · simp only [if_neg haa, Finset.sum_const_zero]
    rw [if_neg (fun h => haa (Prod.mk.inj h).1)]

lemma pauli_linearIndependent :
    LinearIndependent ℂ (fun P : (X → F) × (X → F) => pauli P.1 P.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg Q
  have h := congrArg (fun M => Matrix.trace ((pauli Q.1 Q.2)ᴴ * M)) hg
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, trace_pauli,
    Matrix.mul_zero, Matrix.trace_zero, smul_eq_mul] at h
  rw [Finset.sum_eq_single Q] at h
  · rw [if_pos rfl] at h
    have hq : ((Fintype.card F : ℂ) ^ Fintype.card X) ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast Fintype.card_ne_zero
    exact (mul_eq_zero.mp h).resolve_right hq
  · intro P _ hP
    rw [if_neg (fun h => hP (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj h).2.symm)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Pauli basis of the operator space. -/
noncomputable def bOp : Module.Basis ((X → F) × (X → F)) ℂ (Op F X) :=
  basisOfLinearIndependentOfCardEqFinrank pauli_linearIndependent (by
    rw [Module.finrank_matrix, Fintype.card_prod, Module.finrank_self, mul_one])

lemma bOp_apply (P : (X → F) × (X → F)) : (bOp P : Op F X) = pauli P.1 P.2 := by
  simp [bOp]

lemma pauliSup_apply (a b a' b' : X → F) (ρ : Op F X) :
    pauliSup a b a' b' ρ = pauli a b * (ρ * pauli a' b') := rfl

lemma mul_single_mul (A B : Op F X) (x y z w : X → F) :
    (A * (Matrix.single x y (1 : ℂ) * B)) z w = A z x * B y w := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · congr 1
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp [Matrix.single_apply]
    · intro c _ hc
      simp [Matrix.single_apply, Ne.symm hc]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    rw [Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
    intro d _
    simp [Matrix.single_apply, Ne.symm hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma pauliSup_linearIndependent :
    LinearIndependent ℂ (fun P : ((X → F) × (X → F)) × ((X → F) × (X → F)) =>
      pauliSup P.1.1 P.1.2 P.2.1 P.2.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg PP
  have key : ∀ x y z w : X → F, ∑ P : ((X → F) × (X → F)) × ((X → F) × (X → F)),
      g P * (pauli P.1.1 P.1.2 z x * pauli P.2.1 P.2.2 y w) = 0 := by
    intro x y z w
    have := congrArg (fun O : SupOp F X X => O (Matrix.single x y 1) z w) hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, pauliSup_apply,
      Matrix.sum_apply, Matrix.smul_apply, LinearMap.zero_apply, Matrix.zero_apply,
      smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [mul_single_mul]
  have step1 : ∀ z x : X → F, ∀ P' : (X → F) × (X → F),
      ∑ P : (X → F) × (X → F), g (P, P') * pauli P.1 P.2 z x = 0 := by
    intro z x
    have hmat : ∑ P' : (X → F) × (X → F),
        (∑ P : (X → F) × (X → F), g (P, P') * pauli P.1 P.2 z x) • pauli P'.1 P'.2 = 0 := by
      ext y w
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      calc ∑ P' : (X → F) × (X → F), (∑ P : (X → F) × (X → F), g (P, P') * pauli P.1 P.2 z x) *
            pauli P'.1 P'.2 y w
          = ∑ P' : (X → F) × (X → F), ∑ P : (X → F) × (X → F),
              g (P, P') * (pauli P.1 P.2 z x * pauli P'.1 P'.2 y w) := by
            refine Finset.sum_congr rfl (fun P' _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun P _ => ?_)
            ring
        _ = ∑ P : (X → F) × (X → F), ∑ P' : (X → F) × (X → F),
              g (P, P') * (pauli P.1 P.2 z x * pauli P'.1 P'.2 y w) := Finset.sum_comm
        _ = 0 := by
            have key2 := key x y z w
            rw [Fintype.sum_prod_type] at key2
            exact key2
    exact Fintype.linearIndependent_iff.mp pauli_linearIndependent _ hmat
  have step2 : ∀ P' : (X → F) × (X → F), ∑ P : (X → F) × (X → F), g (P, P') • pauli P.1 P.2 = 0 := by
    intro P'
    ext z x
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    exact step1 z x P'
  exact Fintype.linearIndependent_iff.mp pauli_linearIndependent _ (step2 PP.2) PP.1

/-- The Pauli basis of the superoperator space. -/
noncomputable def bSup :
    Module.Basis (((X → F) × (X → F)) × ((X → F) × (X → F))) ℂ (SupOp F X X) :=
  basisOfLinearIndependentOfCardEqFinrank pauliSup_linearIndependent (by
    have h1 : Module.finrank ℂ (Op F X) = Fintype.card (X → F) * Fintype.card (X → F) := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one]
    rw [Module.finrank_linearMap ℂ ℂ (Op F X) (Op F X), h1, Fintype.card_prod, Fintype.card_prod])

lemma bSup_apply (P : ((X → F) × (X → F)) × ((X → F) × (X → F))) :
    (bSup P : SupOp F X X) = pauliSup P.1.1 P.1.2 P.2.1 P.2.2 := by
  simp [bSup]

end Paulis

open Classical in
lemma supp_formula {V ι Y : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y]
    (b : Module.Basis ι ℂ V) (σ : ι → Finset Y) (SuppIn : V → Finset Y → Prop)
    (hS : ∀ v S, SuppIn v S ↔ v ∈ Submodule.span ℂ (b '' {P | σ P ⊆ S}))
    (v : V) (α : ι → ℂ) (hv : v = ∑ P, α P • b P) :
    (Finset.univ.filter fun y => ∀ S, SuppIn v S → y ∈ S) =
      (Finset.univ.filter fun P => α P ≠ 0).biUnion σ := by
  have hrepr : ∀ P, b.repr v P = α P := by
    intro P
    rw [hv, map_sum]
    simp [Finsupp.single_apply]
  have key : ∀ S, SuppIn v S ↔ (Finset.univ.filter fun P => α P ≠ 0).biUnion σ ⊆ S := by
    intro S
    rw [hS, Module.Basis.mem_span_image]
    constructor
    · intro h y hy
      rw [Finset.mem_biUnion] at hy
      obtain ⟨P, hP, hyP⟩ := hy
      have hmem : P ∈ (b.repr v).support := by
        rw [Finsupp.mem_support_iff, hrepr]
        simpa using hP
      exact (h hmem) hyP
    · intro h P hP
      have hα : α P ≠ 0 := by
        rw [← hrepr]
        exact Finsupp.mem_support_iff.mp hP
      intro y hy
      exact h (Finset.mem_biUnion.mpr ⟨P, by simpa using hα, hy⟩)
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact h _ ((key _).mpr (subset_refl _))
  · intro hy S hS'
    exact (key S).mp hS' hy

section Support

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The support of a Pauli `X^a Z^b`. -/
def σOp (P : (X → F) × (X → F)) : Finset X := Finset.univ.filter fun x => P.1 x ≠ 0 ∨ P.2 x ≠ 0

/-- Restriction to `S`. -/
def res (S : Finset X) (a : X → F) : ↥S → F := fun s => a s

/-- Extension by zero from `S`. -/
def ext0 (S : Finset X) (a : ↥S → F) : X → F := fun x => if h : x ∈ S then a ⟨x, h⟩ else 0

lemma res_ext0 (S : Finset X) (a : ↥S → F) : res S (ext0 S a) = a := by
  funext s
  simp [res, ext0, s.2]

lemma ext0_out (S : Finset X) (a : ↥S → F) (x : X) (hx : x ∉ S) : ext0 S a x = 0 := by
  simp [ext0, hx]

lemma σOp_ext0 (S : Finset X) (a b : ↥S → F) : σOp (ext0 S a, ext0 S b) ⊆ S := by
  intro x hx
  simp only [σOp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  by_contra hxS
  rw [ext0_out S a x hxS, ext0_out S b x hxS] at hx
  simp at hx

lemma dot_res (S : Finset X) (b y : X → F) (hb : ∀ x, x ∉ S → b x = 0) :
    b ⬝ᵥ y = res S b ⬝ᵥ res S y := by
  unfold dotProduct res
  rw [Finset.sum_coe_sort S (fun x => b x * y x)]
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro x _ hx
  rw [hb x hx, zero_mul]

lemma pauli_split (S : Finset X) (a b : X → F) (hab : σOp (a, b) ⊆ S) :
    pauli a b = splitOp S (pauli (res S a) (res S b)) 1 := by
  have ha : ∀ x, x ∉ S → a x = 0 := by
    intro x hx
    by_contra h
    exact hx (hab (by simp [σOp, h]))
  have hb : ∀ x, x ∉ S → b x = 0 := by
    intro x hx
    by_contra h
    exact hx (hab (by simp [σOp, h]))
  ext y y'
  simp only [pauli_apply, splitOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = y' + a
  · have h1 : (fun s : ↥S => y s) = (fun s : ↥S => y' s) + res S a := by
      funext s
      simp [h, res]
    have h2 : (fun s : {x // x ∉ S} => y s) = fun s : {x // x ∉ S} => y' s := by
      funext s
      rw [h]
      simp [ha s s.2]
    rw [if_pos h, dot_res S b y' hb]
    rw [if_pos h1, if_pos h2, mul_one]
    rfl
  · rw [if_neg h]
    by_cases h1 : (fun s : ↥S => y s) = (fun s : ↥S => y' s) + res S a
    · have h2 : ¬ (fun s : {x // x ∉ S} => y s) = fun s : {x // x ∉ S} => y' s := by
        intro h2
        apply h
        funext x
        by_cases hx : x ∈ S
        · have := congrFun h1 ⟨x, hx⟩
          simpa [res] using this
        · have := congrFun h2 ⟨x, hx⟩
          simp only at this
          simp [this, ha x hx]
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- `A ↦ A ⊗ I` on the qudits outside `S`. -/
noncomputable def splitL (S : Finset X) : Op F ↥S →ₗ[ℂ] Op F X where
  toFun A := splitOp S A 1
  map_add' A A' := by
    ext y y'
    simp [splitOp, add_mul]
  map_smul' c A := by
    ext y y'
    simp [splitOp, mul_assoc]

lemma opSuppIn_iff (S : Finset X) (v : Op F X) :
    OpSuppIn v S ↔ v ∈ Submodule.span ℂ ((bOp : Module.Basis _ ℂ (Op F X)) '' {P | σOp P ⊆ S}) := by
  constructor
  · rintro ⟨AS, rfl⟩
    rw [← (bOp : Module.Basis _ ℂ (Op F ↥S)).sum_repr AS]
    have : splitOp S (∑ Q, ((bOp : Module.Basis _ ℂ (Op F ↥S)).repr AS Q) •
        (bOp : Module.Basis _ ℂ (Op F ↥S)) Q) 1 =
        splitL S (∑ Q, ((bOp : Module.Basis _ ℂ (Op F ↥S)).repr AS Q) •
          (bOp : Module.Basis _ ℂ (Op F ↥S)) Q) := rfl
    rw [this, map_sum]
    apply Submodule.sum_mem
    intro Q _
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨(ext0 S Q.1, ext0 S Q.2), σOp_ext0 S Q.1 Q.2, ?_⟩
    rw [bOp_apply, bOp_apply, pauli_split S _ _ (σOp_ext0 S Q.1 Q.2), res_ext0, res_ext0]
    rfl
  · intro hv
    have hle : Submodule.span ℂ ((bOp : Module.Basis _ ℂ (Op F X)) '' {P | σOp P ⊆ S}) ≤
        LinearMap.range (splitL (F := F) S) := by
      rw [Submodule.span_le]
      rintro w ⟨P, hP, rfl⟩
      rw [bOp_apply, pauli_split S P.1 P.2 hP]
      exact ⟨_, rfl⟩
    obtain ⟨AS, hAS⟩ := hle hv
    exact ⟨AS, hAS.symm⟩

lemma splitOp_mul (S : Finset X) (A A' : Op F ↥S) (B B' : Op F {x // x ∉ S}) :
    splitOp S A B * splitOp S A' B' = splitOp S (A * A') (B * B') := by
  ext y y''
  simp only [Matrix.mul_apply, splitOp, Matrix.of_apply]
  rw [Finset.sum_mul_sum]
  rw [← (Equiv.piEquivPiSubtypeProd (fun x : X => x ∈ S) (fun _ => F)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun zS _ => Finset.sum_congr rfl (fun zSc _ => ?_))
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply]
  have e1 : (fun s : ↥S => (fun x : X => if h : x ∈ S then zS ⟨x, h⟩ else zSc ⟨x, h⟩) (s : X)) = zS := by
    funext s
    simp [s.2]
  have e2 : (fun s : {x // x ∉ S} =>
      (fun x : X => if h : x ∈ S then zS ⟨x, h⟩ else zSc ⟨x, h⟩) (s : X)) = zSc := by
    funext s
    simp [s.2]
  simp only [e1, e2]
  ring

/-- `A ↦ A ⊗ B` for a fixed `B`. -/
noncomputable def splitLB (S : Finset X) (B : Op F {x // x ∉ S}) : Op F ↥S →ₗ[ℂ] Op F X where
  toFun A := splitOp S A B
  map_add' A A' := by
    ext y y'
    simp [splitOp, add_mul]
  map_smul' c A := by
    ext y y'
    simp [splitOp, mul_assoc]

/-- The support of a Pauli superoperator. -/
def σSup (P : ((X → F) × (X → F)) × ((X → F) × (X → F))) : Finset X := σOp P.1 ∪ σOp P.2

lemma pauliSup_split (S : Finset X) (P : ((X → F) × (X → F)) × ((X → F) × (X → F)))
    (hP : σSup P ⊆ S) (A : Op F ↥S) (B : Op F {x // x ∉ S}) :
    pauliSup P.1.1 P.1.2 P.2.1 P.2.2 (splitOp S A B) =
      splitOp S (pauliSup (res S P.1.1) (res S P.1.2) (res S P.2.1) (res S P.2.2) A) B := by
  have h1 : σOp P.1 ⊆ S := fun x hx => hP (Finset.mem_union_left _ hx)
  have h2 : σOp P.2 ⊆ S := fun x hx => hP (Finset.mem_union_right _ hx)
  rw [pauliSup_apply, pauliSup_apply, pauli_split S P.1.1 P.1.2 h1, pauli_split S P.2.1 P.2.2 h2,
    splitOp_mul, splitOp_mul, Matrix.mul_one, Matrix.one_mul]

lemma span_splitOp (S : Finset X) :
    Submodule.span ℂ {M : Op F X | ∃ A B, M = splitOp S A B} = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  apply Submodule.sum_mem
  intro y _
  apply Submodule.sum_mem
  intro y' _
  have hsingle : Matrix.single y y' (M y y') = M y y' • (Matrix.single y y' (1 : ℂ)) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hsingle]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨Matrix.single (fun s : ↥S => y s) (fun s : ↥S => y' s) 1,
    Matrix.single (fun s : {x // x ∉ S} => y s) (fun s : {x // x ∉ S} => y' s) 1, ?_⟩
  ext z z'
  simp only [splitOp, Matrix.of_apply, Matrix.single_apply]
  by_cases hz : y = z ∧ y' = z'
  · obtain ⟨rfl, rfl⟩ := hz
    simp
  · rw [if_neg hz]
    symm
    by_cases hS : ((fun s : ↥S => y s) = (fun s : ↥S => z s) ∧
        (fun s : ↥S => y' s) = (fun s : ↥S => z' s))
    · have hSc : ¬ ((fun s : {x // x ∉ S} => y s) = (fun s : {x // x ∉ S} => z s) ∧
          (fun s : {x // x ∉ S} => y' s) = (fun s : {x // x ∉ S} => z' s)) := by
        rintro ⟨h3, h4⟩
        apply hz
        constructor
        · funext x
          by_cases hx : x ∈ S
          · exact congrFun hS.1 ⟨x, hx⟩
          · exact congrFun h3 ⟨x, hx⟩
        · funext x
          by_cases hx : x ∈ S
          · exact congrFun hS.2 ⟨x, hx⟩
          · exact congrFun h4 ⟨x, hx⟩
      rw [if_neg hSc, mul_zero]
    · rw [if_neg hS, zero_mul]

/-- The superoperators supported in `S`. -/
def supInSub (S : Finset X) : Submodule ℂ (SupOp F X X) where
  carrier := {O | SupSuppIn O S}
  zero_mem' := ⟨0, fun A B => by
    show (0 : SupOp F X X) (splitOp S A B) = splitOp S ((0 : SupOp F ↥S ↥S) A) B
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    exact ((splitLB S B).map_zero).symm⟩
  add_mem' := by
    rintro O₁ O₂ ⟨OS₁, h₁⟩ ⟨OS₂, h₂⟩
    refine ⟨OS₁ + OS₂, fun A B => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, h₁, h₂]
    exact ((splitLB S B).map_add (OS₁ A) (OS₂ A)).symm
  smul_mem' := by
    rintro c O ⟨OS, h⟩
    refine ⟨c • OS, fun A B => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, h]
    exact ((splitLB S B).map_smul c (OS A)).symm

lemma supSuppIn_iff (S : Finset X) (O : SupOp F X X) :
    SupSuppIn O S ↔
      O ∈ Submodule.span ℂ ((bSup : Module.Basis _ ℂ (SupOp F X X)) '' {P | σSup P ⊆ S}) := by
  constructor
  · rintro ⟨OS, hOS⟩
    set c := (bSup : Module.Basis _ ℂ (SupOp F ↥S ↥S)).repr OS with hc
    set O' : SupOp F X X := ∑ Q, c Q • pauliSup (ext0 S Q.1.1) (ext0 S Q.1.2)
      (ext0 S Q.2.1) (ext0 S Q.2.2) with hO'
    have hσ : ∀ Q : ((↥S → F) × (↥S → F)) × ((↥S → F) × (↥S → F)),
        σSup ((ext0 S Q.1.1, ext0 S Q.1.2), (ext0 S Q.2.1, ext0 S Q.2.2)) ⊆ S := by
      intro Q
      exact Finset.union_subset (σOp_ext0 S _ _) (σOp_ext0 S _ _)
    have hOO' : O = O' := by
      apply LinearMap.ext_on (span_splitOp S)
      rintro M ⟨A, B, rfl⟩
      rw [hOS, hO', LinearMap.sum_apply]
      have : ∀ Q : ((↥S → F) × (↥S → F)) × ((↥S → F) × (↥S → F)),
          (c Q • pauliSup (ext0 S Q.1.1) (ext0 S Q.1.2) (ext0 S Q.2.1) (ext0 S Q.2.2))
            (splitOp S A B) = splitLB S B (c Q • pauliSup Q.1.1 Q.1.2 Q.2.1 Q.2.2 A) := by
        intro Q
        rw [LinearMap.smul_apply, map_smul]
        congr 1
        have := pauliSup_split S ((ext0 S Q.1.1, ext0 S Q.1.2), (ext0 S Q.2.1, ext0 S Q.2.2))
          (hσ Q) A B
        simp only [res_ext0] at this
        exact this
      simp only [this]
      rw [← map_sum]
      show splitOp S (OS A) B = splitOp S _ B
      congr 1
      conv_lhs => rw [← (bSup : Module.Basis _ ℂ (SupOp F ↥S ↥S)).sum_repr OS]
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      simp only [LinearMap.smul_apply, bSup_apply, hc]
    rw [hOO', hO']
    apply Submodule.sum_mem
    intro Q _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨((ext0 S Q.1.1, ext0 S Q.1.2), (ext0 S Q.2.1, ext0 S Q.2.2)), hσ Q, ?_⟩
    rw [bSup_apply]
  · intro hO
    have hle : Submodule.span ℂ ((bSup : Module.Basis _ ℂ (SupOp F X X)) '' {P | σSup P ⊆ S}) ≤
        supInSub S := by
      rw [Submodule.span_le]
      rintro O ⟨P, hP, rfl⟩
      refine ⟨pauliSup (res S P.1.1) (res S P.1.2) (res S P.2.1) (res S P.2.2), fun A B => ?_⟩
      rw [bSup_apply]
      exact pauliSup_split S P hP A B
    exact hle hO

end Support

end L317

open L317 in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {X : Type} [Fintype X] [DecidableEq X] :
    (∀ A : Op F X,
      (∃! α : (X → F) × (X → F) → ℂ, A = ∑ P, α P • pauli P.1 P.2) ∧
      ∀ α : (X → F) × (X → F) → ℂ, A = ∑ P, α P • pauli P.1 P.2 →
        opSupp A = (Finset.univ.filter fun P => α P ≠ 0).biUnion
          fun P => opSupp (pauli P.1 P.2)) ∧
    (∀ A : SupOp F X X,
      (∃! α : ((X → F) × (X → F)) × ((X → F) × (X → F)) → ℂ,
        A = ∑ P, α P • pauliSup P.1.1 P.1.2 P.2.1 P.2.2) ∧
      ∀ α : ((X → F) × (X → F)) × ((X → F) × (X → F)) → ℂ,
        A = ∑ P, α P • pauliSup P.1.1 P.1.2 P.2.1 P.2.2 →
        supSupp A = (Finset.univ.filter fun P => α P ≠ 0).biUnion
          fun P => supSupp (pauliSup P.1.1 P.1.2 P.2.1 P.2.2)) := by
  classical
  -- supports of single Paulis
  have hopP : ∀ P : (X → F) × (X → F), opSupp (pauli P.1 P.2) = σOp P := by
    intro P
    have h := supp_formula (bOp : Module.Basis _ ℂ (Op F X)) σOp (fun v S => OpSuppIn v S)
      (fun v S => opSuppIn_iff S v) (pauli P.1 P.2) (Pi.single P 1) (by
        rw [Finset.sum_eq_single P]
        · simp [bOp_apply]
        · intro Q _ hQ
          simp [Pi.single_apply, hQ]
        · intro h
          exact absurd (Finset.mem_univ _) h)
    unfold opSupp
    rw [h]
    ext x
    simp [Finset.mem_biUnion, Pi.single_apply]
  have hsupP : ∀ P : ((X → F) × (X → F)) × ((X → F) × (X → F)),
      supSupp (pauliSup P.1.1 P.1.2 P.2.1 P.2.2) = σSup P := by
    intro P
    have h := supp_formula (bSup : Module.Basis _ ℂ (SupOp F X X)) σSup (fun v S => SupSuppIn v S)
      (fun v S => supSuppIn_iff S v) (pauliSup P.1.1 P.1.2 P.2.1 P.2.2) (Pi.single P 1) (by
        rw [Finset.sum_eq_single P]
        · simp [bSup_apply]
        · intro Q _ hQ
          simp [Pi.single_apply, hQ]
        · intro h
          exact absurd (Finset.mem_univ _) h)
    unfold supSupp
    rw [h]
    ext x
    simp [Finset.mem_biUnion, Pi.single_apply]
  refine ⟨fun A => ⟨?_, ?_⟩, fun A => ⟨?_, ?_⟩⟩
  · refine ⟨fun P => (bOp : Module.Basis _ ℂ (Op F X)).repr A P, ?_, ?_⟩
    · show A = ∑ P, (bOp : Module.Basis _ ℂ (Op F X)).repr A P • pauli P.1 P.2
      conv_lhs => rw [← (bOp : Module.Basis _ ℂ (Op F X)).sum_repr A]
      simp only [bOp_apply]
    · intro β hβ
      funext P
      have h0 : ∑ Q, (β Q - (bOp : Module.Basis _ ℂ (Op F X)).repr A Q) • pauli Q.1 Q.2 = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [← hβ]
        conv_rhs => rw [← sub_self A]
        congr 1
        conv_rhs => rw [← (bOp : Module.Basis _ ℂ (Op F X)).sum_repr A]
        simp only [bOp_apply]
      have := Fintype.linearIndependent_iff.mp pauli_linearIndependent _ h0 P
      exact sub_eq_zero.mp this
  · intro α hα
    have h := supp_formula (bOp : Module.Basis _ ℂ (Op F X)) σOp (fun v S => OpSuppIn v S)
      (fun v S => opSuppIn_iff S v) A α (by simpa [bOp_apply] using hα)
    unfold opSupp
    rw [h]
    refine Finset.biUnion_congr ?_ (fun P _ => (hopP P).symm)
    ext P
    simp
  · refine ⟨fun P => (bSup : Module.Basis _ ℂ (SupOp F X X)).repr A P, ?_, ?_⟩
    · show A = ∑ P, (bSup : Module.Basis _ ℂ (SupOp F X X)).repr A P • pauliSup P.1.1 P.1.2 P.2.1 P.2.2
      conv_lhs => rw [← (bSup : Module.Basis _ ℂ (SupOp F X X)).sum_repr A]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [bSup_apply]
    · intro β hβ
      funext P
      have hβ' : A = ∑ Q, β Q • (bSup : Module.Basis _ ℂ (SupOp F X X)) Q := by
        rw [hβ]
        refine Finset.sum_congr rfl (fun Q _ => ?_)
        rw [bSup_apply]
      rw [hβ', map_sum]
      simp [Finsupp.single_apply]
  · intro α hα
    have h := supp_formula (bSup : Module.Basis _ ℂ (SupOp F X X)) σSup (fun v S => SupSuppIn v S)
      (fun v S => supSuppIn_iff S v) A α (by simpa [bSup_apply] using hα)
    unfold supSupp
    rw [h]
    refine Finset.biUnion_congr ?_ (fun P _ => (hsupP P).symm)
    ext P
    simp
