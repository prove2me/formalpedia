-- Prove2me | Definitions.hex_d6.hex_bb.Def_ZF209Chunk48_g2u
-- name    : ZF209Chunk48_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:29:03.049151+00:00
-- url     : https://prove2.me/theorems/d6bb50c8-9873-55d4-a797-1a45f3628974
-- title:
--   ZF209Chunk48_g2u
-- statement:
--   ZF209Chunk48_g2u is the next chunk in the ZF209 development, importing the published Def_ZF209Chunk47r2_g2u module (with the published AesopInit module). It contains the term substitution, formula substitution, execution-step, closing, and model-store units, continuing the section-boundary decomposition for server-feasible verification.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_52.hex_29.Def_ZF209Chunk47r2_g2u

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: Internal.Arith.TermSubst (from ProofSources/Internal/Arith/TermSubst.lean) -/
section
/-! # Substituting a term inside a term graph

If `x` is a value of `t`, then the values of `u[t]` are the values of `u[x]`:
`U ⊢ ∀x ∀y (G_t x → (G_{u[t]} y ↔ G_u (y, x)))`. A Σ1 induction on `u`. -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₛₑₜ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := ℒₛₑₜ)

variable (ι : Interp)

noncomputable def tsubC (e t u : V) : V :=
  ^∀ ^∀ FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (subst ℒₛₑₜ (^#1 ∷ 0) (G ι e 0 t))
    (FFL.FirstOrder.Arithmetic.Bootstrapping.iff ℒₛₑₜ (subst ℒₛₑₜ (^#0 ∷ 0) (G ι e 0 (termSubst ℒₒᵣ (t ∷ 0) u)))
      (subst ℒₛₑₜ (^#0 ∷ ^#1 ∷ 0) (G ι e 1 u)))

instance tsubC_definable : 𝚺ᴬ₁-Function₃ (tsubC ι : V → V → V → V) := by
  unfold tsubC; aesop (config := { terminal := true }) (rule_sets := [Definability])

variable (e : Bootstrapping.Term V ℒₛₑₜ)

noncomputable def tsubF (t : Bootstrapping.Term V ℒₒᵣ) (u : Bootstrapping.Semiterm V ℒₒᵣ 1) :
    Bootstrapping.Formula V ℒₛₑₜ :=
  ∀¹ ∀¹ ((gr ι e t).subst ![#'1] 🡒
    ((gr ι e (u.subst ![t])).subst ![#'0] 🡘 (gr ι e u).subst ![#'0, #'1]))

lemma tsubF_val (t : Bootstrapping.Term V ℒₒᵣ) (u : Bootstrapping.Semiterm V ℒₒᵣ 1) :
    (tsubF ι e t u).val = tsubC ι e.val t.val u.val := by
  simp [tsubF, tsubC]

@[simp] lemma tsubF_shift (t : Bootstrapping.Term V ℒₒᵣ) (u : Bootstrapping.Semiterm V ℒₒᵣ 1) :
    (tsubF ι e t u).shift = tsubF ι e.shift t.shift u.shift := by
  simp [tsubF, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs]

/-- The propositional skeleton of the compound case. -/
lemma prop_iff_and {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}
    {c a₁ b₁ a₂ b₂ r : Bootstrapping.Formula V L}
    (h₁ : T ⊢ c 🡒 (a₁ 🡘 b₁)) (h₂ : T ⊢ c 🡒 (a₂ 🡘 b₂)) :
    T ⊢ c 🡒 ((a₁ ⋏ a₂) ⋏ r 🡘 (b₁ ⋏ b₂) ⋏ r) := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.E_intro
  · apply Entailment.FiniteContext.deduct
    have hP : [((a₁ ⋏ a₂) ⋏ r), c] ⊢[T] ((a₁ ⋏ a₂) ⋏ r) := Entailment.FiniteContext.by_axm₀
    have hQ : [((a₁ ⋏ a₂) ⋏ r), c] ⊢[T] c := Entailment.FiniteContext.by_axm (by simp)
    have ha₁ := Entailment.K_left (Entailment.K_left hP)
    have ha₂ := Entailment.K_right (Entailment.K_left hP)
    have hh₁ := (Entailment.FiniteContext.of' h₁) ⨀ hQ
    have hh₂ := (Entailment.FiniteContext.of' h₂) ⨀ hQ
    have hb₁ := (Entailment.K_left hh₁) ⨀ ha₁
    have hb₂ := (Entailment.K_left hh₂) ⨀ ha₂
    exact Entailment.K_intro (Entailment.K_intro hb₁ hb₂) (Entailment.K_right hP)
  · apply Entailment.FiniteContext.deduct
    have hP : [((b₁ ⋏ b₂) ⋏ r), c] ⊢[T] ((b₁ ⋏ b₂) ⋏ r) := Entailment.FiniteContext.by_axm₀
    have hQ : [((b₁ ⋏ b₂) ⋏ r), c] ⊢[T] c := Entailment.FiniteContext.by_axm (by simp)
    have ha₁ := Entailment.K_left (Entailment.K_left hP)
    have ha₂ := Entailment.K_right (Entailment.K_left hP)
    have hh₁ := (Entailment.FiniteContext.of' h₁) ⨀ hQ
    have hh₂ := (Entailment.FiniteContext.of' h₂) ⨀ hQ
    have hb₁ := (Entailment.K_right hh₁) ⨀ ha₁
    have hb₂ := (Entailment.K_right hh₂) ⨀ ha₂
    exact Entailment.K_intro (Entailment.K_intro hb₁ hb₂) (Entailment.K_right hP)

variable {ι e} {U : Theory ℒₛₑₜ} [U.Δ₁]

set_option maxHeartbeats 1000000 in
theorem tsub (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Term V ℒₒᵣ)
    (u : Bootstrapping.Semiterm V ℒₒᵣ 1) : U.internalize V ⊢ tsubF ι e t u := by
  apply tprovable_iff_provable.mpr
  rw [tsubF_val]
  have hC : 𝚺ᴬ₁-Function₁ (fun u : V => tsubC ι e.val t.val u) := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  refine term_ind U (fun u => tsubC ι e.val t.val u) hC ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro z
    rw [Fin.fin_one_eq_zero z, ← tsubF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have f := all₂_imp! _ (&'0) (&'1) ⨀ (by
      simpa [funF] using TProof.shift! (TProof.shift! (tfun hF e t)))
    have c := all₂_imp! _ (&'0) (&'1) ⨀ (by
      simpa [congF] using TProof.shift! (TProof.shift! (tcong hF e t)))
    have s₁ := tE_symm hF e.shift.shift (&'1) (&'0)
    have s₂ := tE_symm hF e.shift.shift (&'0) (&'1)
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8] at f c
    simp only [tE] at s₁ s₂
    have tr := tE_trans hF e.shift.shift (&'0) (&'1) (&'(1 + 1))
    simp only [tE] at tr
    apply FFL.Entailment.FiniteContext.deduct'
    apply FFL.Entailment.E_intro
    · apply FFL.Entailment.FiniteContext.deduct
      have hG1 : [(gr ι e.shift.shift t.shift.shift).subst ![&'0], (gr ι e.shift.shift t.shift.shift).subst ![&'1]] ⊢[Theory.internalize V U] (gr ι e.shift.shift t.shift.shift).subst ![&'1] := FFL.Entailment.FiniteContext.by_axm₁
      have hf := (FFL.Entailment.FiniteContext.of' f) ⨀ hG1
      have hG0 : [(gr ι e.shift.shift t.shift.shift).subst ![&'0], (gr ι e.shift.shift t.shift.shift).subst ![&'1]] ⊢[Theory.internalize V U] (gr ι e.shift.shift t.shift.shift).subst ![&'0] := FFL.Entailment.FiniteContext.by_axm₀
      have he := hf ⨀ hG0
      have he1 := (FFL.Entailment.FiniteContext.of' s₁) ⨀ he
      exact he1
    · apply FFL.Entailment.FiniteContext.deduct
      have hEq : [Bootstrapping.Semiformula.subst ![(Semiterm.shift e).shift, &'0, &'1] ⌜ι.eq⌝, (gr ι e.shift.shift t.shift.shift).subst ![&'1]] ⊢[Theory.internalize V U] Bootstrapping.Semiformula.subst ![(Semiterm.shift e).shift, &'0, &'1] ⌜ι.eq⌝ := FFL.Entailment.FiniteContext.by_axm₀
      have hG1 : [Bootstrapping.Semiformula.subst ![(Semiterm.shift e).shift, &'0, &'1] ⌜ι.eq⌝, (gr ι e.shift.shift t.shift.shift).subst ![&'1]] ⊢[Theory.internalize V U] (gr ι e.shift.shift t.shift.shift).subst ![&'1] := FFL.Entailment.FiniteContext.by_axm₁
      have hEqX := (FFL.Entailment.FiniteContext.of' s₂) ⨀ hEq
      have himp := (FFL.Entailment.FiniteContext.of' c) ⨀ hEqX
      exact himp ⨀ hG1
  · intro x
    rw [← tsubF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply FFL.Entailment.FiniteContext.deduct'
    apply FFL.Entailment.E_intro <;> apply FFL.Entailment.FiniteContext.deduct <;> exact FFL.Entailment.FiniteContext.by_axm₀
  · rw [← tsubF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply FFL.Entailment.FiniteContext.deduct'
    apply FFL.Entailment.E_intro <;> apply FFL.Entailment.FiniteContext.deduct <;> exact FFL.Entailment.FiniteContext.by_axm₀
  · rw [← tsubF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply FFL.Entailment.FiniteContext.deduct'
    apply FFL.Entailment.E_intro <;> apply FFL.Entailment.FiniteContext.deduct <;> exact FFL.Entailment.FiniteContext.by_axm₀
  · intro a b iha ihb
    have ia : U.internalize V ⊢ tsubF ι e t a := tprovable_iff_provable.mpr (by rwa [tsubF_val])
    have ib : U.internalize V ⊢ tsubF ι e t b := tprovable_iff_provable.mpr (by rwa [tsubF_val])
    rw [← tsubF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply exs₂_iff_of!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have ia4 := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift! ia)))
    have ib4 := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift! ib)))
    simp only [tsubF_shift] at ia4 ib4
    unfold tsubF at ia4 ib4
    have ia' := all₂_imp! _ (&'1) (&'3) ⨀ ia4
    have ib' := all₂_imp! _ (&'0) (&'3) ⨀ ib4
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8] at ia' ib'
    exact prop_iff_and ia' ib'
  · intro a b iha ihb
    have ia : U.internalize V ⊢ tsubF ι e t a := tprovable_iff_provable.mpr (by rwa [tsubF_val])
    have ib : U.internalize V ⊢ tsubF ι e t b := tprovable_iff_provable.mpr (by rwa [tsubF_val])
    rw [← tsubF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply exs₂_iff_of!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have ia4 := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift! ia)))
    have ib4 := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift! ib)))
    simp only [tsubF_shift] at ia4 ib4
    unfold tsubF at ia4 ib4
    have ia' := all₂_imp! _ (&'1) (&'3) ⨀ ia4
    have ib' := all₂_imp! _ (&'0) (&'3) ⨀ ib4
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8] at ia' ib'
    exact prop_iff_and ia' ib'

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.FormulaSubst (from ProofSources/Internal/Arith/FormulaSubst.lean) -/
section
/-! # Substituting a term into a translated formula

`U ⊢ J(p[t]) → ∀x (G_t x → J p (x))` for every ℒₒᵣ formula `p` with one bound
variable and every term `t`. Formulas are in negation normal form, so one
direction suffices. The proof is an induction on the complexity of `p` over
all `t` at once (a Π2 induction, in models of PA): the quantifier cases
instantiate the bound variable by a fresh free variable, which shifts `t`. -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₛₑₜ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := ℒₛₑₜ)

/-- Propositional skeletons of the connective cases. -/
lemma prop_and {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}
    {a₁ a₂ p₁ p₂ g b₁ b₂ : Bootstrapping.Formula V L}
    (i₁ : T ⊢ a₁ 🡒 p₁) (j₁ : T ⊢ p₁ 🡒 g 🡒 b₁) (i₂ : T ⊢ a₂ 🡒 p₂) (j₂ : T ⊢ p₂ 🡒 g 🡒 b₂) :
    T ⊢ a₁ ⋏ a₂ 🡒 g 🡒 b₁ ⋏ b₂ := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  have hP : [g, a₁ ⋏ a₂] ⊢[T] (a₁ ⋏ a₂) := Entailment.FiniteContext.by_axm (by simp)
  have hG : [g, a₁ ⋏ a₂] ⊢[T] g := Entailment.FiniteContext.by_axm₀
  have ha₁ := Entailment.K_left hP
  have ha₂ := Entailment.K_right hP
  have hb₁ := (Entailment.FiniteContext.of' j₁) ⨀ ((Entailment.FiniteContext.of' i₁) ⨀ ha₁) ⨀ hG
  have hb₂ := (Entailment.FiniteContext.of' j₂) ⨀ ((Entailment.FiniteContext.of' i₂) ⨀ ha₂) ⨀ hG
  exact Entailment.K_intro hb₁ hb₂

lemma prop_or {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}
    {a₁ a₂ p₁ p₂ g b₁ b₂ : Bootstrapping.Formula V L}
    (i₁ : T ⊢ a₁ 🡒 p₁) (j₁ : T ⊢ p₁ 🡒 g 🡒 b₁) (i₂ : T ⊢ a₂ 🡒 p₂) (j₂ : T ⊢ p₂ 🡒 g 🡒 b₂) :
    T ⊢ a₁ ⋎ a₂ 🡒 g 🡒 b₁ ⋎ b₂ := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.A_cases _ _ (Entailment.FiniteContext.by_axm (by simp : a₁ ⋎ a₂ ∈ [g, a₁ ⋎ a₂]))
  · apply Entailment.FiniteContext.deduct
    have hP : [a₁, g, a₁ ⋎ a₂] ⊢[T] a₁ := Entailment.FiniteContext.by_axm₀
    have hQ : [a₁, g, a₁ ⋎ a₂] ⊢[T] g := Entailment.FiniteContext.by_axm (by simp)
    have hp := (Entailment.FiniteContext.of' i₁) ⨀ hP
    exact Entailment.A_intro_left (((Entailment.FiniteContext.of' j₁) ⨀ hp) ⨀ hQ)
  · apply Entailment.FiniteContext.deduct
    have hP : [a₂, g, a₁ ⋎ a₂] ⊢[T] a₂ := Entailment.FiniteContext.by_axm₀
    have hQ : [a₂, g, a₁ ⋎ a₂] ⊢[T] g := Entailment.FiniteContext.by_axm (by simp)
    have hp := (Entailment.FiniteContext.of' i₂) ⨀ hP
    exact Entailment.A_intro_right (((Entailment.FiniteContext.of' j₂) ⨀ hp) ⨀ hQ)

lemma prop_all {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}
    {a d j₀ p g j₁ : Bootstrapping.Formula V L}
    (hA : T ⊢ a 🡒 ∼d ⋎ j₀) (i : T ⊢ j₀ 🡒 p) (hi : T ⊢ p 🡒 g 🡒 j₁) :
    T ⊢ a 🡒 g 🡒 ∼d ⋎ j₁ := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  apply Entailment.A_cases _ _ ((Entailment.FiniteContext.of' hA) ⨀ (Entailment.FiniteContext.by_axm (by simp : a ∈ [g, a])))
  · apply Entailment.FiniteContext.deduct
    exact Entailment.A_intro_left (Entailment.FiniteContext.by_axm₀)
  · apply Entailment.FiniteContext.deduct
    have hP : [j₀, g, a] ⊢[T] j₀ := Entailment.FiniteContext.by_axm₀
    have hQ : [j₀, g, a] ⊢[T] g := Entailment.FiniteContext.by_axm (by simp)
    have hp := (Entailment.FiniteContext.of' i) ⨀ hP
    exact Entailment.A_intro_right (((Entailment.FiniteContext.of' hi) ⨀ hp) ⨀ hQ)

lemma prop_exs {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}
    {d j₀ p g j₁ : Bootstrapping.Formula V L}
    (i : T ⊢ j₀ 🡒 p) (hi : T ⊢ p 🡒 g 🡒 j₁) :
    T ⊢ d ⋏ j₀ 🡒 g 🡒 d ⋏ j₁ := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  have hP : [g, d ⋏ j₀] ⊢[T] (d ⋏ j₀) := Entailment.FiniteContext.by_axm (by simp)
  have hG : [g, d ⋏ j₀] ⊢[T] g := Entailment.FiniteContext.by_axm₀
  have hp := (Entailment.FiniteContext.of' i) ⨀ (Entailment.K_right hP)
  exact Entailment.K_intro (Entailment.K_left hP) (((Entailment.FiniteContext.of' hi) ⨀ hp) ⨀ hG)

def IsF₁ (p : V) : Prop := IsSemiformula ℒₒᵣ 1 p
def IsT₀ (t : V) : Prop := IsSemiterm ℒₒᵣ 0 t
def IsE₀ (e : V) : Prop := IsSemiterm ℒₛₑₜ 0 e
def ProvC (U : Theory ℒₛₑₜ) [U.Δ₁] (C : V → V → V → V) (e t p : V) : Prop :=
  Bootstrapping.Provable U (C e t p)

instance isF₁_definable : 𝚫ᴬ₁-Predicate (IsF₁ : V → Prop) := by unfold IsF₁; aesop (config := { terminal := true }) (rule_sets := [Definability])
instance isF₁_definable' (Γ m) : Γᴬ_[m + 1]-Predicate (IsF₁ : V → Prop) :=
  isF₁_definable.of_deltaOne
instance isT₀_definable : 𝚫ᴬ₁-Predicate (IsT₀ : V → Prop) := by unfold IsT₀; aesop (config := { terminal := true }) (rule_sets := [Definability])
instance isT₀_definable' (Γ m) : Γᴬ_[m + 1]-Predicate (IsT₀ : V → Prop) :=
  isT₀_definable.of_deltaOne

instance isE₀_definable : 𝚫ᴬ₁-Predicate (IsE₀ : V → Prop) := by unfold IsE₀; aesop (config := { terminal := true }) (rule_sets := [Definability])
instance isE₀_definable' (Γ m) : Γᴬ_[m + 1]-Predicate (IsE₀ : V → Prop) :=
  isE₀_definable.of_deltaOne

lemma provC_definable (U : Theory ℒₛₑₜ) [U.Δ₁] (C : V → V → V → V) (hC : 𝚺ᴬ₁-Function₃ C) :
    𝚺ᴬ₁-Relation₃ (ProvC U C) := by
  haveI := hC; unfold ProvC; aesop (config := { terminal := true }) (rule_sets := [Definability])

variable (ι : Interp)

noncomputable def subC (e t p : V) : V :=
  FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (J ι e 0 (subst ℒₒᵣ (t ∷ 0) p)) (^∀ FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (G ι e 0 t) (J ι e 1 p))

instance subC_definable : 𝚺ᴬ₁-Function₃ (subC ι : V → V → V → V) := by
  unfold subC; aesop (config := { terminal := true }) (rule_sets := [Definability])

noncomputable def subF (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Term V ℒₒᵣ)
    (p : Bootstrapping.Semiformula V ℒₒᵣ 1) : Bootstrapping.Formula V ℒₛₑₜ :=
  jt ι e (p.subst ![t]) 🡒 ∀¹ (gr ι e t 🡒 jt ι e p)

lemma subF_val (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Term V ℒₒᵣ)
    (p : Bootstrapping.Semiformula V ℒₒᵣ 1) :
    (subF ι e t p).val = subC ι e.val t.val p.val := by
  simp [subF, subC]

set_option maxHeartbeats 1000000 in
lemma imp_of_iff_of {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}
    {c x y : Bootstrapping.Formula V L} (h : T ⊢ c 🡒 (x 🡘 y)) : T ⊢ x 🡒 c 🡒 y := by
  classical
  have t : T ⊢ (x 🡘 y) 🡒 x 🡒 y := by
    show T ⊢ ((x 🡒 y) ⋏ (y 🡒 x)) 🡒 x 🡒 y
    apply Entailment.FiniteContext.deduct'
    apply Entailment.FiniteContext.deduct
    have hK : [x, ((x 🡒 y) ⋏ (y 🡒 x))] ⊢[T] ((x 🡒 y) ⋏ (y 🡒 x)) := Entailment.FiniteContext.by_axm₁
    have h1 := Entailment.K_left hK
    exact h1 ⨀ Entailment.FiniteContext.by_axm₀
  exact Entailment.C_swap (Entailment.C_trans h t)

set_option maxHeartbeats 4000000 in
lemma imp_imp_all! {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}
    {c d : Bootstrapping.Formula V L} {φ : Bootstrapping.Semiformula V L 1}
    (h : T ⊢ c.shift 🡒 d.shift 🡒 φ.free) : T ⊢ c 🡒 d 🡒 ∀¹ φ := by
  classical
  have h' : T ⊢ (c ⋏ d).shift 🡒 φ.free := by
    simp only [Bootstrapping.Semiformula.shift_and]
    apply FFL.Entailment.FiniteContext.deduct'
    have hP : [c.shift ⋏ d.shift] ⊢[T] c.shift ⋏ d.shift := FFL.Entailment.FiniteContext.by_axm₀
    have hc := FFL.Entailment.K_left hP
    have hd := FFL.Entailment.K_right hP
    have hh := (FFL.Entailment.FiniteContext.of' h) ⨀ hc
    exact hh ⨀ hd
  have hAll := imp_all! h'
  apply FFL.Entailment.FiniteContext.deduct'
  apply FFL.Entailment.FiniteContext.deduct
  have hP : [d, c] ⊢[T] d := FFL.Entailment.FiniteContext.by_axm₀
  have hQ : [d, c] ⊢[T] c := FFL.Entailment.FiniteContext.by_axm (by simp)
  exact (FFL.Entailment.FiniteContext.of' hAll) ⨀ (FFL.Entailment.K_intro hQ hP)

variable {ι} {U : Theory ℒₛₑₜ} [U.Δ₁]

/-- Atoms: the values of `a[t]`, `b[t]` are those of `a[x]`, `b[x]`. -/
lemma atom_eq (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Term V ℒₒᵣ)
    (a b : Bootstrapping.Semiterm V ℒₒᵣ 1) :
    U.internalize V ⊢ (gr ι e t).free 🡒
      ((jt ι e (a.subst ![t] ≐ b.subst ![t])).shift 🡘 (jt ι e (a ≐ b)).free) := by
  simp [Bootstrapping.Semiformula.free, jt_subst, jt_equals, SemitermVec.q,
    Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.Semiterm.shift_substs]
  apply exs₂_iff_of!
  simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
  have ia := all₂_imp! _ (&'1) (&'2) ⨀ (by
    simpa [tsubF] using TProof.shift! (TProof.shift! (TProof.shift! (tsub hF e t a))))
  have ib := all₂_imp! _ (&'0) (&'2) ⨀ (by
    simpa [tsubF] using TProof.shift! (TProof.shift! (TProof.shift! (tsub hF e t b))))
  simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8] at ia ib
  exact prop_iff_and ia ib

lemma atom_lt (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Term V ℒₒᵣ)
    (a b : Bootstrapping.Semiterm V ℒₒᵣ 1) :
    U.internalize V ⊢ (gr ι e t).free 🡒
      ((jt ι e (a.subst ![t] <' b.subst ![t])).shift 🡘 (jt ι e (a <' b)).free) := by
  simp [Bootstrapping.Semiformula.free, jt_subst, jt_lessThan, SemitermVec.q,
    Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs,
    Bootstrapping.Semiterm.shift_substs]
  apply exs₂_iff_of!
  simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
  have ia := all₂_imp! _ (&'1) (&'2) ⨀ (by
    simpa [tsubF] using TProof.shift! (TProof.shift! (TProof.shift! (tsub hF e t a))))
  have ib := all₂_imp! _ (&'0) (&'2) ⨀ (by
    simpa [tsubF] using TProof.shift! (TProof.shift! (TProof.shift! (tsub hF e t b))))
  simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8] at ia ib
  exact prop_iff_and ia ib

end

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₛₑₜ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := ℒₛₑₜ)

/-- Induction on the complexity of formulas with one bound variable, for all markers and
terms at once. -/
theorem complexity_ind (U : Theory ℒₛₑₜ) [U.Δ₁] (C : V → V → V → V) (hC : 𝚺ᴬ₁-Function₃ C)
    (H : ∀ p : Bootstrapping.Semiformula V ℒₒᵣ 1,
      (∀ q : Bootstrapping.Semiformula V ℒₒᵣ 1,
        formulaComplexity ℒₒᵣ q.val < formulaComplexity ℒₒᵣ p.val →
        ∀ (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Term V ℒₒᵣ),
          Bootstrapping.Provable U (C e.val t.val q.val)) →
      ∀ (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Term V ℒₒᵣ),
        Bootstrapping.Provable U (C e.val t.val p.val))
    (p : Bootstrapping.Semiformula V ℒₒᵣ 1) (e : Bootstrapping.Term V ℒₛₑₜ)
    (t : Bootstrapping.Term V ℒₒᵣ) :
    Bootstrapping.Provable U (C e.val t.val p.val) := by
  have key : ∀ d : V, ∀ p : V, IsF₁ p → formulaComplexity ℒₒᵣ p ≤ d →
      ∀ e : V, IsE₀ e → ∀ t : V, IsT₀ t → ProvC U C e t p := by
    have : ∀ Γ, Γᴬ_[1 + 1]-Relation₃ (ProvC U C) :=
      fun _ => .of_lt (provC_definable U C hC) (by simp)
    refine InductionOnHierarchy.order_induction_sigma 𝚷 (1 + 1) ?_ ?_
    · aesop (config := { terminal := true }) (rule_sets := [Definability])
    intro d ih p hp hd e he t ht
    have := H ⟨p, by simpa [IsF₁] using hp⟩ (fun q hq e' t' => ih _ (lt_of_lt_of_le hq hd) q.val
      (by simpa [IsF₁] using q.isSemiformula) le_rfl e'.val (by simpa [IsE₀] using e'.isSemiterm)
      t'.val (by simpa [IsT₀] using t'.isSemiterm))
      ⟨e, by simpa [IsE₀] using he⟩ ⟨t, by simpa [IsT₀] using ht⟩
    simpa [ProvC] using this
  exact key _ p.val (by simpa [IsF₁] using p.isSemiformula) le_rfl e.val
    (by simpa [IsE₀] using e.isSemiterm) t.val (by simpa [IsT₀] using t.isSemiterm)

variable {ι : Interp} {U : Theory ℒₛₑₜ} [U.Δ₁]

set_option maxHeartbeats 1000000 in
theorem formula_subst (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ)
    (t : Bootstrapping.Term V ℒₒᵣ) (p : Bootstrapping.Semiformula V ℒₒᵣ 1) :
    U.internalize V ⊢ subF ι e t p := by
  apply tprovable_iff_provable.mpr
  rw [subF_val]
  refine complexity_ind U (subC ι) inferInstance ?_ p e t
  intro p ih e t
  have IH : ∀ q : Bootstrapping.Semiformula V ℒₒᵣ 1,
      formulaComplexity ℒₒᵣ q.val < formulaComplexity ℒₒᵣ p.val →
      ∀ (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Term V ℒₒᵣ),
        U.internalize V ⊢ subF ι e t q :=
    fun q hq e t => tprovable_iff_provable.mpr (by rw [subF_val]; exact ih q hq e t)
  rw [← subF_val]; apply tprovable_iff_provable.mp
  rcases IsSemiformula.case_iff.mp p.isSemiformula with
    ⟨k, R, v, hR, hv, hpe⟩ | ⟨k, R, v, hR, hv, hpe⟩ | hpe | hpe | ⟨q₁, q₂, h₁, h₂, hpe⟩ |
      ⟨q₁, q₂, h₁, h₂, hpe⟩ | ⟨q, hq, hpe⟩ | ⟨q, hq, hpe⟩
  · rcases isRel_iff_LOR.mp hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    let a : Bootstrapping.Semiterm V ℒₒᵣ 1 := ⟨v.[0], hv.nth (show (0 : V) < 2 by simp)⟩ <;>
    let b : Bootstrapping.Semiterm V ℒₒᵣ 1 := ⟨v.[1], hv.nth (show (1 : V) < 2 by simp [one_lt_two])⟩
    · have hp : p = (a ≐ b) := by ext; rw [hpe]; simp [a, b, qqEQ, vec2_eq' hv.lh]; rfl
      subst hp
      unfold subF
      simp only [Arithmetic.substs_equals]
      apply imp_all!
      have k := atom_eq hF e t a b
      simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_imp,
        Bootstrapping.Semiformula.substs_imp] at k ⊢
      apply FFL.Entailment.FiniteContext.deduct'
      apply FFL.Entailment.FiniteContext.deduct
      exact (FFL.Entailment.C_of_E_mp ((FFL.Entailment.FiniteContext.of' k) ⨀ FFL.Entailment.FiniteContext.by_axm₀)) ⨀ FFL.Entailment.FiniteContext.by_axm₁
    · have hp : p = (a <' b) := by ext; rw [hpe]; simp [a, b, qqLT, vec2_eq' hv.lh]; rfl
      subst hp
      unfold subF
      simp only [Arithmetic.substs_lessThan]
      apply imp_all!
      have k := atom_lt hF e t a b
      simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_imp,
        Bootstrapping.Semiformula.substs_imp] at k ⊢
      apply FFL.Entailment.FiniteContext.deduct'
      apply FFL.Entailment.FiniteContext.deduct
      exact (FFL.Entailment.C_of_E_mp ((FFL.Entailment.FiniteContext.of' k) ⨀ FFL.Entailment.FiniteContext.by_axm₀)) ⨀ FFL.Entailment.FiniteContext.by_axm₁
  · rcases isRel_iff_LOR.mp hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    let a : Bootstrapping.Semiterm V ℒₒᵣ 1 := ⟨v.[0], hv.nth (show (0 : V) < 2 by simp)⟩ <;>
    let b : Bootstrapping.Semiterm V ℒₒᵣ 1 := ⟨v.[1], hv.nth (show (1 : V) < 2 by simp [one_lt_two])⟩
    · have hp : p = Bootstrapping.Semiterm.notEquals a b := by
        ext; rw [hpe]; simp [a, b, qqNEQ, vec2_eq' hv.lh, Bootstrapping.Semiterm.notEquals]; rfl
      subst hp
      unfold subF
      simp only [Arithmetic.substs_notEquals, jt_notEquals]
      apply imp_all!
      have k := atom_eq hF e t a b
      simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_imp,
        Bootstrapping.Semiformula.substs_imp, Bootstrapping.Semiformula.shift_neg,
        Bootstrapping.Semiformula.substs_neg] at k ⊢
      apply FFL.Entailment.FiniteContext.deduct'
      apply FFL.Entailment.FiniteContext.deduct
      exact (FFL.Entailment.contra (FFL.Entailment.C_of_E_mpr ((FFL.Entailment.FiniteContext.of' k) ⨀ FFL.Entailment.FiniteContext.by_axm₀))) ⨀ FFL.Entailment.FiniteContext.by_axm₁
    · have hp : p = Bootstrapping.Semiterm.notLessThan a b := by
        ext; rw [hpe]; simp [a, b, qqNLT, vec2_eq' hv.lh, Bootstrapping.Semiterm.notLessThan]; rfl
      subst hp
      unfold subF
      simp only [Arithmetic.substs_notLessThan, jt_notLessThan]
      apply imp_all!
      have k := atom_lt hF e t a b
      simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_imp,
        Bootstrapping.Semiformula.substs_imp, Bootstrapping.Semiformula.shift_neg,
        Bootstrapping.Semiformula.substs_neg] at k ⊢
      apply FFL.Entailment.FiniteContext.deduct'
      apply FFL.Entailment.FiniteContext.deduct
      exact (FFL.Entailment.contra (FFL.Entailment.C_of_E_mpr ((FFL.Entailment.FiniteContext.of' k) ⨀ FFL.Entailment.FiniteContext.by_axm₀))) ⨀ FFL.Entailment.FiniteContext.by_axm₁
  · have hp : p = ⊤ := by ext; simp [hpe]
    subst hp
    have h : U.internalize V ⊢ ∀¹ (gr ι e t 🡒 ⊤) := by
      apply TProof.all!
      simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_imp,
        Bootstrapping.Semiformula.substs_imp, Bootstrapping.Semiformula.shift_verum,
        Bootstrapping.Semiformula.substs_verum]
      exact FFL.Entailment.C_of_conseq (𝓢 := (Theory.internalize V U)) FFL.Entailment.verum
    simp only [subF, Bootstrapping.Semiformula.substs_verum, jt_verum]
    exact FFL.Entailment.C_of_conseq (𝓢 := (Theory.internalize V U)) h
  · have hp : p = ⊥ := by ext; simp [hpe]
    subst hp
    simp only [subF, Bootstrapping.Semiformula.substs_falsum, jt_falsum]
    exact (FFL.Entailment.efq (𝓢 := (Theory.internalize V U)) (φ := ∀¹ (gr ι e t 🡒 ⊥)) : Theory.internalize V U ⊢ ⊥ 🡒 ∀¹ (gr ι e t 🡒 ⊥))
  · let Q₁ : Bootstrapping.Semiformula V ℒₒᵣ 1 := ⟨q₁, h₁⟩
    let Q₂ : Bootstrapping.Semiformula V ℒₒᵣ 1 := ⟨q₂, h₂⟩
    have hp : p = Q₁ ⋏ Q₂ := by ext; simp [hpe, Q₁, Q₂]
    have c₁ : formulaComplexity ℒₒᵣ Q₁.val < formulaComplexity ℒₒᵣ p.val := by
      rw [hp]; simp [Q₁, Q₂, h₁.isUFormula, h₂.isUFormula]
    have c₂ : formulaComplexity ℒₒᵣ Q₂.val < formulaComplexity ℒₒᵣ p.val := by
      rw [hp]; simp [Q₁, Q₂, h₁.isUFormula, h₂.isUFormula]
    have i₁ := TProof.shift! (IH Q₁ c₁ e t)
    have i₂ := TProof.shift! (IH Q₂ c₂ e t)
    rw [hp]
    unfold subF at i₁ i₂ ⊢
    simp only [Bootstrapping.Semiformula.substs_and, jt_and]
    apply imp_all!
    have a₁ := all_imp! (T := U.internalize V) ((gr ι e t).shift 🡒 (jt ι e Q₁).shift) (&'0)
    have a₂ := all_imp! (T := U.internalize V) ((gr ι e t).shift 🡒 (jt ι e Q₂).shift) (&'0)
    simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_imp,
      Bootstrapping.Semiformula.substs_imp, Bootstrapping.Semiformula.shift_all,
      Bootstrapping.Semiformula.shift_and, Bootstrapping.Semiformula.substs_and] at i₁ i₂ a₁ a₂ ⊢
    exact prop_and i₁ a₁ i₂ a₂
  · let Q₁ : Bootstrapping.Semiformula V ℒₒᵣ 1 := ⟨q₁, h₁⟩
    let Q₂ : Bootstrapping.Semiformula V ℒₒᵣ 1 := ⟨q₂, h₂⟩
    have hp : p = Q₁ ⋎ Q₂ := by ext; simp [hpe, Q₁, Q₂]
    have c₁ : formulaComplexity ℒₒᵣ Q₁.val < formulaComplexity ℒₒᵣ p.val := by
      rw [hp]; simp [Q₁, Q₂, h₁.isUFormula, h₂.isUFormula]
    have c₂ : formulaComplexity ℒₒᵣ Q₂.val < formulaComplexity ℒₒᵣ p.val := by
      rw [hp]; simp [Q₁, Q₂, h₁.isUFormula, h₂.isUFormula]
    have i₁ := TProof.shift! (IH Q₁ c₁ e t)
    have i₂ := TProof.shift! (IH Q₂ c₂ e t)
    rw [hp]
    unfold subF at i₁ i₂ ⊢
    simp only [Bootstrapping.Semiformula.substs_or, jt_or]
    apply imp_all!
    have a₁ := all_imp! (T := U.internalize V) ((gr ι e t).shift 🡒 (jt ι e Q₁).shift) (&'0)
    have a₂ := all_imp! (T := U.internalize V) ((gr ι e t).shift 🡒 (jt ι e Q₂).shift) (&'0)
    simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_imp,
      Bootstrapping.Semiformula.substs_imp, Bootstrapping.Semiformula.shift_all,
      Bootstrapping.Semiformula.shift_or, Bootstrapping.Semiformula.substs_or] at i₁ i₂ a₁ a₂ ⊢
    exact prop_or i₁ a₁ i₂ a₂
  · have hq2 : IsSemiformula ℒₒᵣ ((2 : ℕ) : V) q := by simpa [one_add_one_eq_two] using hq
    let Q : Bootstrapping.Semiformula V ℒₒᵣ 2 := ⟨q, hq2⟩
    have hp : p = ∀¹ Q := by ext; simp [hpe, Q]
    let Q' : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
      Q.shift.shift.subst ![Bootstrapping.Semiterm.fvar 0, Bootstrapping.Semiterm.bvar 0]
    have c : formulaComplexity ℒₒᵣ Q'.val < formulaComplexity ℒₒᵣ p.val := by
      rw [hp]
      simp only [Q', Bootstrapping.Semiformula.val_substs, Bootstrapping.Semiformula.val_shift,
        Bootstrapping.Semiformula.val_all]
      rw [fomulaComplexity_substs (by simpa using Q.shift.shift.isSemiformula)
        (SemitermVec.isSemitermVec _), formulaComplexity_shift (by simpa using Q.shift.isUFormula),
        formulaComplexity_shift Q.isUFormula, formulaComplexity_all Q.isUFormula]
      simp
    have i := IH Q' c e.shift.shift t.shift.shift
    rw [hp]
    unfold subF at i ⊢
    apply imp_all!
    simp [Bootstrapping.Semiformula.free, jt_subst, SemitermVec.q, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs, Bootstrapping.Semiterm.shift_substs, ← Bootstrapping.Semiterm.bShift_shift_comm, one_add_one_eq_two, num3, num4]
    apply imp_imp_all!
    simp [Bootstrapping.Semiformula.free, jt_subst, SemitermVec.q, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs, Bootstrapping.Semiterm.shift_substs, ← Bootstrapping.Semiterm.bShift_shift_comm, one_add_one_eq_two, num3, num4]
    have hA := all_imp! (T := U.internalize V)
      ((∼tdom ι e ⋎ jt ι e (Q.subst ![Bootstrapping.Semiterm.bvar 0, t.bShift])).shift.shift) (&'0)
    have hi := all_imp! (T := U.internalize V) (gr ι e.shift.shift t.shift.shift 🡒 jt ι e.shift.shift Q') (&'1)
    simp only [Q'] at hi i
    simp [Bootstrapping.Semiformula.free, jt_subst, SemitermVec.q, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs, Bootstrapping.Semiterm.shift_substs, ← Bootstrapping.Semiterm.bShift_shift_comm, one_add_one_eq_two, num3, num4] at hA hi i
    exact prop_all hA i hi
  · have hq2 : IsSemiformula ℒₒᵣ ((2 : ℕ) : V) q := by simpa [one_add_one_eq_two] using hq
    let Q : Bootstrapping.Semiformula V ℒₒᵣ 2 := ⟨q, hq2⟩
    have hp : p = ∃¹ Q := by ext; simp [hpe, Q]
    let Q' : Bootstrapping.Semiformula V ℒₒᵣ 1 :=
      Q.shift.shift.subst ![Bootstrapping.Semiterm.fvar 1, Bootstrapping.Semiterm.bvar 0]
    have c : formulaComplexity ℒₒᵣ Q'.val < formulaComplexity ℒₒᵣ p.val := by
      rw [hp]
      simp only [Q', Bootstrapping.Semiformula.val_substs, Bootstrapping.Semiformula.val_shift,
        Bootstrapping.Semiformula.val_exs]
      rw [fomulaComplexity_substs (by simpa using Q.shift.shift.isSemiformula)
        (SemitermVec.isSemitermVec _), formulaComplexity_shift (by simpa using Q.shift.isUFormula),
        formulaComplexity_shift Q.isUFormula, formulaComplexity_ex Q.isUFormula]
      simp
    have i := IH Q' c e.shift.shift t.shift.shift
    rw [hp]
    unfold subF at i ⊢
    simp [Bootstrapping.Semiformula.free, jt_subst, SemitermVec.q, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs, Bootstrapping.Semiterm.shift_substs, ← Bootstrapping.Semiterm.bShift_shift_comm, one_add_one_eq_two, num3, num4]
    apply exs_imp!
    simp [Bootstrapping.Semiformula.free, jt_subst, SemitermVec.q, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs, Bootstrapping.Semiterm.shift_substs, ← Bootstrapping.Semiterm.bShift_shift_comm, one_add_one_eq_two, num3, num4]
    apply imp_all!
    simp [Bootstrapping.Semiformula.free, jt_subst, SemitermVec.q, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs, Bootstrapping.Semiterm.shift_substs, ← Bootstrapping.Semiterm.bShift_shift_comm, one_add_one_eq_two, num3, num4]
    refine imp_exs_of₂! (&'1) ?_
    simp [Bootstrapping.Semiformula.free, jt_subst, SemitermVec.q, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs, Bootstrapping.Semiterm.shift_substs, ← Bootstrapping.Semiterm.bShift_shift_comm, one_add_one_eq_two, num3, num4]
    have hi := all_imp! (T := U.internalize V) (gr ι e.shift.shift t.shift.shift 🡒 jt ι e.shift.shift Q') (&'0)
    simp only [Q'] at hi i
    simp [Bootstrapping.Semiformula.free, jt_subst, SemitermVec.q, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs, Bootstrapping.Semiterm.shift_substs, ← Bootstrapping.Semiterm.bShift_shift_comm, one_add_one_eq_two, num3, num4] at hi i
    exact prop_exs i hi

end

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.ExStep (from ProofSources/Internal/Arith/ExStep.lean) -/
section
/-! # The existential step

With the template facts, `U` proves `J (p[t]) → J (∃p)` for every formula `p`
with one bound variable and every term `t`: take a value `x` of `t` (totality),
transport `J (p[t])` to `J p (x)` (`formula_subst`), and use that `x` is in the
domain. This discharges `ExStep`, so internal `T`-refutations become internal
`U`-refutations (`provable_falsum`). -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := ℒₛₑₜ)

variable {ι : Interp} {U : Theory ℒₛₑₜ} [U.Δ₁]

lemma tdom_all (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ) :
    U.internalize V ⊢ ∀¹ (tdom ι (n := 0) e) := by
  have h := TProof.specialize! (by simpa using internal_provable_of_outer_provable (V := V) hF.dom_all) e
  simpa [tdom, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb, SemitermVec.q,
    Semiformula.substs_substs, Bootstrapping.Semiformula.substs_substs, Matrix.vecHead,
    Matrix.vecTail] using h

lemma prop_final {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}
    {g a p b d x : Bootstrapping.Formula V L}
    (s : T ⊢ a 🡒 p) (i : T ⊢ p 🡒 g 🡒 b) (hd : T ⊢ d) (e : T ⊢ d ⋏ b 🡒 x) :
    T ⊢ g 🡒 a 🡒 x := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  have hP : [a, g] ⊢[T] a := Entailment.FiniteContext.by_axm₀
  have hQ : [a, g] ⊢[T] g := Entailment.FiniteContext.by_axm (by simp)
  have hp := (Entailment.FiniteContext.of' s) ⨀ hP
  have hb := ((Entailment.FiniteContext.of' i) ⨀ hp) ⨀ hQ
  exact (Entailment.FiniteContext.of' e) ⨀ (Entailment.K_intro (Entailment.FiniteContext.of' hd) hb)

theorem ex_step_typed (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ)
    (t : Bootstrapping.Term V ℒₒᵣ) (p : Bootstrapping.Semiformula V ℒₒᵣ 1) :
    U.internalize V ⊢ jt ι e (p.subst ![t]) 🡒 jt ι e (∃¹ p) := by
  have key : U.internalize V ⊢ ∃¹ gr ι e t 🡒 jt ι e (p.subst ![t]) 🡒 jt ι e (∃¹ p) := by
    apply exs_imp!
    have s := TProof.shift! (formula_subst hF e t p)
    have i := all_imp! (T := U.internalize V) (gr ι e.shift t.shift 🡒 jt ι e.shift p.shift) (&'0)
    have hd := TProof.specialize! (tdom_all hF (V := V) e.shift) (&'0)
    have ee := imp_exs! (T := U.internalize V) (tdom ι e.shift ⋏ jt ι e.shift p.shift) (&'0)
    unfold subF at s
    simp only [jt_exs, Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_exs,
      Bootstrapping.Semiformula.shift_all, Bootstrapping.Semiformula.shift_and,
      Bootstrapping.Semiformula.substs_imp, Bootstrapping.Semiformula.substs_and,
      Bootstrapping.Semiformula.free, gr_shift, jt_shift, tdom_shift, tdom_subst] at s i hd ee ⊢
    exact prop_final s i hd ee
  exact key ⨀ (by simpa [totF] using ttot hF e t)

theorem ex_step (hF : InterpFacts ι U) : ExStep ι U V := by
  intro ε p t he hp ht
  let E : Bootstrapping.Term V ℒₛₑₜ := ⟨ε, by simpa using he⟩
  let P : Bootstrapping.Semiformula V ℒₒᵣ 1 := ⟨p, by simpa using hp⟩
  let T : Bootstrapping.Term V ℒₒᵣ := ⟨t, by simpa using ht⟩
  obtain ⟨d⟩ := ex_step_typed hF E T P
  have d₁ : U.internalize V ⊢!ᵈᵉʳ
      insert (∼jt ι E (P.subst ![T]) ⋎ jt ι E (∃¹ P)) ∅ := by
    rw [← Bootstrapping.Semiformula.imp_def]; exact d
  have := TDerivation.toDerivable (TDerivation.orInv d₁)
  simp [E, P, T, substs1, emptyset_def, J_exs hp.isUFormula, bs_closed he] at this ⊢
  exact this

/-- Stage one: an internal refutation of `T` gives a `U`-derivation of `¬ Mark &x`, when `U`
derives the translated axioms of `T` from the marker and proves the template facts. -/
theorem stage_one (T : ArithmeticTheory) [T.Δ₁] (hF : InterpFacts ι U) (hT : AxStep ι T U V)
    (h : Bootstrapping.Provable T (^⊥ : V)) :
    ∃ x : V, Derivable U (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι (^&x))) (0 : V)) :=
  refutation_jset ι T U hT (ex_step hF) h

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.Closing (from ProofSources/Internal/Arith/Closing.lean) -/
section
/-! # Closing off the marker

`stage_one` leaves a `U`-derivation of `¬Mark &x`. A one-formula sequent `{shift θ}` gives
`{θ}` (quantify the unused variable vacuously, then instantiate), so `¬Mark &x` descends to
`¬Mark &0`; then `∀e ¬Mark e` and the axiom `∃e Mark e` refute `U`. -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma subst_closed_fml {p m u : V} (hp : IsFormula ℒₛₑₜ p) (hu : IsSemitermVec ℒₛₑₜ 1 m u) :
    subst ℒₛₑₜ u p = p := by
  have e0 : subst ℒₛₑₜ 0 p = p := subst_eq_self hp (by simp) (by simp)
  calc subst ℒₛₑₜ u p = subst ℒₛₑₜ u (subst ℒₛₑₜ 0 p) := by rw [e0]
    _ = subst ℒₛₑₜ (termSubstVec ℒₛₑₜ 0 u 0) p := substs_substs hp hu (by simp)
    _ = p := by simp [e0]

lemma singleton_formulaSet {p : V} (hp : IsFormula ℒₛₑₜ p) : IsFormulaSet ℒₛₑₜ (insert p (0 : V)) := by
  intro y hy
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · exact hp
  · simp at hy

lemma setShift_zero : setShift ℒₛₑₜ (0 : V) = 0 :=
  mem_ext fun y => by simp [mem_setShift_iff]

variable {U : Theory ℒₛₑₜ} [U.Δ₁]

/-- `{shift θ}` gives `{θ}`. -/
lemma unshift₁ {θ : V} (hθ : IsFormula ℒₛₑₜ θ) (h : Derivable U (insert (shift ℒₛₑₜ θ) (0 : V))) :
    Derivable U (insert θ (0 : V)) := by
  have h1 : IsSemiformula ℒₛₑₜ 1 θ := semiformula_mono hθ (by simp)
  have hw : IsSemitermVec ℒₛₑₜ 1 0 (^&0 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]; simp
  have hfree : free ℒₛₑₜ θ = shift ℒₛₑₜ θ := by
    rw [free, substs1]; exact subst_closed_fml hθ.shift hw
  have hall : Derivable U (insert (^∀ θ) (0 : V)) :=
    Derivable.all h1 (by simpa [hfree, setShift_zero] using h)
  have hn : IsFormula ℒₛₑₜ (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ θ) := IsSemiformula.neg_iff.mpr hθ
  have hsub : substs1 ℒₛₑₜ (^&0) (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ θ) = FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ θ := by
    rw [substs1]; exact subst_closed_fml hn hw
  have hS : IsFormulaSet ℒₛₑₜ (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ θ) (insert θ (0 : V))) := by
    intro y hy
    rcases mem_bitInsert_iff.mp hy with rfl | hy
    · exact hn
    · exact singleton_formulaSet hθ y hy
  have hd : Derivable U (insert (^∃ (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ θ)) (insert θ (0 : V))) :=
    Derivable.exs (t := ^&0) (IsSemiformula.neg_iff.mpr h1) (by simp) (by
      rw [hsub]; exact Derivable.em hS θ (mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inl rfl))))
        (mem_bitInsert_iff.mpr (Or.inl rfl)))
  have hS₂ : IsFormulaSet ℒₛₑₜ (insert (^∀ θ) (insert θ (0 : V))) := by
    intro y hy
    rcases mem_bitInsert_iff.mp hy with rfl | hy
    · simpa using h1
    · exact singleton_formulaSet hθ y hy
  refine Derivable.cut (^∀ θ) (Derivable.wk hS₂ ?_ hall) (by simpa [h1.isUFormula] using hd)
  intro y hy
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · simp
  · simp at hy

end

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ι : Interp)
variable {U : Theory ℒₛₑₜ} [U.Δ₁]

lemma markAt_free : free ℒₛₑₜ (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι (^#0 : V))) = FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι (^&0 : V)) := by
  have hm : IsSemiformula ℒₛₑₜ 1 (markAt ι (^#0 : V)) := markAt_semiformula ι (by simp)
  have h1 : IsSemiformula ℒₛₑₜ 1 (tq ι.mark : V) := by simpa using tq_semiformula (V := V) ι.mark
  have hw : IsSemitermVec ℒₛₑₜ 1 0 (^&0 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]; simp
  have hw₁ : IsSemitermVec ℒₛₑₜ 1 1 (^#0 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]; simp
  have e1 : shift ℒₛₑₜ (markAt ι (^#0 : V)) = markAt ι (^#0 : V) := by
    rw [shift_markAt ι (show IsSemiterm ℒₛₑₜ 1 (^#0 : V) by simp)]; simp
  have e2 : subst ℒₛₑₜ (^&0 ∷ (0 : V)) (markAt ι (^#0 : V)) = markAt ι (^&0 : V) := by
    unfold markAt
    rw [substs_substs h1 hw hw₁, show (1 : V) = 0 + 1 by simp,
      termSubstVec_cons (by simp) (by simp)]
    simp
  rw [free, substs1, shift_neg hm, e1, substs_neg hm hw, e2]

/-- `¬Mark &x` descends to `¬Mark &0`. -/
lemma mark_descend : ∀ x : V, Derivable U (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι (^&x))) (0 : V)) →
    Derivable U (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι (^&0 : V))) (0 : V)) := by
  have hP : 𝚷ᴬ_[1 + 1]-Predicate (fun x : V => Derivable U (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι (^&x))) (0 : V)) →
      Derivable U (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι (^&0 : V))) (0 : V))) := by
    have : 𝚺ᴬ_[1 + 1]-Predicate (Derivable (V := V) U) := .of_lt Derivable.definable (by simp)
    have : 𝚷ᴬ_[1 + 1]-Predicate (Derivable (V := V) U) := .of_lt Derivable.definable (by simp)
    aesop (config := { terminal := true }) (rule_sets := [Definability])
  refine InductionOnHierarchy.succ_induction_sigma 𝚷 (1 + 1) hP (fun h => h) ?_
  intro x ih h
  apply ih
  have hm : IsFormula ℒₛₑₜ (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι (^&x))) :=
    IsSemiformula.neg_iff.mpr (markAt_semiformula ι (by simp))
  refine unshift₁ hm ?_
  rw [shift_neg (markAt_semiformula ι (m := 0) (by simp)), shift_markAt ι (m := 0) (show IsSemiterm ℒₛₑₜ 0 (^&x : V)
    by simp)]
  simpa using h

/-- With the axiom `∃e Mark e`, `¬Mark &x` refutes `U`. -/
theorem refute_of_mark {x : V} (hM : ^∃ (markAt ι (^#0 : V)) ∈ U.Δ₁Class)
    (h : Derivable U (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι (^&x))) (0 : V))) :
    Bootstrapping.Provable U (^⊥ : V) := by
  have h₀ := mark_descend ι x h
  have hm1 : IsSemiformula ℒₛₑₜ 1 (markAt ι (^#0 : V)) := markAt_semiformula ι (by simp)
  have hall : Derivable U (insert (^∀ (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι (^#0 : V)))) (0 : V)) :=
    Derivable.all (IsSemiformula.neg_iff.mpr hm1) (by simpa [markAt_free, setShift_zero] using h₀)
  have hex : Derivable U (insert (^∃ (markAt ι (^#0 : V))) (0 : V)) :=
    Derivable.by_axm (singleton_formulaSet (by simpa using hm1)) _ (by simp) hM
  have h₂ : Derivable U (0 : V) :=
    Derivable.cut (^∀ (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι (^#0 : V)))) (by simpa using hall)
      (by simpa [hm1.isUFormula] using hex)
  refine (internal_provable_iff_internal_derivable).mpr
    (Derivable.wk (singleton_formulaSet (by simp)) (fun y hy => by simp at hy) h₂)

/-- Stage one, closed: an internal refutation of `T` gives an internal refutation of `U`. -/
theorem stage_one_bot {U : Theory ℒₛₑₜ} [U.Δ₁] (T : ArithmeticTheory) [T.Δ₁]
    (hF : InterpFacts ι U) (hT : AxStep ι T U V)
    (hM : ^∃ (markAt ι (^#0 : V)) ∈ U.Δ₁Class) (h : Bootstrapping.Provable T (^⊥ : V)) :
    Bootstrapping.Provable U (^⊥ : V) := by
  obtain ⟨x, hx⟩ := stage_one T hF hT h
  exact refute_of_mark ι hM hx

end

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.AxStep (from ProofSources/Internal/Arith/AxStep.lean) -/
section
/-! # Translated axioms from marker-closed axioms

The axiom of `U` for an axiom `σ` of `T` is `∀e (Mark e → Ĵσ)`, where `Ĵσ = J ι (#0) 1 σ`
translates `σ` with the marker as a bound variable. Instantiating `e` by a free-variable
marker `ε` gives `¬Mark ε ∨ J ι ε 0 σ` (`J_subst` on the marker slot). With Craig padding
`σ ⋏ ⊤ⁿ` the padding translates to `⊤ⁿ`, which is derivable. -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

/-- The marker-closed translation of a sentence. -/
noncomputable def jhat (σ : V) : V := J ι (^#0) 1 σ

/-- The axiom of `U` for `σ`: `∀e (Mark e → Ĵσ)`. -/
noncomputable def kax (σ : V) : V := ^∀ FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (markAt ι (^#0)) (jhat ι σ)

lemma subst_closed_lor {p m u : V} (hp : IsFormula ℒₒᵣ p) (hu : IsSemitermVec ℒₒᵣ 1 m u) :
    subst ℒₒᵣ u p = p := by
  have e0 : subst ℒₒᵣ 0 p = p := subst_eq_self hp (by simp) (by simp)
  calc subst ℒₒᵣ u p = subst ℒₒᵣ u (subst ℒₒᵣ 0 p) := by rw [e0]
    _ = subst ℒₒᵣ (termSubstVec ℒₒᵣ 0 u 0) p := substs_substs hp hu (by simp)
    _ = p := by simp [e0]

lemma vec_closed {ε : V} (he : IsSemiterm ℒₛₑₜ 0 ε) : IsSemitermVec ℒₛₑₜ 1 0 (ε ∷ (0 : V)) := by
  rw [show (1 : V) = 0 + 1 by simp]; simp [he]

lemma vec_closed_lor {ε : V} (he : IsSemiterm ℒₛₑₜ 0 ε) : IsSemitermVec ℒₒᵣ 1 0 (ε ∷ (0 : V)) := by
  rcases set_term_cases.mp he with ⟨z, hz, _⟩ | ⟨x, rfl⟩
  · simp at hz
  · rw [show (1 : V) = 0 + 1 by simp]; simp

lemma varVec_closed {ε : V} (he : IsSemiterm ℒₛₑₜ 0 ε) : VarVec 1 (ε ∷ (0 : V)) :=
  varVec_of_set (vec_closed he)

lemma jhat_subst {σ ε : V} (hσ : IsFormula ℒₒᵣ σ) (he : IsSemiterm ℒₛₑₜ 0 ε) :
    subst ℒₛₑₜ (ε ∷ (0 : V)) (jhat ι σ) = J ι ε 0 σ := by
  have hσ1 : IsSemiformula ℒₒᵣ 1 σ := ⟨hσ.isUFormula, le_trans hσ.bv_le (by simp)⟩
  have h := J_subst ι 1 σ hσ1 (^#0) (by simp) 0 (ε ∷ 0) (vec_closed_lor he) (varVec_closed he)
  rw [subst_closed_lor hσ (vec_closed_lor he)] at h
  simpa [jhat] using h.symm

lemma markAt_subst {ε : V} (he : IsSemiterm ℒₛₑₜ 0 ε) :
    subst ℒₛₑₜ (ε ∷ (0 : V)) (markAt ι (^#0)) = markAt ι ε := by
  have h1 : IsSemiformula ℒₛₑₜ 1 (tq ι.mark : V) := by simpa using tq_semiformula (V := V) ι.mark
  have hw₁ : IsSemitermVec ℒₛₑₜ 1 1 (^#0 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]; simp
  unfold markAt
  rw [substs_substs h1 (vec_closed he) hw₁, show (1 : V) = 0 + 1 by simp,
    termSubstVec_cons (by simp) (by simp)]
  simp

lemma jhat_semiformula {σ : V} (hσ : IsFormula ℒₒᵣ σ) : IsSemiformula ℒₛₑₜ 1 (jhat ι σ) :=
  J_semiformula ι 1 σ ⟨hσ.isUFormula, le_trans hσ.bv_le (by simp)⟩ _ (by simp)

/-- `⊤ⁿ` translates to itself. -/
lemma J_verums (ε n : V) : ∀ k : V, J ι ε n (qqVerums k) = qqVerums k := by
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · simp
  · rename_i k ih
    have hv : IsUFormula ℒₒᵣ (qqVerums k) := (IsSemiformula.qqVerums (n := 0) k).isUFormula
    rw [qqVerums_succ, J_and (IsUFormula.verum (L := ℒₒᵣ)) hv, J_verum, ih]

end

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ι : Interp)
variable {U : Theory ℒₛₑₜ} [U.Δ₁]

lemma pair_formulaSet {a b : V} (ha : IsFormula ℒₛₑₜ a) (hb : IsFormula ℒₛₑₜ b) :
    IsFormulaSet ℒₛₑₜ (insert a (insert b (0 : V))) := by
  intro y hy
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · exact ha
  · exact singleton_formulaSet hb y hy

/-- From a derivation of `∀e (Mark e → Ĵσ)` in context, `U` derives `¬Mark ε ∨ J ε σ`. -/
theorem derivable_of_kax' {σ ε : V} (hσ : IsFormula ℒₒᵣ σ) (he : IsSemiterm ℒₛₑₜ 0 ε)
    (d₁ : Derivable U (insert (kax ι σ) (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι ε))
      (insert (J ι ε 0 σ) (0 : V))))) :
    Derivable U (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι ε)) (insert (J ι ε 0 σ) (0 : V))) := by
  have hm1 : IsSemiformula ℒₛₑₜ 1 (markAt ι (^#0 : V)) := markAt_semiformula ι (by simp)
  have hj1 := jhat_semiformula ι hσ
  have hφ : IsSemiformula ℒₛₑₜ 1 (FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (markAt ι (^#0)) (jhat ι σ)) := by simp [hm1, hj1]
  have hM : IsFormula ℒₛₑₜ (markAt ι ε) := markAt_semiformula ι he
  have hJ : IsFormula ℒₛₑₜ (J ι ε 0 σ) := J_semiformula ι 0 σ hσ ε he
  have hS : IsFormulaSet ℒₛₑₜ (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι ε)) (insert (J ι ε 0 σ) (0 : V))) :=
    pair_formulaSet (IsSemiformula.neg_iff.mpr hM) hJ
  have hsub : substs1 ℒₛₑₜ ε (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (markAt ι (^#0)) (jhat ι σ))) =
      markAt ι ε ^⋏ FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (J ι ε 0 σ) := by
    rw [substs1, substs_neg hφ (vec_closed he), FFL.FirstOrder.Arithmetic.Bootstrapping.imp, substs_or (by simp [hm1.isUFormula])
      hj1.isUFormula, substs_neg hm1 (vec_closed he), markAt_subst ι he, jhat_subst ι hσ he]
    simp [hM.isUFormula, hJ.isUFormula, hM.isUFormula.neg_neg]
  -- its negation is refuted by instantiating at `ε`
  have d₂ : Derivable U (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (kax ι σ)) (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι ε))
      (insert (J ι ε 0 σ) (0 : V)))) := by
    have hnk : FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (kax ι σ) = ^∃ FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (markAt ι (^#0)) (jhat ι σ)) := by
      simp [kax, hφ.isUFormula]
    rw [hnk]
    refine Derivable.exs (t := ε) (IsSemiformula.neg_iff.mpr hφ) (by simpa using he) ?_
    rw [hsub]
    have hS₂ : IsFormulaSet ℒₛₑₜ (insert (markAt ι ε ^⋏ FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (J ι ε 0 σ))
        (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι ε)) (insert (J ι ε 0 σ) (0 : V)))) := by
      intro y hy
      rcases mem_bitInsert_iff.mp hy with rfl | hy
      · simp [hM, hJ]
      · exact hS y hy
    refine Derivable.and_m (p := markAt ι ε) (q := FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (J ι ε 0 σ)) (by simp) ?_ ?_
    · refine Derivable.em ?_ (markAt ι ε) (by simp) (by simp)
      intro y hy
      rcases mem_bitInsert_iff.mp hy with rfl | hy
      · exact hM
      · exact hS₂ y hy
    · refine Derivable.em ?_ (J ι ε 0 σ) (by simp) (by simp [hJ.isUFormula.neg_neg])
      intro y hy
      rcases mem_bitInsert_iff.mp hy with rfl | hy
      · exact IsSemiformula.neg_iff.mpr hJ
      · exact hS₂ y hy
  exact Derivable.cut (kax ι σ) d₁ d₂

lemma kax_formula {σ : V} (hσ : IsFormula ℒₒᵣ σ) : IsFormula ℒₛₑₜ (kax ι σ) := by
  have hm1 : IsSemiformula ℒₛₑₜ 1 (markAt ι (^#0 : V)) := markAt_semiformula ι (by simp)
  have hj1 := jhat_semiformula ι hσ
  have hφ : IsSemiformula ℒₛₑₜ 1 (FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (markAt ι (^#0)) (jhat ι σ)) := by simp [hm1, hj1]
  simpa [kax] using hφ

/-- From the axiom `∀e (Mark e → Ĵσ)`, `U` derives `¬Mark ε ∨ J ε σ`. -/
theorem derivable_of_kax {σ ε : V} (hσ : IsFormula ℒₒᵣ σ) (he : IsSemiterm ℒₛₑₜ 0 ε)
    (hK : kax ι σ ∈ U.Δ₁Class) :
    Derivable U (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι ε)) (insert (J ι ε 0 σ) (0 : V))) := by
  have hM : IsFormula ℒₛₑₜ (markAt ι ε) := markAt_semiformula ι he
  have hJ : IsFormula ℒₛₑₜ (J ι ε 0 σ) := J_semiformula ι 0 σ hσ ε he
  have hS : IsFormulaSet ℒₛₑₜ (insert (FFL.FirstOrder.Arithmetic.Bootstrapping.neg ℒₛₑₜ (markAt ι ε)) (insert (J ι ε 0 σ) (0 : V))) :=
    pair_formulaSet (IsSemiformula.neg_iff.mpr hM) hJ
  refine derivable_of_kax' ι hσ he (Derivable.by_axm ?_ _ (by simp) hK)
  intro y hy
  rcases mem_bitInsert_iff.mp hy with rfl | hy
  · exact kax_formula ι hσ
  · exact hS y hy

end

end ZF209.Internal.Arith
end

section
/-! unit: Halting.Theories (from ProofSources/Halting/Theories.lean) -/
section
/-! # The theories `T` and `U`

* `T ι` (arithmetic): axioms `σ ⋏ ⊤ⁿ` where `n` is a C-trace of `chiS 0 (kax σ)`, i.e. of the
  translation of `∀e (Mark e → Ĵσ)`.
* `U ι` (set language): axioms `θ ⋏ ⊤ⁿ` where `n` is a C-trace of `chiS 0 θ` (everything C
  proves, Craig-padded).

Both are Δ1 by `craigTheory_delta1`. -/
namespace ZF209.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ZF209.Internal.Arith

/-- The identity code function. -/
def idFn : CodeFn where
  graph := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)])
  f _ _ _ := id
  defined _ _ _ := .mk fun v => by simp

noncomputable def kaxDef (ι : Interp) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((markAtDef ι) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((JDef ι) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((impGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))

/-- The code function `σ ↦ ⌜∀e (Mark e → Ĵσ)⌝`. -/
noncomputable def kaxFn (ι : Interp) : CodeFn where
  graph := kaxDef ι
  f _ _ _ := kax ι
  defined _ _ _ := .mk fun v => by
    simp [kaxDef, kax, jhat, (markAt_defined ι).iff, (J_defined ι).iff, imp.defined.iff]

variable (ι : Interp)

/-- The arithmetic theory: Craig-padded sentences whose marker translation C proves. -/
noncomputable def theoryT : ArithmeticTheory := craigTheory ℒₒᵣ (kaxFn ι)

noncomputable instance theoryT_delta1 : (theoryT ι).Δ₁ := craigTheory_delta1 ℒₒᵣ (kaxFn ι)

/-- The marker axiom `∃e Mark e`. -/
def markAx : Sentence ℒₛₑₜ := ∃¹ ι.mark

/-- The set-language theory: Craig-padded C-theorems. -/
noncomputable def theoryU : Theory ℒₛₑₜ := craigTheory ℒₛₑₜ idFn

noncomputable instance theoryU_delta1 : theoryU.Δ₁ := craigTheory_delta1 ℒₛₑₜ idFn

end ZF209.Halting
end

section
/-! unit: ModelCommandSemantics (from ProofSources/ModelCommandSemantics.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
structure Store (M : Type*) where
 t : M
 w : M
 d : M
 h : M
inductive Command (M : Type*) where
 | shift
 | mp (x:M)
 | ax (a x y:M)
noncomputable def gate (a d h:M) : M := if a≠d ∧ a≠h then t330 a d h else 0
noncomputable def heads (a d h oldd oldh:M) : List M :=
 [t323 a d h,t324 a d h,t325 a d h,t326 a d h,t327 a d h,t328 a d h,t329 a d h oldd,t322 oldd oldh]
noncomputable def modelCommandEval : Command M → Store M → Option (Store M)
 | .shift,s => if s.t+s.h=1 then none else some ⟨s.h,modelUnpairRight s.w,s.d,modelUnpairLeft s.w⟩
 | .mp x,s => let v:=s.d+x
   if t299 s.t v=s.h then some ⟨v,modelCantor 0 s.w,v,0⟩ else some ⟨0,s.w,v,0⟩
 | .ax a x y,s => some ⟨gate a (s.d+x) (s.h+y),
   (heads a (s.d+x) (s.h+y) s.d s.h ++ [s.t]).foldr modelCantor s.w,0,0⟩
/-- Only external FINITE automated lists. Not an internal nonstandard-length evaluator. -/
noncomputable def modelCommandsEval : List (Command M) → Store M → Option (Store M)
 | [],s => some s
 | c::cs,s => (modelCommandEval c s).bind (modelCommandsEval cs)
lemma modelImp_value (a b:M) : t299 a b=4*modelCantor a b := by
 simp [t299,t45,t33,t32,t31,t30,t29,t28,literalPair_modelCantor]; norm_num
lemma modelAll_value (i a:M) : t322 i a=4*modelCantor a i+2 := by
 simp [t322,t44,t45,t33,t32,t31,t30,t29,t28,literalPair_modelCantor]; norm_num
lemma four_mul_ne_one (x:M) : 4*x≠1 := by
 intro h
 by_cases hx:x=0
 · simp [hx] at h
 · have hx1 : 1≤x := by simpa using (succ_le_iff_lt.mpr (pos_iff_ne_zero.mpr hx))
   have hh : (4:M)≤4*x := by simpa using mul_le_mul_of_nonneg_left hx1 (by simp : (0:M)≤4)
   rw [h] at hh
   norm_num at hh
lemma four_mul_ne_four_add_two (x y:M) : 4*x≠4*y+2 := by
 intro h
 rcases lt_trichotomy x y with hxy|he|hyx
 · have hle : 4*x≤4*y := mul_le_mul_of_nonneg_left (le_of_lt hxy) (by simp)
   rw [h] at hle
   have hh : 4*y<4*y+2 := by simp
   exact (not_le_of_gt hh) hle
 · rw [he] at h
   have hh : 4*y<4*y+2 := by simp
   exact (ne_of_lt hh) h
 · have hh : 4*(y+1)≤4*x := mul_le_mul_of_nonneg_left (succ_le_iff_lt.mpr hyx) (by simp)
   rw [h,mul_add,mul_one] at hh
   have hn : 4*y+2<4*y+4 := by simpa using (show (2:M)<4 from (model_natCast_lt (M:=M) (show (2:Nat)<4 by decide)))
   exact (not_le_of_gt hn) hh
end ZF209.ModelCommands
end

section
/-! unit: ModelMPFormula (from ProofSources/ModelMPFormula.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
/-- Parameter X, input T,W,D,H, then output T,W,D,H. Successful MP always returns.
This is one command on arbitrary model stores, not a nonstandard sequence compiler. -/
def mpFormula : 𝚺ᴬ₁.Semisentence 9 := .mkSigma
 (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 4), (FFL.FirstOrder.Semiterm.bvar 1)]) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 8), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 4), (FFL.FirstOrder.Semiterm.bvar 1)])]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 9), (FFL.FirstOrder.Semiterm.numeral 0)]) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(FFL.FirstOrder.Semiterm.numeral 4), (FFL.FirstOrder.Semiterm.bvar 0)]), (FFL.FirstOrder.Semiterm.bvar 5)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 6), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 4), (FFL.FirstOrder.Semiterm.bvar 1)])]) (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(FFL.FirstOrder.Semiterm.numeral 4), (FFL.FirstOrder.Semiterm.bvar 0)]), (FFL.FirstOrder.Semiterm.bvar 5)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 6), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 7), (FFL.FirstOrder.Semiterm.bvar 3)]))))))))
lemma mpFormula_eval (x t w d h u v e f:M) :
 mpFormula.val.Evalb ![x,t,w,d,h,u,v,e,f] ↔
 modelCommandEval (.mp x) ⟨t,w,d,h⟩ = some ⟨u,v,e,f⟩ := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 simp only [mpFormula,Semiformula.eval_rew]
 simp [Function.comp_def,Empty.eq_elim,Matrix.comp_vecCons',Matrix.empty_eq,hc,numeral_eq_natCast]

 change (e=d+x ∧ f=0 ∧ ((4*modelCantor t (d+x)=h ∧ u=d+x ∧ v=modelCantor 0 w) ∨
   (4*modelCantor t (d+x)≠h ∧ u=0 ∧ v=w))) ↔ _
 by_cases hh : 4*modelCantor t (d+x)=h
 · simp [modelCommandEval,modelImp_value,hh,eq_comm,and_comm,and_left_comm,and_assoc]
 · simp [modelCommandEval,modelImp_value,hh,eq_comm,and_comm,and_left_comm,and_assoc]
end ZF209.ModelCommands
end

section
/-! unit: ModelStoreCode (from ProofSources/ModelStoreCode.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
noncomputable def storeCode (s:Store M) : M := modelCantor s.t (modelCantor s.w (modelCantor s.d s.h))
noncomputable def storeDecode (n:M) : Store M :=
 ⟨modelUnpairLeft n,modelUnpairLeft (modelUnpairRight n),
 modelUnpairLeft (modelUnpairRight (modelUnpairRight n)),
 modelUnpairRight (modelUnpairRight (modelUnpairRight n))⟩
lemma storeDecode_code (s:Store M) : storeDecode (storeCode s)=s := by
 cases s
 simp [storeDecode,storeCode,modelUnpairLeft_pair,modelUnpairRight_pair]
lemma storeCode_injective : Function.Injective (storeCode (M:=M)) := by
 intro a b h
 have hh:=congrArg storeDecode h
 simpa only [storeDecode_code] using hh
/-- Output code followed by the four store fields. -/
def storeGraph : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
 (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (exactCantorGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))
lemma storeGraph_eval (z t w d h:M) : storeGraph.val.Evalb ![z,t,w,d,h] ↔ z=storeCode ⟨t,w,d,h⟩ := by
 have hc (z a b:M) : exactCantorGraph.val.Evalb ![z,a,b] ↔ z=modelCantor a b :=
  graphValue_spec exactCantorGraph exactCantorGraph_total z ![a,b]
 simp [storeGraph,storeCode,Semiformula.eval_rew,Function.comp_def,Empty.eq_elim,
 Matrix.comp_vecCons',Matrix.empty_eq,hc]
end ZF209.ModelCommands
end

section
/-! unit: ModelPushMacro (from ProofSources/ModelPushMacro.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZF209.ModelCommands
open ZF209.MM0ModelReplay ZFR.ArithmeticRepresentation
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
lemma modelCommandsEval_append (xs ys:List (Command M)) (s:Store M) :
 modelCommandsEval (xs++ys) s=(modelCommandsEval xs s).bind (modelCommandsEval ys) := by
 induction xs generalizing s with
 | nil => rfl
 | cons c cs ih => simp only [List.cons_append,modelCommandsEval,Option.bind_assoc,ih]
lemma scaffold8 (g x1 x2 x3 x4 x5 x6 r q t w:M) :
 modelCommandsEval (List.replicate 8 (.shift : Command M))
 ⟨4*g,[4*x1,4*x2,4*x3,4*x4,4*x5,4*x6,4*r,4*q+2,t].foldr modelCantor w,0,0⟩ =
 some ⟨4*r,modelCantor t w,0,4*q+2⟩ := by
 have ez:4*g+0≠(1:M) := by simpa using four_mul_ne_one g
 have e1:(0:M)+4*x1≠1 := by simpa using four_mul_ne_one x1
 have ee (a b:M) : 4*a+4*b≠1 := by rw [←mul_add]; exact four_mul_ne_one _
 simp only [List.replicate_succ,List.replicate_zero,List.foldr_cons,List.foldr_nil,
 modelCommandsEval,modelCommandEval,modelUnpairLeft_pair,modelUnpairRight_pair,
 ez,e1,ee,ite_false,Option.bind_some]
lemma gate_multiple (a d h:M) : ∃q,gate a d h=4*q := by
 unfold gate
 split
 · unfold t330; rw [modelImp_value]; exact ⟨_,rfl⟩
 · exact ⟨0,by simp⟩
lemma h323_multiple (a d h:M) : ∃q,t323 a d h=4*q := by
 unfold t323; rw [modelImp_value]; exact ⟨_,rfl⟩
lemma h324_multiple (a d h:M) : ∃q,t324 a d h=4*q := by
 unfold t324; rw [modelImp_value]; exact ⟨_,rfl⟩
lemma h325_multiple (a d h:M) : ∃q,t325 a d h=4*q := by
 unfold t325; rw [modelImp_value]; exact ⟨_,rfl⟩
lemma h326_multiple (a d h:M) : ∃q,t326 a d h=4*q := by
 unfold t326; rw [modelImp_value]; exact ⟨_,rfl⟩
lemma h327_multiple (a d h:M) : ∃q,t327 a d h=4*q := by
 unfold t327; rw [modelImp_value]; exact ⟨_,rfl⟩
lemma h328_multiple (a d h:M) : ∃q,t328 a d h=4*q := by
 unfold t328; rw [modelImp_value]; exact ⟨_,rfl⟩
lemma h329_multiple (a d h u:M) : ∃q,t329 a d h u=4*q := by
 unfold t329; rw [modelImp_value]; exact ⟨_,rfl⟩
lemma modelAX_shift8 (a x y t w d h:M) :
 modelCommandsEval ([.ax a x y]++List.replicate 8 .shift) ⟨t,w,d,h⟩ =
 some ⟨t329 a (d+x) (h+y) d,modelCantor t w,0,t322 d h⟩ := by
 rw [modelCommandsEval_append]
 change modelCommandsEval (List.replicate 8 .shift) ⟨gate a (d+x) (h+y),
  (heads a (d+x) (h+y) d h++[t]).foldr modelCantor w,0,0⟩=_
 obtain ⟨g,hg⟩:=gate_multiple a (d+x) (h+y)
 obtain ⟨q1,h1⟩:=h323_multiple a (d+x) (h+y)
 obtain ⟨q2,h2⟩:=h324_multiple a (d+x) (h+y)
 obtain ⟨q3,h3⟩:=h325_multiple a (d+x) (h+y)
 obtain ⟨q4,h4⟩:=h326_multiple a (d+x) (h+y)
 obtain ⟨q5,h5⟩:=h327_multiple a (d+x) (h+y)
 obtain ⟨q6,h6⟩:=h328_multiple a (d+x) (h+y)
 obtain ⟨qr,hr⟩:=h329_multiple a (d+x) (h+y) d
 simpa only [heads,hg,h1,h2,h3,h4,h5,h6,hr,modelAll_value,List.cons_append,List.nil_append] using
  scaffold8 g q1 q2 q3 q4 q5 q6 qr (modelCantor h d) t w
/-- Fixed ten-command program, symbolic arbitrary PA-model stores. Not yet coded arbitrary-length traces. -/
lemma modelPUSH_total (t w d h:M) :
 modelCommandsEval (([.ax 0 0 0]++List.replicate 8 .shift)++[.mp 0]) ⟨t,w,d,h⟩ =
 some ⟨0,modelCantor t w,0,0⟩ := by
 rw [modelCommandsEval_append,modelAX_shift8]
 have he:t299 (t329 0 (d+0) (h+0) d) (0+0) ≠ t322 d h := by
  rw [modelImp_value,modelAll_value]
  exact four_mul_ne_four_add_two _ _
 simp only [add_zero] at he
 simp only [Option.bind_some,modelCommandsEval,modelCommandEval,he,ite_false,add_zero]
end ZF209.ModelCommands
end


