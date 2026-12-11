-- Prove2me | Definitions.hex_e7.hex_9c.Def_ZF209Chunk45_g2u
-- name    : ZF209Chunk45_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:02:48.035881+00:00
-- url     : https://prove2.me/theorems/e79c452d-3a9b-5009-8343-fab8f8807913
-- title:
--   ZF209Chunk45_g2u
-- statement:
--   ZF209Chunk45_g2u is a chunk in the ZF209 development, the 45 successor importing only the published Def_ZF209AesopInit and Def_ZF209Chunk44_g2u modules. It develops Tait-style sequent and arithmetic bootstrapping syntax and proof infrastructure.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_1c.hex_cd.Def_ZF209Chunk44_g2u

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
/-! unit: Internal.Tait.Alpha (from ProofSources/Internal/Tait/Alpha.lean) -/
section
/-! # Alpha-equivalence of translations

Translations of the same formula in two different families, at any depths, are
equivalent, provided the labels of the bound-label vector are bound in neither.
Composing two such steps changes the depth within one family. -/
namespace ZF209.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CKernel.Generic

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The labels of `E` are bound in neither translation. -/
def EnvFree (E d f d' f' : V) : Prop := ∀ i < len E, Unbound E.[i] d f ∧ Unbound E.[i] d' f'

instance envFree_definable : 𝚫ᴬ₁-Relation₅ (EnvFree : V → V → V → V → V → Prop) := by
  unfold EnvFree; aesop (config := { terminal := true }) (rule_sets := [Definability])

instance envFree_definable' (Γ m) : Γᴬ_[m + 1]-Relation₅ (EnvFree : V → V → V → V → V → Prop) :=
  envFree_definable.of_deltaOne

lemma unbound_xlab_self (f d : V) : Unbound (xlab f d) (d + 1) f := by
  intro d'' _ hd h
  have := (xlab_inj.mp h).2
  subst this
  exact absurd hd (by simp)

lemma unbound_xlab_other {f f' : V} (h : f ≠ f') (d d₀ : V) : Unbound (xlab f' d) d₀ f := by
  intro d'' _ _ e
  exact h (xlab_inj.mp e).1.symm

lemma EnvSub.head (a b E : V) : EnvSub a b (a ∷ E) (b ∷ E) := by
  refine ⟨by simp, ?_⟩
  intro i _
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp
  · simp

lemma EnvFree.nth_ne {E d f d' f' : V} (h : EnvFree E d f d' f') (i : V) :
    E.[i] ≠ xlab f d ∧ E.[i] ≠ xlab f' d' := by
  by_cases hi : i < len E
  · exact ⟨(h i hi).1.ne le_rfl, (h i hi).2.ne le_rfl⟩
  · rw [nth_lt_len (not_lt.mp hi)]; exact ⟨(xlab_ne_zero _ _).symm, (xlab_ne_zero _ _).symm⟩

/-- The label bound by the other family is foreign to a translation in one family. -/
lemma foreign_cross {E d f d' f' m : V} (hf : f ≠ f') (h : EnvFree E d f d' f') :
    Foreign (xlab f' d') (xlab f d ∷ E) (d + 1) m f := by
  refine ⟨xlab_ne_zero _ _, ?_, ?_, ?_, ?_⟩
  · intro i _
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp only [nth_adjoin_zero, ne_eq, xlab_inj, not_and]
      intro e; exact absurd e hf
    · simpa using (h.nth_ne i).2
  · intro d'' _ _ e; exact hf (xlab_inj.mp e).1.symm
  · intro j _; exact xlab_ne_ylab _ _ _
  · exact ⟨xlab_ne_rlab _ _ _, xlab_ne_rlab _ _ _, xlab_ne_rlab _ _ _⟩

/-- The label bound at depth `d` is foreign to the translation of the body with
another label pushed instead. -/
lemma foreign_self {E d f d' f' m : V} (hf : f ≠ f') (h : EnvFree E d f d' f') :
    Foreign (xlab f d) (xlab f' d' ∷ E) (d + 1) m f := by
  refine ⟨xlab_ne_zero _ _, ?_, ?_, ?_, ?_⟩
  · intro i _
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp only [nth_adjoin_zero, ne_eq, xlab_inj, not_and]
      intro e; exact absurd e.symm hf
    · simpa using (h.nth_ne i).1
  · intro d'' _ hd e
    have := (xlab_inj.mp e).2
    subst this
    exact absurd hd (by simp)
  · intro j _; exact xlab_ne_ylab _ _ _
  · exact ⟨xlab_ne_rlab _ _ _, xlab_ne_rlab _ _ _, xlab_ne_rlab _ _ _⟩

lemma EnvFree.step {E d f d' f' : V} (hf : f ≠ f') (h : EnvFree E d f d' f') :
    EnvFree (xlab f' d' ∷ E) (d + 1) f (d' + 1) f' := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp only [nth_adjoin_zero]
    exact ⟨unbound_xlab_other hf _ _, unbound_xlab_self _ _⟩
  · have hi' : i < len E := by simpa using hi
    simp only [nth_adjoin_succ]
    exact ⟨(h i hi').1.step, (h i hi').2.step⟩

end

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (L : IntLogic V)
open IntLogic

/-- Translations in different families are equivalent. -/
theorem tr_alpha {q : V} (hq : IsUFormula ℒₛₑₜ q) : ∀ E d d' m f f' : V, f ≠ f' →
    EnvFree E d f d' f' → EnvNotRes E →
    L.Pr (ciff (π₁ (tr (pair (E) ((pair (d) ((pair (m) (f)))))) q)) (π₁ (tr (pair (E) ((pair (d') ((pair (m) (f')))))) q))) ∧
      L.Pr (ciff (π₂ (tr (pair (E) ((pair (d) ((pair (m) (f)))))) q)) (π₂ (tr (pair (E) ((pair (d') ((pair (m) (f')))))) q))) := by
  revert q
  apply uformula_induction 𝚷 1 (P := fun q => ∀ E d d' m f f' : V, f ≠ f' →
    EnvFree E d f d' f' → EnvNotRes E →
    L.Pr (ciff (π₁ (tr (pair (E) ((pair (d) ((pair (m) (f)))))) q)) (π₁ (tr (pair (E) ((pair (d') ((pair (m) (f')))))) q))) ∧
      L.Pr (ciff (π₂ (tr (pair (E) ((pair (d) ((pair (m) (f)))))) q)) (π₂ (tr (pair (E) ((pair (d') ((pair (m) (f')))))) q))))
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro k r v hr hv E d d' m f f' _ _ _
    simp only [tr_rel hr hv, penv_mk, poff_mk]
    exact ⟨iff_refl' _, iff_refl' _⟩
  · intro k r v hr hv E d d' m f f' _ _ _
    simp only [tr_nrel hr hv, penv_mk, poff_mk]
    exact ⟨iff_refl' _, iff_refl' _⟩
  · intro E d d' m f f' _ _ _
    simp only [tr_verum]; exact ⟨iff_refl' _, iff_refl' _⟩
  · intro E d d' m f f' _ _ _
    simp only [tr_falsum]; exact ⟨iff_refl' _, iff_refl' _⟩
  · intro p q hp hq ihp ihq E d d' m f f' hf hE hR
    have h₁ := ihp E d d' m f f' hf hE hR; have h₂ := ihq E d d' m f f' hf hE hR
    simp only [tr_and hp hq, posPair, pi₁_pair, pi₂_pair]
    exact ⟨iff_and' h₁.1 h₂.1, iff_neg' (iff_and' h₁.1 h₂.1)⟩
  · intro p q hp hq ihp ihq E d d' m f f' hf hE hR
    have h₁ := ihp E d d' m f f' hf hE hR; have h₂ := ihq E d d' m f f' hf hE hR
    simp only [tr_or hp hq, negPair, pi₁_pair, pi₂_pair]
    exact ⟨iff_neg' (iff_and' h₁.2 h₂.2), iff_and' h₁.2 h₂.2⟩
  · intro p hp ih E d d' m f f' hf hE hR
    have hRx := hR.step (notRes_xlab f d)
    have hRy := hR.step (notRes_xlab f' d')
    have ih' := ih (xlab f' d' ∷ E) (d + 1) (d' + 1) m f f' hf (hE.step hf) hRy
    have hs₁ := tr_sub L hp (xlab f' d') (xlab f d) _ _ (d + 1) m f (EnvSub.head _ _ E)
      (unbound_xlab_other hf _ _) (unbound_xlab_self _ _) (notRes_xlab _ _) (notRes_xlab _ _)
      hRy hRx
    have hs₂ := tr_sub L hp (xlab f d) (xlab f' d') _ _ (d + 1) m f (EnvSub.head _ _ E)
      (unbound_xlab_self _ _) (unbound_xlab_other hf _ _) (notRes_xlab _ _) (notRes_xlab _ _)
      hRx hRy
    have hv₁ := tr_vac L hp _ _ m f _ (foreign_cross (m := m) hf hE)
    have hv₂ := tr_vac L hp _ _ m f _ (foreign_self (m := m) hf hE)
    have hxy : xlab f d ≠ xlab f' d' := fun e => hf (xlab_inj.mp e).1
    have key := iff_trans' (alphaAll hxy (xlab_ne_rlab _ _ _) (xlab_ne_rlab _ _ _) hs₁.1 hs₂.1 hv₁.1 hv₂.1) (iff_all' (xlab f' d') ih'.1)
    simp only [tr_all hp, posPair, pi₁_pair, pi₂_pair, step_mk, pfam_mk, pdep_mk]
    exact ⟨key, iff_neg' key⟩
  · intro p hp ih E d d' m f f' hf hE hR
    have hRx := hR.step (notRes_xlab f d)
    have hRy := hR.step (notRes_xlab f' d')
    have ih' := ih (xlab f' d' ∷ E) (d + 1) (d' + 1) m f f' hf (hE.step hf) hRy
    have hs₁ := tr_sub L hp (xlab f' d') (xlab f d) _ _ (d + 1) m f (EnvSub.head _ _ E)
      (unbound_xlab_other hf _ _) (unbound_xlab_self _ _) (notRes_xlab _ _) (notRes_xlab _ _)
      hRy hRx
    have hs₂ := tr_sub L hp (xlab f d) (xlab f' d') _ _ (d + 1) m f (EnvSub.head _ _ E)
      (unbound_xlab_self _ _) (unbound_xlab_other hf _ _) (notRes_xlab _ _) (notRes_xlab _ _)
      hRx hRy
    have hv₁ := tr_vac L hp _ _ m f _ (foreign_cross (m := m) hf hE)
    have hv₂ := tr_vac L hp _ _ m f _ (foreign_self (m := m) hf hE)
    have hxy : xlab f d ≠ xlab f' d' := fun e => hf (xlab_inj.mp e).1
    have key := iff_trans' (alphaAll hxy (xlab_ne_rlab _ _ _) (xlab_ne_rlab _ _ _) hs₁.2 hs₂.2 hv₁.2 hv₂.2) (iff_all' (xlab f' d') ih'.2)
    simp only [tr_exs hp, negPair, pi₁_pair, pi₂_pair, step_mk, pfam_mk, pdep_mk]
    exact ⟨iff_neg' key, key⟩

end

end ZF209.Internal.Tait
end

section
/-! unit: Internal.Tait.Sequent (from ProofSources/Internal/Tait/Sequent.lean) -/
section
/-! # Translation of sequents

A sequent is a finite set `s` of formula codes. Its translation `seqC s m` is
the disjunction of `chiS m p` over `p ∈ s`, in increasing order of `p`, built by
primitive recursion: `disj s m n` collects the members below `n`, and
`seqC s m = disj s m s`. Introduction, elimination and vacuity hold member by
member. -/
namespace ZF209.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CKernel.Generic

attribute [local instance] Classical.propDecidable

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The translation of a sequent member: empty bound-label vector, depth `0`,
family `0`, free-label offset `m`. -/
noncomputable def chiS (m q : V) : V := π₁ (tr (pair (0) ((pair (0) ((pair (m) (0)))))) q)

end

noncomputable def chiSDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₄Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((Tr.blueprint.result ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (pi₁Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))

namespace Disj

noncomputable def blueprint : PR.Blueprint 2 where
  zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])
  succ := .mkSigma (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 3)]) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (chiSDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (orDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 3)])) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)])))

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma chiS_defined : 𝚺ᴬ₁-Function₂ (chiS : V → V → V) via chiSDef := .mk fun v => by
  simp [chiSDef, chiS, tr_defined.iff]

noncomputable def construction : PR.Construction V blueprint where
  zero _ := 1
  succ v n z := if n ∈ v 0 then cor (chiS (v 1) n) z else z
  zero_defined := .mk fun v => by simp [blueprint]
  succ_defined := .mk fun v => by
    by_cases h : v 2 ∈ v 3 <;> simp [blueprint, h, chiS_defined.iff, cor_defined.iff]

end Disj

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The disjunction of the members of `s` below `n`. -/
noncomputable def disj (s m n : V) : V := Disj.construction.result ![s, m] n

/-- The translation of a sequent. -/
noncomputable def seqC (s m : V) : V := disj s m s

@[simp] lemma disj_zero (s m : V) : disj s m 0 = 1 := by
  simp [disj, Disj.construction]

@[simp] lemma disj_succ (s m n : V) :
    disj s m (n + 1) = if n ∈ s then cor (chiS m n) (disj s m n) else disj s m n := by
  simp [disj, Disj.construction]

instance chiS_definable (Γ m) : Γᴬ_[m + 1]-Function₂ (chiS : V → V → V) :=
  .of_sigmaOne Disj.chiS_defined.to_definable

noncomputable def disjDef : 𝚺ᴬ₁.Semisentence 4 := Disj.blueprint.resultDef

lemma disj_defined : 𝚺ᴬ₁-Function₃ (disj : V → V → V → V) via
    (disjDef.rew (Rew.subst ![#0, #3, #1, #2])) := .mk fun v => by
  have h := (Disj.construction (V := V)).result_defined_iff ![v 0, v 3, v 1, v 2]
  have e : (fun i : Fin 2 => (![v 0, v 3, v 1, v 2] : Fin 4 → V) i.succ.succ) = ![v 1, v 2] := by
    funext i; match i with | 0 => rfl | 1 => rfl
  simp only [disjDef, Bounding.HierarchySymbol.Semiformula.val_rew, Semiformula.eval_rew,
    Function.comp_def]
  simpa [disj, e, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

instance disj_definable (Γ m) : Γᴬ_[m + 1]-Function₃ (disj : V → V → V → V) :=
  .of_sigmaOne disj_defined.to_definable

end

/-! ## Introduction, elimination and vacuity -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (L : IntLogic V)
open IntLogic Logic

lemma disj_intro (s m : V) : ∀ n : V, ∀ p < n, p ∈ s → L.Pr (imp (chiS m p) (disj s m n)) := by
  refine InductionOnHierarchy.succ_induction_sigma 𝚺 1
    (P := fun n => ∀ p < n, p ∈ s → L.Pr (imp (chiS m p) (disj s m n))) ?_ ?_ ?_
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro p hp; simp at hp
  · intro n ih p hp hps
    rw [disj_succ]
    rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hp) with hp | rfl
    · have h := ih p hp hps
      split
      · rw [pr_iff] at *
        have c : L.S.toLogic.Ctx [L.S.imp (chiS m p) (disj s m n)] _ :=
          Ctx.deduction (Ctx.orInr (chiS m n) (.mp Ctx.head (Ctx.head.up _)))
        simpa using (c.cut fun b hb => by rw [List.mem_singleton.mp hb]; exact .thm (by simpa using h)).empty
      · exact h
    · rw [if_pos hps, pr_iff]
      simpa using (Ctx.orInl (S := L.S.toLogic) (Γ := [chiS m p]) (disj s m p) Ctx.head).deduction.empty

lemma disj_elim (s m G : V) : ∀ n : V, (∀ p < n, p ∈ s → L.Pr (imp (chiS m p) G)) →
    L.Pr (imp (disj s m n) G) := by
  refine InductionOnHierarchy.succ_induction_sigma 𝚷 2
    (P := fun n => (∀ p < n, p ∈ s → L.Pr (imp (chiS m p) G)) → L.Pr (imp (disj s m n) G))
    ?_ ?_ ?_
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro _
    rw [disj_zero, pr_iff]
    simpa using L.S.toLogic.explosion G
  · intro n ih h
    have hn := ih (fun p hp hps => h p (lt_trans hp (by simp)) hps)
    rw [disj_succ]
    split
    · rename_i hns
      have hc := h n (by simp) hns
      rw [pr_iff] at *
      have c : L.S.toLogic.Ctx [L.S.or (chiS m n) (disj s m n)] G :=
        Ctx.orElim Ctx.head (.mp Ctx.head (.thm (by simpa using hc)))
          (.mp Ctx.head (.thm (by simpa using hn)))
      simpa using c.deduction.empty
    · exact hn

lemma disj_vac (s m x : V) (hx : x ≠ 0) : ∀ n : V, (∀ p < n, p ∈ s → L.Vac x (chiS m p)) →
    L.Vac x (disj s m n) := by
  refine InductionOnHierarchy.succ_induction_sigma 𝚷 2
    (P := fun n => (∀ p < n, p ∈ s → L.Vac x (chiS m p)) → L.Vac x (disj s m n)) ?_ ?_ ?_
  · simp only [IntLogic.Vac]; aesop (config := { terminal := true }) (rule_sets := [Definability])
  · intro _; rw [disj_zero]; exact vac_bot hx
  · intro n ih h
    have hn := ih (fun p hp hps => h p (lt_trans hp (by simp)) hps)
    rw [disj_succ]
    split
    · rename_i hns
      exact vac_imp (vac_neg (h n (by simp) hns)) hn
    · exact hn

lemma seqC_intro {s m p : V} (hp : p ∈ s) : L.Pr (imp (chiS m p) (seqC s m)) :=
  disj_intro L s m s p (lt_of_mem hp) hp

lemma seqC_elim {s m G : V} (h : ∀ p ∈ s, L.Pr (imp (chiS m p) G)) :
    L.Pr (imp (seqC s m) G) :=
  disj_elim L s m G s (fun p _ hps => h p hps)

lemma seqC_vac {s m x : V} (hx : x ≠ 0) (h : ∀ p ∈ s, L.Vac x (chiS m p)) :
    L.Vac x (seqC s m) :=
  disj_vac L s m x hx s (fun p _ hps => h p hps)

end


section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The translation of a formula without free variables does not depend on the offset. -/
lemma chiS_closed {p : V} (hp : IsUFormula ℒₛₑₜ p) (hs : shift ℒₛₑₜ p = p) :
    ∀ m : V, chiS m p = chiS 0 p := by
  intro m
  induction m using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  · rfl
  · rename_i m ih
    rw [← ih, chiS, chiS, ← tr_shift hp, hs]

end

end ZF209.Internal.Tait
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Theory.lean) -/


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Theory

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- TODO: define predicate `VariableFree` and make `mem_iff`
`∀ φ : Sentence, ℕ ⊧/![⌜φ⌝] ch.val ↔ φ ∈ T` -/
class Δ₁ (T : Theory L) where
  ch : 𝚫ᴬ₁.Semisentence 1
  mem_iff : ∀ φ : Proposition L, ℕ ⊧/![⌜φ⌝] ch.val ↔ ∃ σ ∈ T, φ = σ
  isDelta1 : ch.ProvablyProperOn 𝗜𝚺₁

abbrev Δ₁ch (T : Theory L) [T.Δ₁] : 𝚫ᴬ₁.Semisentence 1 := Δ₁.ch T

variable [L.Primcodable]

class RE (T : Theory L) : Prop where
  re : REPred (· ∈ T)

protected class Primrec (T : Theory L) : Prop where
  primrec : PrimrecPred (· ∈ T)

instance {T : Theory L} [T.Primrec] : T.RE :=
  ⟨Theory.Primrec.primrec.computablePred.to_re⟩

namespace RE

variable {T U : Theory L}

omit [L.LORDefinable] in
lemma add (hT : T.RE) (hU : U.RE) : (T ∪ U).RE :=
  ⟨(REPred.or hT.re hU.re).of_eq fun _ ↦ Iff.rfl⟩

variable [L.DecidableEq]

omit [L.LORDefinable] in
lemma ofFinite (hT : Set.Finite T) : T.RE := by
  constructor;
  simpa using show REPred (· ∈ hT.toFinset) by
    induction hT.toFinset using Finset.induction_on with
    | empty => exact (REPred.const False).of_eq fun _ ↦ by simp
    | @insert σ s _ ih =>
      exact ((PrimrecPred.computablePred
        (Primrec.eq.comp Primrec.id (Primrec.const σ))).to_re.or ih).of_eq fun _ ↦ by simp

end RE

end FFL.FirstOrder.Theory

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

def _root_.FFL.FirstOrder.Theory.Δ₁Class (T : Theory L) [T.Δ₁] : Set V :=
  { φ : V | V ⊧/![φ] T.Δ₁ch.val }

variable {T : Theory L} [T.Δ₁]

instance Δ₁Class.defined : 𝚫ᴬ₁-Predicate[V] (· ∈ T.Δ₁Class) via T.Δ₁ch := .mk <| by
  constructor
  · intro v
    have : V ⊧/![v 0] (Theory.Δ₁.ch T).sigma.val ↔ V ⊧/![v 0] (Theory.Δ₁.ch T).pi.val := by
      have := (consequence_iff (T := 𝗜𝚺₁)).mp
        (Theory.Proof.sound <| FirstOrder.Theory.Δ₁.isDelta1 (T := T)) V inferInstance
      simp [models_iff] at this ⊢
      simpa [Matrix.constant_eq_singleton] using this ![v 0]
    rwa [Matrix.fun_eq_vec_one v]
  · intro v; simp [←Matrix.fun_eq_vec_one, Theory.Δ₁Class]

instance Δ₁Class.definable : 𝚫ᴬ₁-Predicate[V] (· ∈ T.Δ₁Class) := Δ₁Class.defined.to_definable

@[simp] lemma Δ₁Class.proper : T.Δ₁ch.ProperOn V := (Theory.Δ₁.isDelta1 (T := T)).properOn V

@[simp] lemma Δ₁Class.mem_iff_s {φ : Proposition L} : (⌜φ⌝ : V) ∈ T.Δ₁Class ↔ ∃ σ ∈ T, φ = σ :=
  have : V ⊧/![⌜φ⌝] T.Δ₁ch.val ↔ ℕ ⊧/![⌜φ⌝] T.Δ₁ch.val := by
    simpa [Semiformula.coe_quote_eq_quote, Matrix.constant_eq_singleton]
      using FirstOrder.Arithmetic.models_iff_of_Delta1
        (V := V) (σ := T.Δ₁ch) (by simp) (by simp) (e := ![⌜φ⌝])
  Iff.trans this (Theory.Δ₁.mem_iff _)

@[simp] lemma Δ₁Class.mem_iff {φ : Sentence L} : (⌜φ⌝ : V) ∈ T.Δ₁Class ↔ φ ∈ T := by
  simp [Sentence.quote_def, Δ₁Class.mem_iff_s]

@[simp] lemma Δ₁Class.mem_iff' {φ : Sentence L} : V ⊧/![⌜φ⌝] T.Δ₁ch.val ↔ φ ∈ T := Δ₁Class.mem_iff

@[simp] lemma Δ₁Class.mem_iff'_s {φ : Proposition L} :
    V ⊧/![⌜φ⌝] T.Δ₁ch.val ↔ ∃ σ ∈ T, φ = σ := Δ₁Class.mem_iff_s

@[simp] lemma Δ₁Class.mem_iff'' {φ : Sentence L} :
    ((⌜φ⌝ : Bootstrapping.Formula V L).val : V) ∈ T.Δ₁Class ↔ φ ∈ T :=
  Δ₁Class.mem_iff

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder.Theory

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {T U : Theory L}

namespace Δ₁

abbrev add (dT : T.Δ₁) (dU : U.Δ₁) : (T ∪ U).Δ₁ where
  ch := T.Δ₁ch ⋎ U.Δ₁ch
  mem_iff {φ} := by
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Bounding.HierarchySymbol.Semiformula.val_or,
      LogicalConnective.HomClass.map_or,
      FirstOrder.Arithmetic.Bootstrapping.Δ₁Class.mem_iff'_s, LogicalConnective.Prop.or_eq,
      Set.mem_union]
    grind
  isDelta1 :=
    Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
      (fun V _ _ ↦
        Bounding.HierarchySymbol.Semiformula.ProperOn.or (by simp) (by simp))

instance [T.Δ₁] [U.Δ₁] : (T ∪ U).Δ₁ := add inferInstance inferInstance

@[simp] lemma _root_.FFL.FirstOrder.Theory.Δ₁Class.mem_union {V : Type*} [ORingStructure V]
    [T.Δ₁] [U.Δ₁] {p : V} : p ∈ (T ∪ U).Δ₁Class ↔ p ∈ T.Δ₁Class ∨ p ∈ U.Δ₁Class := by
  change V ⊧/![p] (T.Δ₁ch ⋎ U.Δ₁ch).val ↔ _
  simp [Theory.Δ₁Class]

abbrev ofEq (dT : T.Δ₁) (h : T = U) : U.Δ₁ where
  ch := dT.ch
  mem_iff := by rcases h; exact dT.mem_iff
  isDelta1 := by rcases h; exact dT.isDelta1

instance empty : Theory.Δ₁ (∅ : Theory L) where
  ch := ⊥
  mem_iff {ψ} := by simp
  isDelta1 :=
    Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
      (fun V _ _ ↦ by simp)

abbrev singleton (φ : Sentence L) : Theory.Δ₁ {φ} where
  ch := .ofZero (.mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral (Encodable.encode φ))])) _
  mem_iff {ψ} := by simp [Semiformula.quote_eq_encode]
  isDelta1 :=
    Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
      (fun V _ _ ↦ by intro; rfl)

@[simp] lemma singleton_toTDef_ch_val (φ : Sentence L) :
    letI := Δ₁.singleton φ
    ({φ} : Theory L).Δ₁ch.val = (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral (Encodable.encode φ))]) := by rfl

abbrev ofList (l : List (Sentence L)) : Δ₁ {φ | φ ∈ l} :=
  match l with
  |     [] => empty.ofEq (by ext; simp)
  | φ :: l => ((singleton φ).add (ofList l)).ofEq (by ext; simp)

noncomputable abbrev ofFinite (T : Theory L) (h : Set.Finite T) : T.Δ₁ :=
  (ofList h.toFinset.toList).ofEq (by ext; simp)

instance (φ : Sentence L) : Theory.Δ₁ {φ} := singleton φ

instance insert {φ : Sentence L} [d : T.Δ₁] : (insert φ T).Δ₁ :=
  (d.add (singleton φ)).ofEq (by ext; simp)

end Δ₁

end FFL.FirstOrder.Theory
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Proof/Basic.lean) -/


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL

open FirstOrder Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {T U : Theory L} [T.Δ₁] [U.Δ₁]

namespace FirstOrder.Arithmetic.Bootstrapping

variable (L)

def IsFormulaSet (s : V) : Prop := ∀ p ∈ s, IsFormula L p

noncomputable def isFormulaSet : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma (ballIn (FFL.FirstOrder.Semiterm.bvar 0) ((isSemiformula L).sigma ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  (.mkPi (ballIn (FFL.FirstOrder.Semiterm.bvar 0) ((isSemiformula L).pi ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))

variable {L}

namespace IsFormulaSet

section

instance defined : 𝚫ᴬ₁-Predicate[V] IsFormulaSet L via isFormulaSet L := .mk
  ⟨by intro v; simp [isFormulaSet], by intro v; simp [isFormulaSet]; rfl⟩

instance definable : 𝚫ᴬ₁-Predicate[V] IsFormulaSet L := defined.to_definable

instance definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] IsFormulaSet L :=
  .of_deltaOne definable

end

@[simp] lemma empty : IsFormulaSet L (∅ : V) := fun p ↦ by simp

@[simp] lemma singleton {p : V} : IsFormulaSet L ({p} : V) ↔ IsFormula L p := by
  constructor
  · intro h; exact h p (by simp)
  · intro h p; simp only [mem_singleton_iff]
    rintro rfl; exact h

@[simp] lemma insert_iff {p s : V} :
    IsFormulaSet L (insert p s) ↔ IsFormula L p ∧ IsFormulaSet L s := by
  constructor
  · intro h; exact ⟨h p (by simp), fun q hq ↦ h q (by simp [hq])⟩
  · rintro ⟨hp, hs⟩ q; simp only [mem_bitInsert_iff]; rintro (rfl | hqs)
    · exact hp
    · exact hs q hqs

alias ⟨insert, _⟩ := insert_iff

@[simp] lemma union {s₁ s₂ : V} :
    IsFormulaSet L (s₁ ∪ s₂) ↔ IsFormulaSet L s₁ ∧ IsFormulaSet L s₂ :=
  ⟨fun h ↦ ⟨fun p hp ↦ h p (by simp [hp]), fun p hp ↦ h p (by simp [hp])⟩,
   fun h p hp ↦ by
    rcases mem_cup_iff.mp hp with (h₁ | h₂)
    · exact h.1 p h₁
    · exact h.2 p h₂⟩

end IsFormulaSet

variable (L)

lemma setShift_existsUnique (s : V) :
    ∃! t : V, ∀ y, y ∈ t ↔ ∃ x ∈ s, y = shift L x :=
  sigma₁_replacement (by aesop (config := { terminal := true }) (rule_sets := [Definability])) s

noncomputable def setShift (s : V) : V := Classical.choose! (setShift_existsUnique L s)

noncomputable def setShiftGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (ballIn (FFL.FirstOrder.Semiterm.bvar 0) (bexsIn (FFL.FirstOrder.Semiterm.bvar 2) ((shiftGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (ballIn (FFL.FirstOrder.Semiterm.bvar 1) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((shiftGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 2)])))))

variable {L}

section setShift

lemma mem_setShift_iff {s y : V} : y ∈ setShift L s ↔ ∃ x ∈ s, y = shift L x :=
  Classical.choose!_spec (setShift_existsUnique L s) y

lemma IsFormulaSet.setShift {s : V} (h : IsFormulaSet L s) : IsFormulaSet L (setShift L s) := by
  simp only [IsFormulaSet, mem_setShift_iff, forall_exists_index, and_imp]
  rintro _ p hp rfl; exact (h p hp).shift

lemma shift_mem_setShift {p s : V} (h : p ∈ s) : shift L p ∈ setShift L s :=
  mem_setShift_iff.mpr ⟨p, h, rfl⟩

@[simp] lemma IsFormulaSet.setShift_iff {s : V} :
    IsFormulaSet L (Bootstrapping.setShift L s) ↔ IsFormulaSet L s :=
  ⟨by intro h p hp; simpa using h (shift L p) (shift_mem_setShift hp), IsFormulaSet.setShift⟩

@[simp] lemma mem_setShift_union {s t : V} :
    setShift L (s ∪ t) = setShift L s ∪ setShift L t := mem_ext <| by
  simp only [mem_setShift_iff, mem_cup_iff]; intro x
  constructor
  · rintro ⟨z, (hz | hz), rfl⟩
    · left; exact ⟨z, hz, rfl⟩
    · right; exact ⟨z, hz, rfl⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨z, Or.inl hz, rfl⟩
    · exact ⟨z, Or.inr hz, rfl⟩

@[simp] lemma mem_setShift_insert {x s : V} :
    setShift L (insert x s) = insert (shift L x) (setShift L s) := mem_ext <| by
  simp [mem_setShift_iff]

@[simp] lemma setShift_empty : setShift L (∅ : V) = ∅ := mem_ext <| by simp [mem_setShift_iff]
section

private lemma setShift_graph (t s : V) :
    t = setShift L s ↔ (∀ y ∈ t, ∃ x ∈ s, y = shift L x) ∧ (∀ x ∈ s, shift L x ∈ t) := by
  constructor
  · rintro rfl
    constructor
    · intro y hy; exact mem_setShift_iff.mp hy
    · intro x hx; exact mem_setShift_iff.mpr ⟨x, hx, rfl⟩
  · rintro ⟨h₁, h₂⟩
    apply mem_ext; intro y; constructor
    · intro hy; exact mem_setShift_iff.mpr (h₁ y hy)
    · intro hy
      rcases mem_setShift_iff.mp hy with ⟨x, hx, rfl⟩
      exact h₂ x hx

instance setShift.defined : 𝚺ᴬ₁-Function₁[V] setShift L via setShiftGraph L :=
  .mk fun v ↦ by simp [setShiftGraph, setShift_graph]

instance setShift.definable : 𝚺ᴬ₁-Function₁[V] setShift L := setShift.defined.to_definable

end

end setShift

noncomputable def axL (s p : V) : V := (pair (s) ((pair (0) (p)))) + 1

noncomputable def verumIntro (s : V) : V := (pair (s) ((pair (1) (0)))) + 1

noncomputable def andIntro (s p q dp dq : V) : V := (pair (s) ((pair (2) ((pair (p) ((pair (q) ((pair (dp) (dq)))))))))) + 1

noncomputable def orIntro (s p q d : V) : V := (pair (s) ((pair (3) ((pair (p) ((pair (q) (d)))))))) + 1

noncomputable def allIntro (s p d : V) : V := (pair (s) ((pair (4) ((pair (p) (d)))))) + 1

noncomputable def exsIntro (s p t d : V) : V := (pair (s) ((pair (5) ((pair (p) ((pair (t) (d)))))))) + 1

noncomputable def wkRule (s d : V) : V := (pair (s) ((pair (6) (d)))) + 1

noncomputable def shiftRule (s d : V) : V := (pair (s) ((pair (7) (d)))) + 1

noncomputable def cutRule (s p d₁ d₂ : V) : V := (pair (s) ((pair (8) ((pair (p) ((pair (d₁) (d₂)))))))) + 1

noncomputable def axm (s p : V) : V := (pair (s) ((pair (9) (p)))) + 1

section

def axLGraph : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

instance axL.defined : 𝚺ᴬ₀-Function₂[V] axL via axLGraph := .mk fun v ↦ by simp_all [axLGraph, axL]

def verumIntroGraph : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

instance verumIntro.defined : 𝚺ᴬ₀-Function₁[V] verumIntro via verumIntroGraph :=
  .mk fun v ↦ by simp_all [verumIntroGraph, verumIntro]

def andIntroGraph : 𝚺ᴬ₀.Semisentence 6 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₆Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> (![]))))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

instance andIntro.defined :
    𝚺ᴬ₀-Function₅ (andIntro : V → V → V → V → V → V) via andIntroGraph :=
  .mk fun v ↦ by simp_all [andIntroGraph, andIntro]

def orIntroGraph : 𝚺ᴬ₀.Semisentence 5 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₅Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 3) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

instance orIntro.defined : 𝚺ᴬ₀-Function₄ (orIntro : V → V → V → V → V) via orIntroGraph :=
  .mk fun v ↦ by simp_all [orIntroGraph, orIntro]

def allIntroGraph : 𝚺ᴬ₀.Semisentence 4 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₄Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

instance allIntro.defined : 𝚺ᴬ₀-Function₃ (allIntro : V → V → V → V) via allIntroGraph :=
  .mk fun v ↦ by simp_all [allIntroGraph, allIntro]

def exsIntroGraph : 𝚺ᴬ₀.Semisentence 5 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₅Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 5) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

instance exsIntro.defined : 𝚺ᴬ₀-Function₄ (exsIntro : V → V → V → V → V) via exsIntroGraph :=
  .mk fun v ↦ by simp_all [exsIntroGraph, numeral_eq_natCast, exsIntro]

def wkRuleGraph : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 6) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

instance wkRule.defined : 𝚺ᴬ₀-Function₂ (wkRule : V → V → V) via wkRuleGraph :=
  .mk fun v ↦ by simp_all [wkRuleGraph, numeral_eq_natCast, wkRule]

def shiftRuleGraph : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 7) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

instance shiftRule.defined : 𝚺ᴬ₀-Function₂ (shiftRule : V → V → V) via shiftRuleGraph :=
  .mk fun v ↦ by simp_all [shiftRuleGraph, numeral_eq_natCast, shiftRule]

def cutRuleGraph : 𝚺ᴬ₀.Semisentence 5 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₅Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 8) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

instance cutRule_defined : 𝚺ᴬ₀-Function₄ (cutRule : V → V → V → V → V) via cutRuleGraph :=
  .mk fun v ↦ by simp_all [cutRuleGraph, numeral_eq_natCast, cutRule]

def axmGraph : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pair₃Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 9) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 1)])])))

instance axm_defined : 𝚺ᴬ₀-Function₂ (axm : V → V → V) via axmGraph :=
  .mk fun v ↦ by simp_all [axmGraph, numeral_eq_natCast, axm]

instance (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₄ (orIntro : V → V → V → V → V) :=
  .of_zero orIntro.defined.to_definable

instance (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (axm : V → V → V) :=
  .of_zero axm_defined.to_definable

@[simp] lemma seq_lt_axL (s p : V) : s < axL s p := le_iff_lt_succ.mp <| le_pair_left _ _
@[simp] lemma arity_lt_axL (s p : V) : p < axL s p :=
  le_iff_lt_succ.mp <| le_trans (by simp) <| le_pair_right _ _

@[simp] lemma seq_lt_verumIntro (s : V) : s < verumIntro s := le_iff_lt_succ.mp <| le_pair_left _ _

@[simp] lemma seq_lt_andIntro (s p q dp dq : V) : s < andIntro s p q dp dq :=
  le_iff_lt_succ.mp <| le_pair_left _ _
@[simp] lemma p_lt_andIntro (s p q dp dq : V) : p < andIntro s p q dp dq :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _
@[simp] lemma q_lt_andIntro (s p q dp dq : V) : q < andIntro s p q dp dq :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _) <| le_pair_right _ _
@[simp] lemma dp_lt_andIntro (s p q dp dq : V) : dp < andIntro s p q dp dq :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_trans (le_trans (by simp) <| le_pair_right _ _) <|
    le_pair_right _ _) <| le_pair_right _ _) <| le_pair_right _ _
@[simp] lemma dq_lt_andIntro (s p q dp dq : V) : dq < andIntro s p q dp dq :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_trans (le_trans (by simp) <| le_pair_right _ _) <|
    le_pair_right _ _) <| le_pair_right _ _) <| le_pair_right _ _

@[simp] lemma seq_lt_orIntro (s p q d : V) : s < orIntro s p q d :=
  le_iff_lt_succ.mp <| le_pair_left _ _
@[simp] lemma p_lt_orIntro (s p q d : V) : p < orIntro s p q d :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _
@[simp] lemma q_lt_orIntro (s p q d : V) : q < orIntro s p q d :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _) <| le_pair_right _ _
@[simp] lemma d_lt_orIntro (s p q d : V) : d < orIntro s p q d :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_trans (le_pair_right _ _) <| le_pair_right _ _) <|
    le_pair_right _ _) <| le_pair_right _ _

@[simp] lemma seq_lt_allIntro (s p d : V) : s < allIntro s p d :=
  le_iff_lt_succ.mp <| le_pair_left _ _
@[simp] lemma p_lt_allIntro (s p d : V) : p < allIntro s p d :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _
@[simp] lemma s_lt_allIntro (s p d : V) : d < allIntro s p d :=
  le_iff_lt_succ.mp <| le_trans (le_trans (by simp) <| le_pair_right _ _) <| le_pair_right _ _

@[simp] lemma seq_lt_exsIntro (s p t d : V) : s < exsIntro s p t d :=
  le_iff_lt_succ.mp <| le_pair_left _ _
@[simp] lemma p_lt_exsIntro (s p t d : V) : p < exsIntro s p t d :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _
@[simp] lemma t_lt_exsIntro (s p t d : V) : t < exsIntro s p t d :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _) <| le_pair_right _ _
@[simp] lemma d_lt_exsIntro (s p t d : V) : d < exsIntro s p t d :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_trans (le_pair_right _ _) <| le_pair_right _ _) <|
    le_pair_right _ _) <| le_pair_right _ _

@[simp] lemma seq_lt_wkRule (s d : V) : s < wkRule s d := le_iff_lt_succ.mp <| le_pair_left _ _
@[simp] lemma d_lt_wkRule (s d : V) : d < wkRule s d :=
  le_iff_lt_succ.mp <| le_trans (le_pair_right _ _) <| le_pair_right _ _

@[simp] lemma seq_lt_shiftRule (s d : V) : s < shiftRule s d :=
  le_iff_lt_succ.mp <| le_pair_left _ _
@[simp] lemma d_lt_shiftRule (s d : V) : d < shiftRule s d :=
  le_iff_lt_succ.mp <| le_trans (le_pair_right _ _) <| le_pair_right _ _

@[simp] lemma seq_lt_cutRule (s p d₁ d₂ : V) : s < cutRule s p d₁ d₂ :=
  le_iff_lt_succ.mp <| le_pair_left _ _
@[simp] lemma p_lt_cutRule (s p d₁ d₂ : V) : p < cutRule s p d₁ d₂ :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _
@[simp] lemma d₁_lt_cutRule (s p d₁ d₂ : V) : d₁ < cutRule s p d₁ d₂ :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_trans (le_pair_left _ _) <| le_pair_right _ _) <|
    le_pair_right _ _) <| le_pair_right _ _
@[simp] lemma d₂_lt_cutRule (s p d₁ d₂ : V) : d₂ < cutRule s p d₁ d₂ :=
  le_iff_lt_succ.mp <| le_trans (le_trans (le_trans (le_pair_right _ _) <| le_pair_right _ _) <|
    le_pair_right _ _) <| le_pair_right _ _

@[simp] lemma seq_lt_axm (s p : V) : s < axm s p := le_iff_lt_succ.mp <| le_pair_left _ _
@[simp] lemma p_lt_axm (s p : V) : p < axm s p :=
  le_iff_lt_succ.mp <| le_trans (le_pair_right _ _) <| le_pair_right _ _

@[simp] lemma fstIdx_axL (s p : V) : fstIdx (axL s p) = s := by simp [fstIdx, axL]
@[simp] lemma fstIdx_verumIntro (s : V) : fstIdx (verumIntro s) = s := by simp [fstIdx, verumIntro]
@[simp] lemma fstIdx_andIntro (s p q dp dq : V) : fstIdx (andIntro s p q dp dq) = s := by
  simp [fstIdx, andIntro]
@[simp] lemma fstIdx_orIntro (s p q dpq : V) : fstIdx (orIntro s p q dpq) = s := by
  simp [fstIdx, orIntro]
@[simp] lemma fstIdx_allIntro (s p d : V) : fstIdx (allIntro s p d) = s := by
  simp [fstIdx, allIntro]
@[simp] lemma fstIdx_exsIntro (s p t d : V) : fstIdx (exsIntro s p t d) = s := by
  simp [fstIdx, exsIntro]
@[simp] lemma fstIdx_wkRule (s d : V) : fstIdx (wkRule s d) = s := by simp [fstIdx, wkRule]
@[simp] lemma fstIdx_shiftRule (s d : V) : fstIdx (shiftRule s d) = s := by simp [fstIdx, shiftRule]
@[simp] lemma fstIdx_cutRule (s p d₁ d₂ : V) : fstIdx (cutRule s p d₁ d₂) = s := by
  simp [fstIdx, cutRule]
@[simp] lemma fstIdx_axm (s p : V) : fstIdx (axm s p) = s := by simp [fstIdx, axm]

end

namespace Derivation

noncomputable abbrev conseq (x : V) : V := π₁ x

variable (T)

def Phi (C : Set V) (d : V) : Prop :=
  IsFormulaSet L (fstIdx d) ∧
  ( (∃ s p, d = axL s p ∧ p ∈ s ∧ neg L p ∈ s) ∨
    (∃ s, d = verumIntro s ∧ ^⊤ ∈ s) ∨
    (∃ s p q dp dq, d = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
      (fstIdx dp = insert p s ∧ dp ∈ C) ∧ (fstIdx dq = insert q s ∧ dq ∈ C)) ∨
    (∃ s p q dpq, d = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧
      fstIdx dpq = insert p (insert q s) ∧ dpq ∈ C) ∨
    (∃ s p dp, d = allIntro s p dp ∧ ^∀ p ∈ s ∧
      fstIdx dp = insert (free L p) (setShift L s) ∧ dp ∈ C) ∨
    (∃ s p t dp, d = exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
      fstIdx dp = insert (substs1 L t p) s ∧ dp ∈ C) ∨
    (∃ s d', d = wkRule s d' ∧ fstIdx d' ⊆ s ∧ d' ∈ C) ∨
    (∃ s d', d = shiftRule s d' ∧ s = setShift L (fstIdx d') ∧ d' ∈ C) ∨
    (∃ s p d₁ d₂, d = cutRule s p d₁ d₂ ∧
      (fstIdx d₁ = insert p s ∧ d₁ ∈ C) ∧ (fstIdx d₂ = insert (neg L p) s ∧ d₂ ∈ C)) ∨
    (∃ s p, d = axm s p ∧ p ∈ s ∧ p ∈ T.Δ₁Class) )

private lemma phi_iff (C d : V) :
    Phi T {x | x ∈ C} d ↔
    IsFormulaSet L (fstIdx d) ∧
    ( (∃ s < d, ∃ p < d, d = axL s p ∧ p ∈ s ∧ neg L p ∈ s) ∨
      (∃ s < d, d = verumIntro s ∧ ^⊤ ∈ s) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dp < d, ∃ dq < d,
        d = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
          (fstIdx dp = insert p s ∧ dp ∈ C) ∧ (fstIdx dq = insert q s ∧ dq ∈ C)) ∨
      (∃ s < d, ∃ p < d, ∃ q < d, ∃ dpq < d,
        d = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧ fstIdx dpq = insert p (insert q s) ∧ dpq ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ dp < d,
        d = allIntro s p dp ∧ ^∀ p ∈ s ∧ fstIdx dp = insert (free L p) (setShift L s) ∧ dp ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ t < d, ∃ dp < d,
        d = exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
          fstIdx dp = insert (substs1 L t p) s ∧ dp ∈ C) ∨
      (∃ s < d, ∃ d' < d,
        d = wkRule s d' ∧ fstIdx d' ⊆ s ∧ d' ∈ C) ∨
      (∃ s < d, ∃ d' < d,
        d = shiftRule s d' ∧ s = setShift L (fstIdx d') ∧ d' ∈ C) ∨
      (∃ s < d, ∃ p < d, ∃ d₁ < d, ∃ d₂ < d,
        d = cutRule s p d₁ d₂ ∧
          (fstIdx d₁ = insert p s ∧ d₁ ∈ C) ∧ (fstIdx d₂ = insert (neg L p) s ∧ d₂ ∈ C)) ∨
      (∃ s < d, ∃ p < d,
        d = axm s p ∧ p ∈ s ∧ p ∈ T.Δ₁Class) ) := by
  constructor
  · rintro ⟨hs, H⟩;
    refine ⟨hs, ?_⟩;
    rcases H with (⟨s, p, rfl, h⟩ | ⟨s, rfl, h⟩ | ⟨s, p, q, dp, dq, rfl, h⟩ |
      ⟨s, p, q, dpq, rfl, h⟩ |
      ⟨s, p, dp, rfl, h⟩ | ⟨s, p, t, dp, rfl, h⟩ | ⟨s, d', rfl, h⟩ | ⟨s, d', rfl, h⟩ |
      ⟨s, p, d₁, d₂, rfl, h⟩ | ⟨s, p, rfl, h⟩);
    · left; exact ⟨s, by simp, p, by simp, rfl, h⟩;
    · right; (try left); exact ⟨s, by simp, rfl, h⟩;
    · right; right; (try left); exact ⟨s, by simp, p, by simp, q, by simp, dp, by simp, dq, by simp, rfl, h⟩;
    · right; right; right; (try left); exact ⟨s, by simp, p, by simp, q, by simp, dpq, by simp, rfl, h⟩;
    · right; right; right; right; (try left); exact ⟨s, by simp, p, by simp, dp, by simp, rfl, h⟩;
    · right; right; right; right; right; (try left); exact ⟨s, by simp, p, by simp, t, by simp, dp, by simp, rfl, h⟩;
    · right; right; right; right; right; right; (try left); exact ⟨s, by simp, d', by simp, rfl, h⟩;
    · right; right; right; right; right; right; right; (try left); exact ⟨s, by simp, d', by simp, rfl, h⟩;
    · right; right; right; right; right; right; right; right; (try left); exact ⟨s, by simp, p, by simp, d₁, by simp, d₂, by simp, rfl, h⟩;
    · right; right; right; right; right; right; right; right; right; (try left); exact ⟨s, by simp, p, by simp, rfl, h⟩;
  · rintro ⟨hs, H⟩;
    refine ⟨hs, ?_⟩;
    rcases H with (⟨s, _, p, _, rfl, h⟩ | ⟨s, _, rfl, h⟩ |
      ⟨s, _, p, _, q, _, dp, _, dq, _, rfl, h⟩ |
      ⟨s, _, p, _, q, _, dpq, _, rfl, h⟩ |
      ⟨s, _, p, _, dp, _, rfl, h⟩ | ⟨s, _, p, _, t, _, dp, _, rfl, h⟩ | ⟨s, _, d', _, rfl, h⟩ |
      ⟨s, _, d', _, rfl, h⟩ | ⟨s, _, p, _, d₁, _, d₂, _, rfl, h⟩ | ⟨s, _, p, _, h⟩);
    · left; exact ⟨s, p, rfl, h⟩;
    · right; (try left); exact ⟨s, rfl, h⟩;
    · right; right; (try left); exact ⟨s, p, q, dp, dq, rfl, h⟩;
    · right; right; right; (try left); exact ⟨s, p, q, dpq, rfl, h⟩;
    · right; right; right; right; (try left); exact ⟨s, p, dp, rfl, h⟩;
    · right; right; right; right; right; (try left); exact ⟨s, p, t, dp, rfl, h⟩;
    · right; right; right; right; right; right; (try left); exact ⟨s, d', rfl, h⟩;
    · right; right; right; right; right; right; right; (try left); exact ⟨s, d', rfl, h⟩;
    · right; right; right; right; right; right; right; right; (try left); exact ⟨s, p, d₁, d₂, rfl, h⟩;
    · right; right; right; right; right; right; right; right; right; (try left); exact ⟨s, p, h⟩;

noncomputable def blueprint : Fixpoint.Blueprint 0 := ⟨.mkDelta
  (.mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) ((isFormulaSet L).sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (axLGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)]) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((negGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 2)]))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (verumIntroGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqVerumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 4) (@HWedge.hWedge _ _ _ Wedge.instHWedge (andIntroGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 5)]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 7)])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 7)])))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (orIntroGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 4)]))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 7)])))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (allIntroGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 3)]))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((freeGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((setShiftGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.bvar 7)]))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exsIntroGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 4)]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isSemiterm L).sigma ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((substs1Graph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 7)]))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (wkRuleGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (bitSubsetDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 4)]))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (shiftRuleGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((setShiftGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 4)]))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (cutRuleGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 6)])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((negGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 7)])))))))))))) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (axmGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)]) (T.Δ₁ch.sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))))))
    )
  (.mkPi (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) ((isFormulaSet L).pi ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (axLGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)]) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((negGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 2)]))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (verumIntroGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (qqVerumDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)]))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 4) (@HWedge.hWedge _ _ _ Wedge.instHWedge (andIntroGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 5)]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 7)])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 7)])))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (orIntroGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (qqOrDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 4)]))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 7)])))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (allIntroGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (qqAllDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 3)]))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((freeGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((setShiftGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.bvar 7)]))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exsIntroGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 4)]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isSemiterm L).pi ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((substs1Graph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 7)]))))))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (wkRuleGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (bitSubsetDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.bvar 4)]))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (shiftRuleGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((setShiftGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 3), (FFL.FirstOrder.Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 5)]))))))))) (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 2) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (cutRuleGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 6)])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((negGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.bvar 7)])))))))))))) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLT (FFL.FirstOrder.Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (axmGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 1)]) (T.Δ₁ch.pi ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))))))
    )⟩

lemma Phi_definable :
    𝚫ᴬ₁.Defined (fun v : Fin 2 → V ↦ Phi T {x | x ∈ v 1} (v 0)) (blueprint T).core := .mk <| by
  constructor
  · intro v; simp [blueprint]
  · intro v; simp [phi_iff, blueprint]

def construction : Fixpoint.Construction V (blueprint T) where
  Φ := fun _ ↦ Phi T
  defined := Phi_definable _
  monotone := by
    rintro C C' hC _ d ⟨hs, H⟩;
    refine ⟨hs, ?_⟩;
    rcases H with (h | h | ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hpC⟩, ⟨hq, hqC⟩⟩ |
      ⟨s, p, q, dpq, rfl, hpq, h, hdC⟩ |
      ⟨s, p, dp, rfl, hp, h, hdC⟩ | ⟨s, p, t, dp, rfl, hp, ht, h, hdC⟩ |
      ⟨s, d', rfl, ss, hdC⟩ | ⟨s, d', rfl, ss, hdC⟩ | ⟨s, p, d₁, d₂, rfl, ⟨h₁, hd₁C⟩, ⟨h₂, hd₂C⟩⟩ |
      ⟨s, p, h⟩);
    · left; exact h;
    · right; (try left); exact h;
    · right; right; (try left); exact ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hC hpC⟩, ⟨hq, hC hqC⟩⟩;
    · right; right; right; (try left); exact ⟨s, p, q, dpq, rfl, hpq, h, hC hdC⟩;
    · right; right; right; right; (try left); exact ⟨s, p, dp, rfl, hp, h, hC hdC⟩;
    · right; right; right; right; right; (try left); exact ⟨s, p, t, dp, rfl, hp, ht, h, hC hdC⟩;
    · right; right; right; right; right; right; (try left); exact ⟨s, d', rfl, ss, hC hdC⟩;
    · right; right; right; right; right; right; right; (try left); exact ⟨s, d', rfl, ss, hC hdC⟩;
    · right; right; right; right; right; right; right; right; (try left); exact ⟨s, p, d₁, d₂, rfl, ⟨h₁, hC hd₁C⟩, ⟨h₂, hC hd₂C⟩⟩;
    · right; right; right; right; right; right; right; right; right; (try left); exact ⟨s, p, h⟩;

instance : (construction T).StrongFinite V where
  strong_finite := by
    rintro C _ d ⟨hs, H⟩;
    refine ⟨hs, ?_⟩;
    rcases H with (h | h | ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hpC⟩, ⟨hq, hqC⟩⟩ |
      ⟨s, p, q, dpq, rfl, hpq, h, hdC⟩ |
      ⟨s, p, dp, rfl, hp, h, hdC⟩ | ⟨s, p, t, dp, rfl, hp, ht, h, hdC⟩ |
      ⟨s, d', rfl, ss, hdC⟩ | ⟨s, d', rfl, ss, hdC⟩ | ⟨s, p, d₁, d₂, rfl, ⟨h₁, hd₁C⟩, ⟨h₂, hd₂C⟩⟩ |
      ⟨s, p, h⟩);
    · left; exact h;
    · right; (try left); exact h;
    · right; right; (try left); exact ⟨s, p, q, dp, dq, rfl, hpq, ⟨hp, hpC, by simp⟩, ⟨hq, hqC, by simp⟩⟩;
    · right; right; right; (try left); exact ⟨s, p, q, dpq, rfl, hpq, h, hdC, by simp⟩;
    · right; right; right; right; (try left); exact ⟨s, p, dp, rfl, hp, h, hdC, by simp⟩;
    · right; right; right; right; right; (try left); exact ⟨s, p, t, dp, rfl, hp, ht, h, hdC, by simp⟩;
    · right; right; right; right; right; right; (try left); exact ⟨s, d', rfl, ss, hdC, by simp⟩;
    · right; right; right; right; right; right; right; (try left); exact ⟨s, d', rfl, ss, hdC, by simp⟩;
    · right; right; right; right; right; right; right; right; (try left); exact ⟨s, p, d₁, d₂, rfl, ⟨h₁, hd₁C, by simp⟩, ⟨h₂, hd₂C, by simp⟩⟩;
    · right; right; right; right; right; right; right; right; right; (try left); exact ⟨s, p, h⟩;

end Derivation

end FirstOrder.Arithmetic.Bootstrapping

namespace FirstOrder.Arithmetic.Bootstrapping

open PeanoMinus ISigma0 ISigma1 Derivation

variable (T)

def Derivation : V → Prop := (construction T).Fixpoint ![]

def DerivationOf (d s : V) : Prop := fstIdx d = s ∧ Derivation T d

def Derivable (s : V) : Prop := ∃ d, DerivationOf T d s

def Proof (d φ : V) : Prop := DerivationOf T d {φ}

def Provable (φ : V) : Prop := ∃ d, Proof T d φ

noncomputable def derivation : 𝚫ᴬ₁.Semisentence 1 := (blueprint T).fixpointDefΔ₁

noncomputable def derivationOf : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) ((derivation T).sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))
  (.mkPi (@HWedge.hWedge _ _ _ Wedge.instHWedge (fstIdxDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) ((derivation T).pi ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))

noncomputable def derivable : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  (∃¹ ((derivationOf T).sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))

noncomputable def proof : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) ((derivationOf T).sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))
  (.mkPi (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (insertDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) ((derivationOf T).pi ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))

noncomputable def provable : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  (∃¹ ((proof T).sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))

noncomputable abbrev provabilityPred (σ : Sentence L) : ArithmeticSentence := ((provable T).val ⇜ ![⌜σ⌝])

noncomputable def provabilityPred' (σ : Sentence L) : 𝚺ᴬ₁.Sentence := .mkSigma
  ((provable T) ⇜ (((⌜σ⌝)) :> (![])))

-- Proving this by `rfl` overflows memory on Lean v4.33.1.
@[simp] lemma provabilityPred'_val (σ : Sentence L) :
    (provabilityPred' T σ).val = provabilityPred T σ := by
  unfold provabilityPred' provabilityPred
  simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma]

variable {T}

section

instance Derivation.defined : 𝚫ᴬ₁-Predicate[V] Derivation T via derivation T :=
  (construction T).fixpoint_definedΔ₁

instance Derivation.definable : 𝚫ᴬ₁-Predicate[V] Derivation T := Derivation.defined.to_definable

instance Derivation.definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] Derivation T :=
  Derivation.definable.of_deltaOne

instance DerivationOf.defined : 𝚫ᴬ₁-Relation[V] DerivationOf T via derivationOf T := .mk
  ⟨by intro v; simp [derivationOf],
    by intro v; simp [derivationOf, eq_comm (b := fstIdx (v 0))]; rfl⟩

instance DerivationOf.definable : 𝚫ᴬ₁-Relation[V] DerivationOf T :=
  DerivationOf.defined.to_definable

instance DerivationOf.definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Relation[V] DerivationOf T :=
  DerivationOf.definable.of_deltaOne

instance Derivable.defined : 𝚺ᴬ₁-Predicate[V] Derivable T via derivable T :=
  .mk fun v ↦ by simp [derivable, Derivable]

instance Derivable.definable : 𝚺ᴬ₁-Predicate[V] Derivable T := Derivable.defined.to_definable

/-- instance for definability tactic -/
instance Derivable.definable' : 𝚺ᴬ_[0 + 1]-Predicate[V] Derivable T := Derivable.definable

instance Proof.defined : 𝚫ᴬ₁-Relation[V] Proof T via proof T := .mk
  ⟨by intro v; simp [proof], by intro v; simp [Proof, proof, singleton_eq_insert, emptyset_def]⟩

instance Proof.definable : 𝚫ᴬ₁-Relation[V] Proof T := Proof.defined.to_definable

instance Proof.definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Relation[V] Proof T :=
  Proof.definable.of_deltaOne

instance Provable.defined : 𝚺ᴬ₁-Predicate[V] Provable T via provable T :=
  .mk fun v ↦ by simp [provable, Provable]

instance Provable.definable : 𝚺ᴬ₁-Predicate[V] Provable T := Provable.defined.to_definable

/-- instance for definability tactic -/
instance Provable.definable' : 𝚺ᴬ_[0 + 1]-Predicate[V] Provable T := Provable.definable

end

namespace Derivation

lemma case_iff {d : V} :
    Derivation T d ↔
    IsFormulaSet L (fstIdx d) ∧
    ( (∃ s p, d = Bootstrapping.axL s p ∧ p ∈ s ∧ neg L p ∈ s) ∨
      (∃ s, d = verumIntro s ∧ ^⊤ ∈ s) ∨
      (∃ s p q dp dq, d = andIntro s p q dp dq ∧ p ^⋏ q ∈ s ∧
        DerivationOf T dp (insert p s) ∧ DerivationOf T dq (insert q s)) ∨
      (∃ s p q dpq, d = orIntro s p q dpq ∧ p ^⋎ q ∈ s ∧
        DerivationOf T dpq (insert p (insert q s))) ∨
      (∃ s p dp, d = allIntro s p dp ∧ ^∀ p ∈ s ∧
        DerivationOf T dp (insert (free L p) (setShift L s))) ∨
      (∃ s p t dp, d = exsIntro s p t dp ∧ ^∃ p ∈ s ∧ IsTerm L t ∧
        DerivationOf T dp (insert (substs1 L t p) s)) ∨
      (∃ s d', d = wkRule s d' ∧ fstIdx d' ⊆ s ∧ Derivation T d') ∨
      (∃ s d', d = shiftRule s d' ∧ s = setShift L (fstIdx d') ∧ Derivation T d') ∨
      (∃ s p d₁ d₂, d = cutRule s p d₁ d₂ ∧
        DerivationOf T d₁ (insert p s) ∧ DerivationOf T d₂ (insert (neg L p) s)) ∨
      (∃ s p, d = axm s p ∧ p ∈ s ∧ p ∈ T.Δ₁Class) ) :=
  (construction T).case

alias ⟨case, _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation.mk⟩ := case_iff

lemma induction1 (Γ : Polarity) {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    {d} (hd : Derivation T d)
    (hAxL : ∀ s, IsFormulaSet L s → ∀ p ∈ s, neg L p ∈ s → P (axL s p))
    (hVerumIntro : ∀ s, IsFormulaSet L s → ^⊤ ∈ s → P (verumIntro s))
    (hAnd : ∀ s, IsFormulaSet L s → ∀ p q dp dq, p ^⋏ q ∈ s →
      DerivationOf T dp (insert p s) → DerivationOf T dq (insert q s) →
      P dp → P dq → P (andIntro s p q dp dq))
    (hOr : ∀ s, IsFormulaSet L s → ∀ p q d, p ^⋎ q ∈ s → DerivationOf T d (insert p (insert q s)) →
      P d → P (orIntro s p q d))
    (hAll : ∀ s, IsFormulaSet L s → ∀ p d, ^∀ p ∈ s →
      DerivationOf T d (insert (free L p) (setShift L s)) →
      P d → P (allIntro s p d))
    (hExs : ∀ s, IsFormulaSet L s → ∀ p t d, ^∃ p ∈ s → IsTerm L t →
      DerivationOf T d (insert (substs1 L t p) s) →
      P d → P (exsIntro s p t d))
    (hWk : ∀ s, IsFormulaSet L s → ∀ d, fstIdx d ⊆ s → Derivation T d →
      P d → P (wkRule s d))
    (hShift : ∀ s, IsFormulaSet L s → ∀ d, s = setShift L (fstIdx d) → Derivation T d →
      P d → P (shiftRule s d))
    (hCut : ∀ s, IsFormulaSet L s → ∀ p d₁ d₂, DerivationOf T d₁ (insert p s) →
      DerivationOf T d₂ (insert (neg L p) s) →
      P d₁ → P d₂ → P (cutRule s p d₁ d₂))
    (hRoot : ∀ s, IsFormulaSet L s → ∀ p, p ∈ s → p ∈ T.Δ₁Class → P (axm s p)) : P d :=
  (construction T).induction (v := ![]) hP (by
    intro C ih d hd
    rcases hd with ⟨hds,
      (⟨s, p, rfl, hps, hnps⟩ | ⟨s, rfl, hs⟩ |
        ⟨s, p, q, dp, dq, rfl, hpq, h₁, h₂⟩ | ⟨s, p, q, d, rfl, hpq, h⟩ |
        ⟨s, p, d, rfl, hp, h, hC⟩ | ⟨s, p, t, d, rfl, hp, ht, h, hC⟩ |
        ⟨s, d, rfl, h, hC⟩ | ⟨s, d, rfl, h, hC⟩ |
        ⟨s, p, d₁, d₂, rfl, ⟨h₁, hC₁⟩, ⟨h₂, hC₂⟩⟩ | ⟨s, p, rfl, hs, hT⟩)⟩
    · exact hAxL s (by simpa using hds) p hps hnps
    · exact hVerumIntro s (by simpa using hds) hs
    · exact hAnd s (by simpa using hds) p q dp dq hpq ⟨h₁.1, (ih dp h₁.2).1⟩ ⟨h₂.1, (ih dq h₂.2).1⟩
        (ih dp h₁.2).2 (ih dq h₂.2).2
    · exact hOr s (by simpa using hds) p q d hpq ⟨h.1, (ih d h.2).1⟩ (ih d h.2).2
    · exact hAll s (by simpa using hds) p d hp ⟨h, (ih d hC).1⟩ (ih d hC).2
    · exact hExs s (by simpa using hds) p t d hp ht ⟨h, (ih d hC).1⟩ (ih d hC).2
    · exact hWk s (by simpa using hds) d h (ih d hC).1 (ih d hC).2
    · exact hShift s (by simpa using hds) d h (ih d hC).1 (ih d hC).2
    · exact hCut s (by simpa using hds) p d₁ d₂ ⟨h₁, (ih d₁ hC₁).1⟩ ⟨h₂, (ih d₂ hC₂).1⟩
        (ih d₁ hC₁).2 (ih d₂ hC₂).2
    · exact hRoot s (by simpa using hds) p hs hT) d hd

lemma isFormulaSet {d : V} (h : Derivation T d) : IsFormulaSet L (fstIdx d) :=
  (h : Derivation T d).case.1

lemma _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.DerivationOf.isFormulaSet {d s : V}
    (h : DerivationOf T d s) : IsFormulaSet L s := by
  simpa [h.1] using h.2.case.1

lemma axL {s p : V} (hs : IsFormulaSet L s) (h : p ∈ s) (hn : neg L p ∈ s) :
    Derivation T (axL s p) :=
  Bootstrapping.Derivation.mk ⟨by simpa using hs, by left; exact ⟨s, p, rfl, h, hn⟩⟩

lemma verumIntro {s : V} (hs : IsFormulaSet L s) (h : ^⊤ ∈ s) :
    Derivation T (verumIntro s) :=
  Bootstrapping.Derivation.mk ⟨by simpa using hs, by right; (try left); exact ⟨s, rfl, h⟩⟩

lemma andIntro {s p q dp dq : V} (h : p ^⋏ q ∈ s)
    (hdp : DerivationOf T dp (insert p s)) (hdq : DerivationOf T dq (insert q s)) :
    Derivation T (andIntro s p q dp dq) :=
  Bootstrapping.Derivation.mk
    ⟨by simp only [fstIdx_andIntro]; intro r hr; exact hdp.isFormulaSet r (by simp [hr]),
      by right; right; (try left); exact ⟨s, p, q, dp, dq, rfl, h, hdp, hdq⟩⟩

lemma orIntro {s p q dpq : V} (h : p ^⋎ q ∈ s)
    (hdpq : DerivationOf T dpq (insert p (insert q s))) :
    Derivation T (orIntro s p q dpq) :=
  Bootstrapping.Derivation.mk
    ⟨by simp only [fstIdx_orIntro]; intro r hr; exact hdpq.isFormulaSet r (by simp [hr]),
      by right; right; right; (try left); exact ⟨s, p, q, dpq, rfl, h, hdpq⟩⟩

lemma allIntro {s p dp : V} (h : ^∀ p ∈ s)
    (hdp : DerivationOf T dp (insert (free L p) (setShift L s))) :
    Derivation T (allIntro s p dp) :=
  Bootstrapping.Derivation.mk
    ⟨by simp only [fstIdx_allIntro]; intro q hq; simpa using
          hdp.isFormulaSet (shift L q) (by simp [shift_mem_setShift hq]),
      by right; right; right; right; (try left); exact ⟨s, p, dp, rfl, h, hdp⟩⟩

lemma exsIntro {s p t dp : V}
    (h : ^∃ p ∈ s) (ht : IsTerm L t)
    (hdp : DerivationOf T dp (insert (substs1 L t p) s)) :
    Derivation T (exsIntro s p t dp) :=
  Bootstrapping.Derivation.mk
    ⟨by simp only [fstIdx_exsIntro]; intro q hq; exact hdp.isFormulaSet q (by simp [hq]),
      by right; right; right; right; right; (try left); exact ⟨s, p, t, dp, rfl, h, ht, hdp⟩⟩

lemma wkRule {s s' d : V} (hs : IsFormulaSet L s)
    (h : s' ⊆ s) (hd : DerivationOf T d s') : Derivation T (wkRule s d) :=
  Bootstrapping.Derivation.mk
    ⟨by simpa using hs, by right; right; right; right; right; right; (try left); exact ⟨s, d, rfl, by simp [hd.1, h], hd.2⟩⟩

lemma shiftRule {s d : V}
    (hd : DerivationOf T d s) : Derivation T (shiftRule (setShift L s) d) :=
  Bootstrapping.Derivation.mk
    ⟨by simp [hd.isFormulaSet], by right; right; right; right; right; right; right; (try left); exact ⟨setShift L s, d, rfl, by simp [hd.1], hd.2⟩⟩

lemma cutRule {s p d₁ d₂ : V}
    (hd₁ : DerivationOf T d₁ (insert p s))
    (hd₂ : DerivationOf T d₂ (insert (neg L p) s)) :
    Derivation T (cutRule s p d₁ d₂) :=
  Bootstrapping.Derivation.mk
    ⟨by simp only [fstIdx_cutRule]; intro q hq; exact hd₁.isFormulaSet q (by simp [hq]),
      by right; right; right; right; right; right; right; right; (try left); exact ⟨s, p, d₁, d₂, rfl, hd₁, hd₂⟩⟩

lemma axm {s p : V} (hs : IsFormulaSet L s) (hp : p ∈ s) (hT : p ∈ T.Δ₁Class) :
    Derivation T (axm s p) :=
  Bootstrapping.Derivation.mk
    ⟨by simpa using hs, by right; right; right; right; right; right; right; right; right; (try left); exact ⟨s, p, rfl, hp, hT⟩⟩

variable {U : Theory L} [U.Δ₁]

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) {d : V} : Derivation T d → Derivation U d := by
  intro hd
  apply Bootstrapping.Derivation.induction1 𝚺 ?_ hd
  · intro s hs p hp hn; apply Derivation.axL hs hp hn
  · intro s hs hv; apply Derivation.verumIntro hs hv
  · intro s _ p q dp dq hpq hdp hdq ihp ihq
    apply Derivation.andIntro hpq ⟨hdp.1, ihp⟩ ⟨hdq.1, ihq⟩
  · intro s _ p q d hpq hd ih
    apply Derivation.orIntro hpq ⟨hd.1, ih⟩
  · intro s _ p d hp hd ih
    apply Derivation.allIntro hp ⟨hd.1, ih⟩
  · intro s _ p t d hp ht hd ih
    apply Derivation.exsIntro hp ht ⟨hd.1, ih⟩
  · intro s hs d h _ ih
    apply Derivation.wkRule hs h ⟨rfl, ih⟩
  · rintro s hs d rfl _ ih
    apply Derivation.shiftRule ⟨rfl, ih⟩
  · intro s _ p d₁ d₂ h₁ h₂ ih₁ ih₂
    apply Derivation.cutRule ⟨h₁.1, ih₁⟩ ⟨h₂.1, ih₂⟩
  · intro s hs p hps hpT
    apply Derivation.axm hs hps (h hpT)
  · aesop (config := { terminal := true }) (rule_sets := [Definability])

end Derivation

namespace Derivable

lemma isFormulaSet {s : V} (h : Derivable T s) : IsFormulaSet L s := by
  rcases h with ⟨d, hd⟩; exact hd.isFormulaSet

lemma em {s : V} (hs : IsFormulaSet L s) (p) (h : p ∈ s) (hn : neg L p ∈ s) :
    Derivable T s := ⟨axL s p, by simp, Derivation.axL hs h hn⟩

lemma verum {s : V} (hs : IsFormulaSet L s) (h : ^⊤ ∈ s) :
    Derivable T s := ⟨verumIntro s, by simp, Derivation.verumIntro hs h⟩

lemma and_m {s p q : V} (h : p ^⋏ q ∈ s) (hp : Derivable T (insert p s))
    (hq : Derivable T (insert q s)) :
    Derivable T s := by
  rcases hp with ⟨dp, hdp⟩; rcases hq with ⟨dq, hdq⟩
  exact ⟨andIntro s p q dp dq, by simp, Derivation.andIntro h hdp hdq⟩

lemma or_m {s p q : V} (h : p ^⋎ q ∈ s) (hpq : Derivable T (insert p (insert q s))) :
    Derivable T s := by
  rcases hpq with ⟨dpq, hdpq⟩
  exact ⟨orIntro s p q dpq, by simp, Derivation.orIntro h hdpq⟩

lemma all_m {s p : V} (h : ^∀ p ∈ s) (hp : Derivable T (insert (free L p) (setShift L s))) :
    Derivable T s := by
  rcases hp with ⟨dp, hdp⟩
  exact ⟨allIntro s p dp, by simp, Derivation.allIntro h hdp⟩

lemma ex_m {s p t : V} (h : ^∃ p ∈ s) (ht : IsTerm L t)
    (hp : Derivable T (insert (substs1 L t p) s)) :
    Derivable T s := by
  rcases hp with ⟨dp, hdp⟩
  exact ⟨exsIntro s p t dp, by simp, Derivation.exsIntro h ht hdp⟩

lemma wk {s s' : V} (hs : IsFormulaSet L s) (h : s' ⊆ s) (hd : Derivable T s') :
    Derivable T s := by
  rcases hd with ⟨d, hd⟩
  exact ⟨wkRule s d, by simp, Derivation.wkRule hs h hd⟩

lemma shift {s : V} (hd : Derivable T s) :
    Derivable T (setShift L s) := by
  rcases hd with ⟨d, hd⟩
  exact ⟨shiftRule (setShift L s) d, by simp, Derivation.shiftRule hd⟩

lemma ofSetEq {s s' : V} (h : ∀ x, x ∈ s' ↔ x ∈ s) (hd : Derivable T s') :
    Derivable T s := by
  have : s' = s := mem_ext h
  rcases this; exact hd

lemma exchange {s p q : V} (h : Derivable T (insert p <| insert q s)) :
    Derivable T (insert q <| insert p s) := h.ofSetEq (fun x ↦ by simp; tauto)

lemma cut {s : V} (p) (hd₁ : Derivable T (insert p s)) (hd₂ : Derivable T (insert (neg L p) s)) :
    Derivable T s := by
  rcases hd₁ with ⟨d₁, hd₁⟩; rcases hd₂ with ⟨d₂, hd₂⟩
  exact ⟨cutRule s p d₁ d₂, by simp, Derivation.cutRule hd₁ hd₂⟩

lemma by_axm {s : V} (hs : IsFormulaSet L s) (p) (hp : p ∈ s) (hT : p ∈ T.Δ₁Class) :
    Derivable T s := by
  exact ⟨Bootstrapping.axm s p, by simp, Derivation.axm hs hp hT⟩

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) {s : V} : Derivable T s → Derivable U s := by
  rintro ⟨d, hd⟩; exact ⟨d, hd.1, hd.2.of_ss h⟩

lemma and {s p q : V} (hp : Derivable T (insert p s)) (hq : Derivable T (insert q s)) :
    Derivable T (insert (p ^⋏ q) s) :=
  and_m (p := p) (q := q) (by simp)
    (wk (by simp [hp.isFormulaSet.insert, hq.isFormulaSet.insert])
      (insert_subset_insert_of_subset _ <| by simp) hp)
    (wk (by simp [hp.isFormulaSet.insert, hq.isFormulaSet.insert])
      (insert_subset_insert_of_subset _ <| by simp) hq)

lemma or {s p q : V} (hpq : Derivable T (insert p (insert q s))) :
    Derivable T (insert (p ^⋎ q) s) :=
  or_m (p := p) (q := q) (by simp)
    (wk (by simp [hpq.isFormulaSet.insert, hpq.isFormulaSet.insert.2.insert])
      (insert_subset_insert_of_subset _ <| insert_subset_insert_of_subset _ <| by simp) hpq)

/-- Crucial inducion for formalized $\Sigma_1$-completeness. -/
lemma conj (ps : V) {s : V} (hs : IsFormulaSet L s)
    (ds : ∀ i < len ps, Derivable T (insert ps.[i] s)) : Derivable T (insert (^⋀ ps) s) := by
  have : ∀ k ≤ len ps, Derivable T (insert (^⋀ (takeLast ps k)) s) := by
    intro k hk
    induction k using ISigma1.sigma1_succ_induction
    · aesop (config := { terminal := true }) (rule_sets := [Definability])
    case zero => simpa using verum (by simp [hs]) (by simp)
    case succ k ih =>
      have ih : Derivable T (insert (^⋀ takeLast ps k) s) := ih (le_trans le_self_add hk)
      have : Derivable T (insert ps.[len ps - (k + 1)] s) :=
        ds (len ps - (k + 1)) ((tsub_lt_iff_left hk).mpr (by simp))
      simpa [takeLast_succ_of_lt (succ_le_iff_lt.mp hk)] using this.and ih
  simpa using this (len ps) (by rfl)

lemma disjDistr (ps s : V) (d : Derivable T (vecToSet ps ∪ s)) :
    Derivable T (insert (^⋁ ps) s) := by
  have : ∀ k ≤ len ps, ∀ s' ≤ vecToSet ps, s' ⊆ vecToSet ps →
      (∀ i < len ps - k, ps.[i] ∈ s') → Derivable T (insert (^⋁ takeLast ps k) (s' ∪ s)) := by
    intro k hk
    induction k using ISigma1.sigma1_succ_induction
    · apply Bounding.HierarchySymbol.Definable.imp (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
      apply Bounding.HierarchySymbol.Definable.arithmetic_ball_le (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
      apply Bounding.HierarchySymbol.Definable.imp (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
      apply Bounding.HierarchySymbol.Definable.imp (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
      aesop (config := { terminal := true }) (rule_sets := [Definability])
    case zero =>
      intro s' _ ss hs'
      refine wk ?_ ?_ d
      · suffices IsFormulaSet L s' by simpa [by simpa using d.isFormulaSet]
        intro x hx
        exact d.isFormulaSet x (by simp [ss hx])
      · intro x
        simp only [mem_cup_iff, mem_vecToSet_iff, takeLast_zero, qqDisj_nil, mem_bitInsert_iff]
        rintro (⟨i, hi, rfl⟩ | hx)
        · right; (try left); exact hs' i (by simpa using hi);
        · right; right; (try left); exact hx;
    case succ k ih =>
      intro s' _ ss hs'
      simp only [takeLast_succ_of_lt (succ_le_iff_lt.mp hk), qqDisj_cons]
      apply Derivable.or
      let s'' := insert ps.[len ps - (k + 1)] s'
      have hs'' : s'' ⊆ vecToSet ps := by
        intro x; simp only [mem_bitInsert_iff, s'']
        rintro (rfl | h)
        · exact mem_vecToSet_iff.mpr ⟨_, by simp [tsub_lt_iff_left hk], rfl⟩
        · exact ss h
      have : Derivable T (insert (^⋁ takeLast ps k) (s'' ∪ s)) := by
        refine ih (le_trans (by simp) hk) s'' (le_of_subset hs'') hs'' ?_
        intro i hi
        have : i ≤ len ps - (k + 1) := by
          simpa [Arithmetic.sub_sub] using le_sub_one_of_lt hi
        rcases lt_or_eq_of_le this with (hi | rfl)
        · simp [s'', hs' i hi]
        · simp [s'']
      exact ofSetEq (by intro x; simp [s'']; tauto) this
  simpa using this (len ps) (by rfl) ∅ (by simp [emptyset_def]) (by simp) (by simp)

lemma disj (ps s : V) {i} (hps : ∀ i < len ps, IsFormula L ps.[i])
  (hi : i < len ps) (d : Derivable T (insert ps.[i] s)) : Derivable T (insert (^⋁ ps) s) :=
  disjDistr ps s <| wk
    (by suffices IsFormulaSet L (vecToSet ps) by simpa [by simpa using d.isFormulaSet]
        intro x hx; rcases mem_vecToSet_iff.mp hx with ⟨i, hi, rfl⟩; exact hps i hi)
    (by
      intro x; simp only [mem_bitInsert_iff, mem_cup_iff]
      rintro (rfl | hx)
      · left; exact mem_vecToSet_iff.mpr ⟨i, hi, rfl⟩
      · right; exact hx) d

lemma all {p s : V} (hp : IsSemiformula L 1 p)
    (dp : Derivable T (insert (free L p) (setShift L s))) : Derivable T (insert (^∀ p) s) :=
  all_m (p := p) (by simp)
    (wk (by simp [hp, by simpa using dp.isFormulaSet]) (by intro x; simp; tauto) dp)

lemma exs {p t s : V} (hp : IsSemiformula L 1 p) (ht : IsTerm L t)
    (dp : Derivable T (insert (substs1 L t p) s)) : Derivable T (insert (^∃ p) s) :=
  ex_m (p := p) (by simp) ht <|
    wk (by simp [hp, by simpa using dp.isFormulaSet]) (by intro x; simp; tauto) dp

end Derivable

lemma internal_provable_iff_internal_derivable {φ : V} :
    Provable T φ ↔ Derivable T (insert φ ∅ : V) := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, by simpa using! hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, by simpa using! hb⟩

alias ⟨Provable.toDerivable, Derivable.toProvable⟩ := internal_provable_iff_internal_derivable

namespace Provable

lemma conj (ps : V)
    (ds : ∀ i < len ps, Provable T ps.[i]) : Provable T (^⋀ ps) :=
  Derivable.toProvable <| Derivable.conj _ (by simp) fun i hi ↦ (ds i hi).toDerivable

lemma disj (ps : V) {i} (hps : ∀ i < len ps, IsFormula L ps.[i])
    (hi : i < len ps) (d : Provable T ps.[i]) : Provable T (^⋁ ps) :=
  Derivable.toProvable <| Derivable.disj _ _ hps hi d.toDerivable

end Provable

end FFL.FirstOrder.Arithmetic.Bootstrapping
end

section
/-! unit: Internal.Tait.Derivation (from ProofSources/Internal/Tait/Derivation.lean) -/
section
/-! # Foundation's internal derivations become C proofs

For a Δ1 theory `U` of `ℒₛₑₜ` whose axioms translate to C theorems, every
internal derivation of a sequent `s` gives a C proof of the translation of `s`.
The free-label offset `m` must lie in a window that shrinks by one at each
`∀`-rule (whose eigenvariable takes the label `Y (m - 1)`) and moves up by one at
each shift rule; the derivation code bounds both. -/
namespace ZF209.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CKernel.Generic

namespace IntLogic
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (L : IntLogic V)

@[simp] lemma codes_imp (a b : V) : (codes : Codes V).imp a b = imp a b := rfl
@[simp] lemma codes_mem (a b : V) : (codes : Codes V).mem a b = mem a b := rfl
@[simp] lemma codes_eqc (a b : V) : (codes : Codes V).eq a b = eqc a b := rfl
@[simp] lemma codes_all (x a : V) : (codes : Codes V).all x a = all x a := rfl
@[simp] lemma codes_bot : (codes : Codes V).bot = 1 := rfl

/-- The calculus with the model's own code constructors. -/
noncomputable def T : EqLogic V where
  toCodes := codes
  Prov := L.Pr
  mp {a b} ha hab := by
    rw [pr_iff] at *; exact L.S.mp ha (by simpa using hab)
  gen x {a} ha := by rw [pr_iff] at *; simpa using L.S.gen x ha
  k a b := by rw [pr_iff]; simpa using L.S.k a b
  s a b c := by rw [pr_iff]; simpa using L.S.s a b c
  peirce a b := by rw [pr_iff]; simpa using L.S.peirce a b
  r2 d a h := by rw [pr_iff]; simpa using L.S.r2 d a h
  h1 d h := by rw [pr_iff]; simpa [Codes.head1, Codes.ex, Codes.neg] using L.S.h1 d h
  h2 d a h := by rw [pr_iff]; simpa [Codes.head2] using L.S.h2 d a h
  E := ceqv
  ok x := x ≠ rlab 0
  witness x y hxy hx hy := by
    rw [pr_iff]
    simpa using L.S.witness x y hxy ((L.ok_iff x).mpr hx) ((L.ok_iff y).mpr hy)
  eVac a b c hca hcb ha hb hc := by
    rw [pr_iff]
    simpa using L.S.eVac a b c hca hcb ((L.ok_iff a).mpr ha) ((L.ok_iff b).mpr hb)
      ((L.ok_iff c).mpr hc)
  memVac a b c hca hcb := by rw [pr_iff]; simpa using L.S.memVac a b c hca hcb
  eSymm a b ha hb := by
    rw [pr_iff]; simpa using L.S.eSymm a b ((L.ok_iff a).mpr ha) ((L.ok_iff b).mpr hb)
  eTrans a b d ha hb hd := by
    rw [pr_iff]
    simpa using L.S.eTrans a b d ((L.ok_iff a).mpr ha) ((L.ok_iff b).mpr hb) ((L.ok_iff d).mpr hd)

@[simp] lemma T_prov (x : V) : L.T.Prov x ↔ L.Pr x := Iff.rfl

end IntLogic

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The two components of a translation are complementary. -/
lemma tr_pair {q : V} (hq : IsUFormula ℒₛₑₜ q) (param : V) :
    π₂ (tr param q) = cneg (π₁ (tr param q)) ∨ π₁ (tr param q) = cneg (π₂ (tr param q)) := by
  rcases hq.case with ⟨k, r, v, hr, hv, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩ | rfl | rfl |
    ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, p₂, h₁, h₂, rfl⟩ | ⟨p₁, h₁, rfl⟩ | ⟨p₁, h₁, rfl⟩
  · simp [hr, hv, posPair]
  · simp [hr, hv, negPair]
  · simp [posPair]
  · simp [negPair]
  · simp [h₁, h₂, posPair]
  · simp [h₁, h₂, negPair]
  · simp [h₁, posPair]
  · simp [h₁, negPair]

lemma unbound_ylab (j d f : V) : Unbound (ylab j) d f := fun _ _ _ e => ylab_ne_xlab _ _ _ e

lemma envNotRes_one {x : V} (hx : NotRes x) : EnvNotRes (x ∷ (0 : V)) :=
  EnvNotRes.step (fun i hi => by simp at hi) hx

lemma envFree_ylab (j d f d' f' : V) : EnvFree (ylab j ∷ 0) d f d' f' := by
  intro i hi
  have : i = 0 := by simpa using hi
  subst this
  simp only [nth_adjoin_zero]
  exact ⟨unbound_ylab _ _ _, unbound_ylab _ _ _⟩

lemma foreign_ylab_sequent {m j : V} (hj : j < m) : Foreign (ylab j) 0 0 m 0 := by
  refine ⟨by simp [ylab], by simp, fun _ _ _ e => ylab_ne_xlab _ _ _ e, ?_, (notRes_ylab j)⟩
  intro i _ e
  have : j = m + i := by simpa [ylab] using e
  exact absurd (this ▸ hj) (by simp)

end

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma foreign_x_y (j m : V) : Foreign (xlab (0 : V) 0) (ylab j ∷ 0) 1 m 0 := by
  refine ⟨xlab_ne_zero _ _, ?_, ?_, fun _ _ => xlab_ne_ylab _ _ _, notRes_xlab _ _⟩
  · intro i hi
    have : i = 0 := by simpa using hi
    subst this; simpa using ylab_ne_xlab _ _ _
  · intro d' _ hd e
    have := (xlab_inj.mp e).2
    subst this; simp at hd

lemma foreign_y_x {j m : V} (hj : j < m) : Foreign (ylab j) (xlab (0 : V) 0 ∷ 0) 1 m 0 := by
  refine ⟨by simp [ylab], ?_, fun _ _ _ e => ylab_ne_xlab _ _ _ e, ?_, notRes_ylab j⟩
  · intro i hi
    have : i = 0 := by simpa using hi
    subst this; simpa using xlab_ne_ylab _ _ _
  · intro i _ e
    have : j = m + i := by simpa [ylab] using e
    exact absurd (this ▸ hj) (by simp)

end

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (L : IntLogic V)
open IntLogic Logic

/-! ## Propositional steps -/

lemma excluded {q : V} (hq : IsUFormula ℒₛₑₜ q) (param : V) :
    L.T.Prov (cor (π₁ (tr param q)) (π₂ (tr param q))) := by
  rcases tr_pair hq param with h | h
  · rw [h]; exact (Ctx.deduction (S := L.T.toLogic) (Γ := []) Ctx.head).empty
  · rw [h]
    have : L.T.toLogic.Ctx [cneg (cneg (π₂ (tr param q)))] (π₂ (tr param q)) := Ctx.head.dne
    exact this.deduction.empty

lemma contra {q : V} (hq : IsUFormula ℒₛₑₜ q) (param G : V) :
    L.T.Prov (imp (π₁ (tr param q)) (imp (π₂ (tr param q)) G)) := by
  rcases tr_pair hq param with h | h
  · rw [h]
    have c : L.T.toLogic.Ctx [cneg (π₁ (tr param q)), π₁ (tr param q)] G :=
      (Ctx.mp (Ctx.head.up _) Ctx.head).explosion G
    exact c.deduction.deduction.empty
  · rw [h]
    have c : L.T.toLogic.Ctx [π₂ (tr param q), cneg (π₂ (tr param q))] G :=
      (Ctx.mp Ctx.head (Ctx.head.up _)).explosion G
    exact c.deduction.deduction.empty

lemma seqC_insert {p s m : V} (h : L.T.Prov (seqC (insert p s) m)) :
    L.T.Prov (cor (chiS m p) (seqC s m)) := by
  refine L.T.mp h (seqC_elim L ?_)
  intro r hr
  rcases mem_bitInsert_iff.mp hr with rfl | hr
  · exact (Ctx.orInl (S := L.T.toLogic) (Γ := [chiS m r]) (seqC s m) Ctx.head).deduction.empty
  · exact (Ctx.orInr (S := L.T.toLogic) (chiS m p) (.mp Ctx.head (.thm (seqC_intro L hr)))
      : L.T.toLogic.Ctx [chiS m r] _).deduction.empty

/-- From `A ∨ G` and `A → G`, `G`. -/
lemma or_self_elim {A G : V} (h : L.T.Prov (cor A G)) (ha : L.T.Prov (imp A G)) : L.T.Prov G :=
  (Ctx.orElim (S := L.T.toLogic) (Γ := []) (.thm h) (.mp Ctx.head (.thm ha)) Ctx.head).empty

/-! ## The rules -/

variable {L}

lemma rule_axL {s p m : V} (hs : IsFormulaSet ℒₛₑₜ s) (hp : p ∈ s) (hn : neg ℒₛₑₜ p ∈ s) :
    L.T.Prov (seqC s m) := by
  have hq := (hs p hp).isUFormula
  have e : chiS m (neg ℒₛₑₜ p) = π₂ (tr (pair (0) ((pair (0) ((pair (m) (0)))))) p) := ((tr_neg hq _).1).symm
  have h₁ := seqC_intro L hp (m := m)
  have h₂ := seqC_intro L hn (m := m)
  rw [e] at h₂
  exact (Ctx.orElim (S := L.T.toLogic) (Γ := []) (.thm (excluded L hq _))
    (.mp Ctx.head (.thm h₁)) (.mp Ctx.head (.thm h₂))).empty

lemma rule_verum {s m : V} (h : ^⊤ ∈ s) : L.T.Prov (seqC s m) := by
  have h₁ := seqC_intro L h (m := m)
  simp only [chiS, tr_verum, posPair, pi₁_pair] at h₁
  exact L.T.mp (Ctx.deduction (S := L.T.toLogic) (Γ := []) Ctx.head).empty h₁

lemma rule_and {s p q m : V} (hs : IsFormulaSet ℒₛₑₜ s) (h : p ^⋏ q ∈ s)
    (hp : L.T.Prov (seqC (insert p s) m)) (hq : L.T.Prov (seqC (insert q s) m)) :
    L.T.Prov (seqC s m) := by
  have hpq := IsSemiformula.and.mp (hs _ h)
  have h₀ := seqC_intro L h (m := m)
  simp only [chiS, tr_and hpq.1.isUFormula hpq.2.isUFormula, posPair, pi₁_pair] at h₀
  have a := seqC_insert L hp; have b := seqC_insert L hq
  simp only [chiS] at a b
  refine (Ctx.orElim (S := L.T.toLogic) (Γ := []) (.thm a) ?_ Ctx.head).empty
  refine Ctx.orElim ((Ctx.thm b).up _) ?_ Ctx.head
  exact .mp (Ctx.andIntro (Ctx.head.up _) Ctx.head) (.thm h₀)

lemma rule_or {s p q m : V} (hs : IsFormulaSet ℒₛₑₜ s) (h : p ^⋎ q ∈ s)
    (hd : L.T.Prov (seqC (insert p (insert q s)) m)) : L.T.Prov (seqC s m) := by
  have hpq := IsSemiformula.or.mp (hs _ h)
  have h₀ := seqC_intro L h (m := m)
  simp only [chiS, tr_or hpq.1.isUFormula hpq.2.isUFormula, negPair, pi₁_pair] at h₀
  have a := seqC_insert L hd
  have b : L.T.Prov (imp (seqC (insert q s) m) (cor (chiS m q) (seqC s m))) :=
    seqC_elim L (fun r hr => by
      rcases mem_bitInsert_iff.mp hr with rfl | hr
      · exact (Ctx.orInl (S := L.T.toLogic) (Γ := [chiS m r]) (seqC s m) Ctx.head).deduction.empty
      · exact (Ctx.orInr (S := L.T.toLogic) (chiS m q) (.mp Ctx.head (.thm (seqC_intro L hr)))
          : L.T.toLogic.Ctx [chiS m r] _).deduction.empty)
  have cp := contra L hpq.1.isUFormula (pair (0) ((pair (0) ((pair (m) (0)))))) 1
  have cq := contra L hpq.2.isUFormula (pair (0) ((pair (0) ((pair (m) (0)))))) 1
  simp only [chiS] at a b
  -- `A → ¬(A' ∧ B')` and `B → ¬(A' ∧ B')`.
  have na : L.T.toLogic.Ctx [π₁ (tr (pair (0) ((pair (0) ((pair (m) (0)))))) p)]
      (cneg (cand (π₂ (tr (pair (0) ((pair (0) ((pair (m) (0)))))) p)) (π₂ (tr (pair (0) ((pair (0) ((pair (m) (0)))))) q)))) :=
    Ctx.deduction (.mp (Ctx.head.andLeft) (.mp (Ctx.head.up _) (.thm cp)))
  have nb : L.T.toLogic.Ctx [π₁ (tr (pair (0) ((pair (0) ((pair (m) (0)))))) q)]
      (cneg (cand (π₂ (tr (pair (0) ((pair (0) ((pair (m) (0)))))) p)) (π₂ (tr (pair (0) ((pair (0) ((pair (m) (0)))))) q)))) :=
    Ctx.deduction (.mp (Ctx.head.andRight) (.mp (Ctx.head.up _) (.thm cq)))
  refine (Ctx.orElim (S := L.T.toLogic) (Γ := []) (.thm a) ?_ ?_).empty
  · exact .mp (na.cut fun b hb => by rw [List.mem_singleton.mp hb]; exact Ctx.head) (.thm h₀)
  · refine Ctx.orElim (.mp Ctx.head (.thm b)) ?_ Ctx.head
    exact .mp (nb.cut fun b hb => by rw [List.mem_singleton.mp hb]; exact Ctx.head) (.thm h₀)

lemma rule_wk {s s' m : V} (h : s' ⊆ s) (hd : L.T.Prov (seqC s' m)) : L.T.Prov (seqC s m) :=
  L.T.mp hd (seqC_elim L fun r hr => seqC_intro L (h hr))

lemma rule_shift {s m : V} (hs : IsFormulaSet ℒₛₑₜ s) (hd : L.T.Prov (seqC s (m + 1))) :
    L.T.Prov (seqC (setShift ℒₛₑₜ s) m) := by
  refine L.T.mp hd (seqC_elim L fun r hr => ?_)
  have e : chiS (m + 1) r = chiS m (shift ℒₛₑₜ r) := by
    simp [chiS, tr_shift (hs r hr).isUFormula]
  rw [e]; exact seqC_intro L (shift_mem_setShift hr)

lemma rule_cut {s p m : V} (hs : IsFormulaSet ℒₛₑₜ (insert p s))
    (h₁ : L.T.Prov (seqC (insert p s) m)) (h₂ : L.T.Prov (seqC (insert (neg ℒₛₑₜ p) s) m)) :
    L.T.Prov (seqC s m) := by
  have hq := (hs p (by simp)).isUFormula
  have a := seqC_insert L h₁
  have b := seqC_insert L h₂
  have e : chiS m (neg ℒₛₑₜ p) = π₂ (tr (pair (0) ((pair (0) ((pair (m) (0)))))) p) := ((tr_neg hq _).1).symm
  rw [e] at b
  have c := contra L hq (pair (0) ((pair (0) ((pair (m) (0)))))) (seqC s m)
  simp only [chiS] at a
  refine (Ctx.orElim (S := L.T.toLogic) (Γ := []) (.thm a) ?_ Ctx.head).empty
  exact Ctx.orElim ((Ctx.thm b).up _) (.mp Ctx.head (.mp (Ctx.head.up _) (.thm c))) Ctx.head

lemma rule_axm {s p m : V} (hp : p ∈ s) (hU : L.T.Prov (chiS m p)) : L.T.Prov (seqC s m) :=
  L.T.mp hU (seqC_intro L hp)

/-- Changing the depth of a translation with one free-variable label pushed. -/
lemma depth_change {p : V} (hp : IsUFormula ℒₛₑₜ p) (j m : V) :
    L.T.Prov (ciff (π₁ (tr (pair (ylab j ∷ 0) ((pair (0) ((pair (m) (0)))))) p)) (π₁ (tr (pair (ylab j ∷ 0) ((pair (1) ((pair (m) (0)))))) p))) :=
  iff_trans' (tr_alpha L hp _ 0 0 m 0 1 (by simp) (envFree_ylab _ _ _ _ _)
      (envNotRes_one (notRes_ylab _))).1
    (tr_alpha L hp _ 0 1 m 1 0 (by simp) (envFree_ylab _ _ _ _ _)
      (envNotRes_one (notRes_ylab _))).1

lemma rule_all {s p m : V} (hs : IsFormulaSet ℒₛₑₜ s) (h : ^∀ p ∈ s)
    (hd : L.T.Prov (seqC (insert (free ℒₛₑₜ p) (setShift ℒₛₑₜ s)) m)) :
    L.T.Prov (seqC s (m + 1)) := by
  have hp1 : IsSemiformula ℒₛₑₜ 1 p := by simpa using hs _ h
  have hp := hp1.isUFormula
  set G := seqC s (m + 1)
  set Y := ylab m
  set X := xlab (0 : V) 0
  have a := seqC_insert L hd
  have hsh : L.T.Prov (imp (seqC (setShift ℒₛₑₜ s) m) G) :=
    seqC_elim L fun r hr => by
      obtain ⟨q, hq, rfl⟩ := mem_setShift_iff.mp hr
      have e : chiS m (shift ℒₛₑₜ q) = chiS (m + 1) q := by
        simp [chiS, tr_shift (hs q hq).isUFormula]
      rw [e]; exact seqC_intro L hq
  have ef : chiS m (free ℒₛₑₜ p) = π₁ (tr (pair (Y ∷ 0) ((pair (0) ((pair (m + 1) (0)))))) p) := by
    simp [chiS, tr_free hp1, Y]
  rw [ef] at a
  have dc := depth_change (L := L) hp m (m + 1)
  -- `¬G → A Y` with `A z := π₁ (tr (pair (z ∷ 0) ((pair (1) ((pair (m + 1) (0)))))) p)`.
  have h₁ : L.T.toLogic.Ctx [cneg G] (π₁ (tr (pair (Y ∷ 0) ((pair (1) ((pair (m + 1) (0)))))) p)) := by
    refine Ctx.orElim (.thm a) ?_ ?_
    · exact (Ctx.thm dc).iffMp Ctx.head
    · exact (Ctx.mp (Ctx.mp Ctx.head (.thm hsh)) (Ctx.head.up _)).explosion _
  have vG : L.Vac Y G :=
    seqC_vac L (by simp [Y, ylab]) fun q hq =>
      (tr_vac L (hs q hq).isUFormula 0 0 (m + 1) 0 Y (foreign_ylab_sequent (by simp))).1
  have h₂ : L.T.toLogic.Ctx [cneg G] (all Y (π₁ (tr (pair (Y ∷ 0) ((pair (1) ((pair (m + 1) (0)))))) p))) :=
    h₁.generalize Y fun b hb => by
      rw [List.mem_singleton.mp hb]; exact vac_neg vG
  -- rename the binder to `X`
  have hs₁ := tr_sub L hp X Y _ _ 1 (m + 1) 0 (EnvSub.head _ _ 0)
    (by simpa using unbound_xlab_self (0 : V) 0) (unbound_ylab _ _ _) (notRes_xlab _ _)
    (notRes_ylab _) (envNotRes_one (notRes_xlab _ _)) (envNotRes_one (notRes_ylab _))
  have hs₂ := tr_sub L hp Y X _ _ 1 (m + 1) 0 (EnvSub.head _ _ 0)
    (unbound_ylab _ _ _) (by simpa using unbound_xlab_self (0 : V) 0) (notRes_ylab _)
    (notRes_xlab _ _) (envNotRes_one (notRes_ylab _)) (envNotRes_one (notRes_xlab _ _))
  have fX : Foreign X (Y ∷ 0) 1 (m + 1) 0 := foreign_x_y m (m + 1)
  have fY : Foreign Y (X ∷ 0) 1 (m + 1) 0 := foreign_y_x (by simp)
  have hv₁ := tr_vac L hp _ 1 (m + 1) 0 X fX
  have hv₂ := tr_vac L hp _ 1 (m + 1) 0 Y fY
  have al := alphaAll (ylab_ne_xlab _ _ _) (notRes_ylab _).1 (notRes_xlab _ _).1
    hs₁.1 hs₂.1 hv₁.1 hv₂.1
  have h₀ := seqC_intro L h (m := m + 1)
  simp only [chiS, tr_all hp, posPair, pi₁_pair, step_mk, pfam_mk, pdep_mk, zero_add] at h₀
  have h₃ : L.T.toLogic.Ctx [cneg G] G := .mp ((Ctx.thm al).iffMp h₂) (.thm h₀)
  exact (Ctx.byContra (.mp h₃ Ctx.head)).empty

lemma rule_exs {s p t m : V} (hs : IsFormulaSet ℒₛₑₜ s) (h : ^∃ p ∈ s) (ht : IsTerm ℒₛₑₜ t)
    (hd : L.T.Prov (seqC (insert (substs1 ℒₛₑₜ t p) s) m)) : L.T.Prov (seqC s m) := by
  have hp1 : IsSemiformula ℒₛₑₜ 1 p := by simpa using hs _ h
  have hp := hp1.isUFormula
  obtain ⟨j, rfl⟩ : ∃ j, t = ^&j := by
    rcases set_term_cases.mp ht with ⟨i, hi, _⟩ | h'
    · simp at hi
    · exact h'
  set G := seqC s m
  set Y := ylab (m + j)
  set X := xlab (0 : V) 0
  have a := seqC_insert L hd
  have ef : chiS m (substs1 ℒₛₑₜ ^&j p) = π₁ (tr (pair (Y ∷ 0) ((pair (0) ((pair (m) (0)))))) p) := by
    simp [chiS, tr_substs1 hp1, Y]
  rw [ef] at a
  have dc := depth_change (L := L) hp (m + j) m
  have hs₁ := tr_sub L hp Y X _ _ 1 m 0 (EnvSub.head _ _ 0)
    (unbound_ylab _ _ _) (by simpa using unbound_xlab_self (0 : V) 0) (notRes_ylab _)
    (notRes_xlab _ _) (envNotRes_one (notRes_ylab _)) (envNotRes_one (notRes_xlab _ _))
  have fX : Foreign X (Y ∷ 0) 1 m 0 := foreign_x_y (m + j) m
  have hv := tr_vac L hp _ 1 m 0 X fX
  have sp := specialize (xlab_ne_ylab _ _ _) (notRes_xlab _ _).1 (notRes_ylab _).1 hs₁.2 hv.2
  have c := contra L hp (pair (Y ∷ 0) ((pair (1) ((pair (m) (0)))))) 1
  have h₀ := seqC_intro L h (m := m)
  simp only [chiS, tr_exs hp, negPair, pi₁_pair, step_mk, pfam_mk, pdep_mk, zero_add] at h₀
  -- `A Y → ¬∀X B X`
  have na : L.T.toLogic.Ctx [π₁ (tr (pair (Y ∷ 0) ((pair (1) ((pair (m) (0)))))) p)]
      (cneg (all X (π₂ (tr (pair (X ∷ 0) ((pair (1) ((pair (m) (0)))))) p)))) :=
    Ctx.deduction (.mp (.mp Ctx.head (.thm sp)) (.mp (Ctx.head.up _) (.thm c)))
  refine (Ctx.orElim (S := L.T.toLogic) (Γ := []) (.thm a) ?_ Ctx.head).empty
  have hA : L.T.toLogic.Ctx [π₁ (tr (pair (Y ∷ 0) ((pair (0) ((pair (m) (0)))))) p)] (π₁ (tr (pair (Y ∷ 0) ((pair (1) ((pair (m) (0)))))) p)) :=
    (Ctx.thm dc).iffMp Ctx.head
  exact .mp (na.cut fun b hb => by rw [List.mem_singleton.mp hb]; exact hA) (.thm h₀)

/-! ## The induction -/

variable (L)

/-- Every internal derivation translates to a C proof of its sequent, at every
free-label offset in the window `d ≤ m`, `m + d ≤ M`. -/
theorem derivation_tr (U : Theory ℒₛₑₜ) [U.Δ₁]
    (hU : ∀ p ∈ U.Δ₁Class (V := V), ∀ m, L.T.Prov (chiS m p)) (M : V) {d : V}
    (hd : Derivation U d) : ∀ m ≤ M, d ≤ m → m + d ≤ M → L.Pr (seqC (fstIdx d) m) := by
  have hP : 𝚺ᴬ₁-Predicate (fun d : V => ∀ m ≤ M, d ≤ m → m + d ≤ M → L.Pr (seqC (fstIdx d) m)) := by
    unfold seqC; aesop (config := { terminal := true }) (rule_sets := [Definability])
  apply Derivation.induction1 𝚺 hP hd
  · intro s hs p hp hn m _ _ _
    simpa using rule_axL hs hp hn
  · intro s hs h m _ _ _
    simpa using rule_verum h
  · intro s hs p q dp dq hpq hdp hdq ihp ihq m hm hdm hmM
    have lp : dp < andIntro s p q dp dq := by simp
    have lq : dq < andIntro s p q dp dq := by simp
    simp only [fstIdx_andIntro]
    refine rule_and hs hpq ?_ ?_
    · simpa [hdp.1] using ihp m hm (le_trans lp.le hdm) (le_trans (add_le_add (le_refl m) lp.le) hmM)
    · simpa [hdq.1] using ihq m hm (le_trans lq.le hdm) (le_trans (add_le_add (le_refl m) lq.le) hmM)
  · intro s hs p q d₀ hpq hd₀ ih m hm hdm hmM
    have l : d₀ < orIntro s p q d₀ := by simp
    simp only [fstIdx_orIntro]
    exact rule_or hs hpq (by
      simpa [hd₀.1] using ih m hm (le_trans l.le hdm) (le_trans (add_le_add (le_refl m) l.le) hmM))
  · intro s hs p d₀ hp hd₀ ih m hm hdm hmM
    have l : d₀ < allIntro s p d₀ := by simp
    simp only [fstIdx_allIntro]
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · exact absurd (lt_of_lt_of_le l hdm) (by simp)
    · refine rule_all hs hp ?_
      have hd₀m : d₀ ≤ m := le_iff_lt_succ.mpr (lt_of_lt_of_le l hdm)
      simpa [hd₀.1] using ih m (le_trans (by simp) hm) hd₀m
        (le_trans (add_le_add (le_refl m) l.le)
          (le_trans (add_le_add (le_add_of_nonneg_right (by simp) : m ≤ m + 1) (le_refl _)) hmM))
  · intro s hs p t d₀ hp ht hd₀ ih m hm hdm hmM
    have l : d₀ < exsIntro s p t d₀ := by simp
    simp only [fstIdx_exsIntro]
    exact rule_exs hs hp ht (by
      simpa [hd₀.1] using ih m hm (le_trans l.le hdm) (le_trans (add_le_add (le_refl m) l.le) hmM))
  · intro s hs d₀ hsub hd₀ ih m hm hdm hmM
    have l : d₀ < wkRule s d₀ := by simp
    simp only [fstIdx_wkRule]
    exact rule_wk hsub (ih m hm (le_trans l.le hdm) (le_trans (add_le_add (le_refl m) l.le) hmM))
  · intro s hs d₀ he hd₀ ih m hm hdm hmM
    have l : d₀ < shiftRule s d₀ := by simp
    simp only [fstIdx_shiftRule]
    rw [he]
    have hl : d₀ + 1 ≤ shiftRule s d₀ := lt_iff_succ_le.mp l
    refine rule_shift hd₀.isFormulaSet (ih (m + 1) ?_ ?_ ?_)
    · exact le_trans (add_le_add (le_refl m) (le_trans (le_add_of_nonneg_left (by simp)) hl)) hmM
    · exact le_trans (le_trans l.le hdm) (by simp)
    · calc m + 1 + d₀ = m + (d₀ + 1) := by ring
        _ ≤ m + shiftRule s d₀ := add_le_add (le_refl m) hl
        _ ≤ M := hmM
  · intro s hs p d₁ d₂ hd₁ hd₂ ih₁ ih₂ m hm hdm hmM
    have l₁ : d₁ < cutRule s p d₁ d₂ := by simp
    have l₂ : d₂ < cutRule s p d₁ d₂ := by simp
    simp only [fstIdx_cutRule]
    refine rule_cut hd₁.isFormulaSet ?_ ?_
    · simpa [hd₁.1] using ih₁ m hm (le_trans l₁.le hdm) (le_trans (add_le_add (le_refl m) l₁.le) hmM)
    · simpa [hd₂.1] using ih₂ m hm (le_trans l₂.le hdm) (le_trans (add_le_add (le_refl m) l₂.le) hmM)
  · intro s hs p hp hpU m _ _ _
    simpa using rule_axm hp (hU p hpU m)

/-- An internal refutation of `U` gives an internal C proof of the falsity code. -/
theorem refutation_tr (U : Theory ℒₛₑₜ) [U.Δ₁]
    (hU : ∀ p ∈ U.Δ₁Class (V := V), ∀ m, L.T.Prov (chiS m p))
    (h : Bootstrapping.Provable U (^⊥ : V)) : L.Pr 1 := by
  obtain ⟨d, hd⟩ := h
  have hs := derivation_tr L U hU (d + d) hd.2 d (by simp) le_rfl le_rfl
  rw [hd.1] at hs
  have e : L.T.Prov (imp (seqC ({^⊥} : V) d) 1) := seqC_elim L fun r hr => by
    have : r = ^⊥ := by simpa using hr
    subst this
    simp only [chiS, tr_falsum, negPair, pi₁_pair]
    exact L.T.toLogic.dne 1
  exact L.T.mp hs e

end

end ZF209.Internal.Tait
end

section
/-! unit: CKernel.Equality (from ProofSources/CKernel/Equality.lean) -/
section
/-! # Equality in the machine's calculus

The heads transport membership forward along primitive equality only. The
pointed gate gives the backward direction: to show `a = b → w ∈ b → w ∈ a`,
assume `w ∉ a` and take the hull `C` of the relation `R z := w ∉ z` (the gate's
own label is the code of `R`). Then `a ∈ C`, hence `b ∈ C`; every member of `C`
omits `w`, and a witness `z` with `b = z` carries both `b ∈ C` and `w ∈ b`
forward to `z`, a contradiction. Only forward transport is ever used.

With both directions, primitive equality implies the defined equality
`ceq z a b := ∀z (z ∈ a ↔ z ∈ b) ∧ ∀z (a ∈ z ↔ b ∈ z)`, which is symmetric
and transitive by pure quantifier reasoning; this gives `EqLogic`. -/
namespace ZF209.CKernel.Generic

universe u

namespace Codes
variable {X : Type u} (K : Codes X)

/-- The defined equality, binding `z`. -/
def ceq (z a b : X) : X :=
  K.and (K.all z (K.iff (K.mem z a) (K.mem z b))) (K.all z (K.iff (K.mem a z) (K.mem b z)))

/-- The relations whose hulls give backward transport. -/
def relIn (a b w : X) : X := K.and (K.neg (K.mem w a)) (K.imp (K.mem b b) (K.mem b b))
def relOut (a b w : X) : X := K.and (K.neg (K.mem a w)) (K.imp (K.mem b b) (K.mem b b))

/-- The body of the gate's hull condition. -/
def hullBody (A D H : X) : X :=
  K.imp (K.all A (K.imp (K.mem A D) (K.mem A H)))
    (K.all H (K.imp A (K.neg (K.all H (K.imp A (K.neg (K.mem H A)))))))

lemma gateBody_eq (A D H : X) : K.gateBody A D H =
    K.imp (K.all H (K.imp (K.mem H A) (K.neg (K.all D (K.imp A (K.neg (K.all D
      (K.hullBody A D H))))))))
      (K.neg (K.imp A (K.mem H A))) := rfl

end Codes

namespace Sys
variable {X : Type u} (S : Sys X)
open Logic

/-- The gate without its vacuity parts. -/
theorem notQGate (a b c : X) (hca : c ≠ a) (hcb : c ≠ b) :
    S.Prov (S.neg (S.qGate a b c)) := by
  have g : S.toLogic.Ctx [] (S.bundle a b c) := .thm (S.gate a b c hca hcb)
  have hq : S.toLogic.Ctx [S.qGate a b c]
      (S.imp (S.eqVac a b c) (S.imp (S.memVac a b c) (S.qGate a b c))) :=
    (Ctx.head.lift _).lift _
  exact (Ctx.mp hq (g.up _)).deduction.empty

/-- Members of a hull satisfy the relation, when the relation does not mention
the gate's second label. -/
theorem hull_proj (a β R : X) (hR : S.Prov (S.imp R (S.all β R))) (Z : X) :
    S.Prov (S.imp (S.all a (S.imp (S.mem a R) (S.neg (S.all β (S.imp R (S.neg Z))))))
      (S.all a (S.imp (S.mem a R) R))) := by
  have hn : S.Prov (S.imp (S.neg R) (S.all β (S.neg R))) := S.toLogic.negationVacuity β R hR
  have hk : S.Prov (S.imp (S.all β (S.neg R)) (S.all β (S.imp R (S.neg Z)))) := by
    refine S.toLogic.liftImp β ?_
    have c : S.toLogic.Ctx [R, S.neg R] (S.neg Z) := (Ctx.mp Ctx.head (Ctx.head.up _)).explosion _
    exact c.deduction.deduction.empty
  have hq : S.Prov (S.imp (S.neg (S.all β (S.imp R (S.neg Z)))) R) := by
    have c : S.toLogic.Ctx [S.neg R, S.neg (S.all β (S.imp R (S.neg Z)))] S.bot :=
      Ctx.mp (Ctx.mp (Ctx.mp Ctx.head (.thm hn)) (.thm hk)) (Ctx.head.up _)
    exact c.deduction.dne.deduction.empty
  refine S.toLogic.liftImp a ?_
  have c : S.toLogic.Ctx [S.mem a R, S.imp (S.mem a R) (S.neg (S.all β (S.imp R (S.neg Z))))] R :=
    .mp (.mp Ctx.head (Ctx.head.up _)) (.thm hq)
  exact c.deduction.deduction.empty

/-- Using a hull: inside the hull's scope, its members satisfy `R` and `a ∈ C`
follows from `R`. The label `R` (the code of the relation) must differ from `a`
and `β`, and the context and goal must not mention it. -/
theorem hull_elim {a β R G : X} {Γ : List X} (hca : R ≠ a) (hcb : R ≠ β)
    (hR : S.Prov (S.imp R (S.all β R)))
    (hvac : ∀ h, h ∈ Γ → S.Prov (S.imp h (S.all R h)))
    (hG : S.Prov (S.imp G (S.all R G)))
    (body : S.toLogic.Ctx (S.imp R (S.mem a R) :: S.all a (S.imp (S.mem a R) R) :: Γ) G) :
    S.toLogic.Ctx Γ G := by
  have hb : S.toLogic.Ctx (S.imp R (S.mem a R) ::
      S.all a (S.imp (S.mem a R) (S.neg (S.all β (S.imp R (S.neg (S.all β
        (S.hullBody R β a))))))) :: S.neg G :: Γ) S.bot := by
    have hp : S.toLogic.Ctx (S.imp R (S.mem a R) ::
        S.all a (S.imp (S.mem a R) (S.neg (S.all β (S.imp R (S.neg (S.all β
          (S.hullBody R β a))))))) :: S.neg G :: Γ) (S.all a (S.imp (S.mem a R) R)) :=
      .mp (Ctx.head.up _) (.thm (S.hull_proj a β R hR _))
    have hg : S.toLogic.Ctx (S.imp R (S.mem a R) ::
        S.all a (S.imp (S.mem a R) (S.neg (S.all β (S.imp R (S.neg (S.all β
          (S.hullBody R β a))))))) :: S.neg G :: Γ) G :=
      body.cut fun h hh => by
        rcases List.mem_cons.mp hh with rfl | hh
        · exact Ctx.head
        rcases List.mem_cons.mp hh with rfl | hh
        · exact hp
        · exact .hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh)))
    exact .mp hg ((Ctx.head.up _).up _)
  have hgb : S.toLogic.Ctx (S.neg G :: Γ) (S.gateBody R β a) := by
    rw [Codes.gateBody_eq]; exact hb.deduction.deduction
  have hq : S.toLogic.Ctx (S.neg G :: Γ) (S.qGate a β R) :=
    hgb.generalize R fun h hh => by
      rcases List.mem_cons.mp hh with rfl | hh
      · exact S.toLogic.negationVacuity R G hG
      · exact hvac h hh
  exact Ctx.byContra (.mp hq (.thm (S.notQGate a β R hca hcb)))

/-- A member of a hull omitting `w` from all members cannot contain `w`. -/
theorem hull_omits_in (a b w C : X) (hab : a ≠ b) (haw : a ≠ w) (haC : a ≠ C) :
    S.Prov (S.imp (S.all a (S.imp (S.mem a C) (S.neg (S.mem w a))))
      (S.imp (S.mem b C) (S.imp (S.mem w b) S.bot))) := by
  have t : S.Prov (S.imp (S.mem b C) (S.imp (S.mem w b)
      (S.imp (S.imp (S.mem a C) (S.neg (S.mem w a))) (S.imp (S.eq b a) S.bot)))) := by
    have c : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem w a)), S.mem w b,
        S.mem b C] S.bot := by
      have h1 : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem w a)), S.mem w b,
          S.mem b C] (S.mem a C) := .mp Ctx.head (.mp (((Ctx.head.up _).up _).up _) (.thm (S.h3 b C a)))
      have h2 : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem w a)), S.mem w b,
          S.mem b C] (S.mem w a) := .mp ((Ctx.head.up _).up _) (.mp Ctx.head (.thm (S.h4 b a w)))
      exact .mp h2 (.mp h1 (Ctx.head.up _))
    exact c.deduction.deduction.deduction.deduction.empty
  have c : S.toLogic.Ctx [S.mem w b, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem w a)))]
      S.bot := by
    have g : S.toLogic.Ctx [S.mem w b, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem w a)))]
        _ := .thm (S.gen a t)
    have v1 : S.toLogic.Ctx [S.mem w b, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem w a)))]
        (S.all a (S.mem b C)) := .mp (Ctx.head.up _) (.thm (S.memVacuity b C a hab haC))
    have v2 : S.toLogic.Ctx [S.mem w b, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem w a)))]
        (S.all a (S.mem w b)) := .mp Ctx.head (.thm (S.memVacuity w b a haw hab))
    have g3 := Ctx.forallMp a ((Ctx.head.up _).up _) (Ctx.forallMp a v2 (Ctx.forallMp a v1 g))
    exact Ctx.existsElim a (S.toLogic.botVacuity a) g3 (.thm (S.h5 a b))
  exact c.deduction.deduction.deduction.empty

/-- A member of a hull whose members are all outside `w` is not in `w`. -/
theorem hull_omits_out (a b w C : X) (hab : a ≠ b) (haw : a ≠ w) (haC : a ≠ C) :
    S.Prov (S.imp (S.all a (S.imp (S.mem a C) (S.neg (S.mem a w))))
      (S.imp (S.mem b C) (S.imp (S.mem b w) S.bot))) := by
  have t : S.Prov (S.imp (S.mem b C) (S.imp (S.mem b w)
      (S.imp (S.imp (S.mem a C) (S.neg (S.mem a w))) (S.imp (S.eq b a) S.bot)))) := by
    have c : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem a w)), S.mem b w,
        S.mem b C] S.bot := by
      have h1 : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem a w)), S.mem b w,
          S.mem b C] (S.mem a C) := .mp Ctx.head (.mp (((Ctx.head.up _).up _).up _) (.thm (S.h3 b C a)))
      have h2 : S.toLogic.Ctx [S.eq b a, S.imp (S.mem a C) (S.neg (S.mem a w)), S.mem b w,
          S.mem b C] (S.mem a w) := .mp Ctx.head (.mp ((Ctx.head.up _).up _) (.thm (S.h3 b w a)))
      exact .mp h2 (.mp h1 (Ctx.head.up _))
    exact c.deduction.deduction.deduction.deduction.empty
  have c : S.toLogic.Ctx [S.mem b w, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem a w)))]
      S.bot := by
    have g : S.toLogic.Ctx [S.mem b w, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem a w)))]
        _ := .thm (S.gen a t)
    have v1 : S.toLogic.Ctx [S.mem b w, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem a w)))]
        (S.all a (S.mem b C)) := .mp (Ctx.head.up _) (.thm (S.memVacuity b C a hab haC))
    have v2 : S.toLogic.Ctx [S.mem b w, S.mem b C, S.all a (S.imp (S.mem a C) (S.neg (S.mem a w)))]
        (S.all a (S.mem b w)) := .mp Ctx.head (.thm (S.memVacuity b w a hab haw))
    have g3 := Ctx.forallMp a ((Ctx.head.up _).up _) (Ctx.forallMp a v2 (Ctx.forallMp a v1 g))
    exact Ctx.existsElim a (S.toLogic.botVacuity a) g3 (.thm (S.h5 a b))
  exact c.deduction.deduction.deduction.empty

lemma relIn_vac {a b w β : X} (hw : β ≠ w) (ha : β ≠ a) (hb : β ≠ b) :
    S.Prov (S.imp (S.relIn a b w) (S.all β (S.relIn a b w))) :=
  S.toLogic.andVacuity β _ _ (S.toLogic.negationVacuity β _ (S.memVacuity w a β hw ha))
    (S.toLogic.implicationVacuity β _ _ (S.memVacuity b b β hb hb) (S.memVacuity b b β hb hb))

lemma relOut_vac {a b w β : X} (hw : β ≠ w) (ha : β ≠ a) (hb : β ≠ b) :
    S.Prov (S.imp (S.relOut a b w) (S.all β (S.relOut a b w))) :=
  S.toLogic.andVacuity β _ _ (S.toLogic.negationVacuity β _ (S.memVacuity a w β ha hw))
    (S.toLogic.implicationVacuity β _ _ (S.memVacuity b b β hb hb) (S.memVacuity b b β hb hb))

/-- Backward transport into a member position. The gate's labels are the code
`c` of `relIn a b w` and a label `β` foreign to it. -/
theorem backIn (a b w β : X) (hab : a ≠ b) (haw : a ≠ w)
    (hca : S.relIn a b w ≠ a) (hcb : S.relIn a b w ≠ b) (hcw : S.relIn a b w ≠ w)
    (hcβ : S.relIn a b w ≠ β) (hβa : β ≠ a) (hβb : β ≠ b) (hβw : β ≠ w) :
    S.Prov (S.imp (S.eq a b) (S.imp (S.mem w b) (S.mem w a))) := by
  set R := S.relIn a b w
  have body : S.toLogic.Ctx (S.imp R (S.mem a R) :: S.all a (S.imp (S.mem a R) R) ::
      [S.neg (S.mem w a), S.mem w b, S.eq a b]) S.bot := by
    have hR : S.toLogic.Ctx (S.imp R (S.mem a R) :: S.all a (S.imp (S.mem a R) R) ::
        [S.neg (S.mem w a), S.mem w b, S.eq a b]) R :=
      Ctx.andIntro ((Ctx.head.up _).up _) (.thm (S.toLogic.identity _))
    have haR := Ctx.mp hR Ctx.head
    have hbR : S.toLogic.Ctx (S.imp R (S.mem a R) :: S.all a (S.imp (S.mem a R) R) ::
        [S.neg (S.mem w a), S.mem w b, S.eq a b]) (S.mem b R) :=
      .mp ((((Ctx.head.up _).up _).up _).up _) (.mp haR (.thm (S.h3 a R b)))
    have proj : S.Prov (S.imp (S.imp (S.mem a R) R) (S.imp (S.mem a R) (S.neg (S.mem w a)))) := by
      have c : S.toLogic.Ctx [S.mem a R, S.imp (S.mem a R) R] (S.neg (S.mem w a)) :=
        (Ctx.mp Ctx.head (Ctx.head.up _)).andLeft
      exact c.deduction.deduction.empty
    have hall : S.toLogic.Ctx (S.imp R (S.mem a R) :: S.all a (S.imp (S.mem a R) R) ::
        [S.neg (S.mem w a), S.mem w b, S.eq a b])
        (S.all a (S.imp (S.mem a R) (S.neg (S.mem w a)))) :=
      .mp (Ctx.head.up _) (.thm (S.toLogic.liftImp a proj))
    exact .mp (((Ctx.head.up _).up _).up _) (.mp hbR (.mp hall (.thm (S.hull_omits_in a b w R hab haw hca.symm))))
  have h := S.hull_elim hca hcβ (S.relIn_vac hβw hβa hβb) (Γ := [S.neg (S.mem w a), S.mem w b, S.eq a b])
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact S.toLogic.negationVacuity R _ (S.memVacuity w a R hcw hca)
      · exact S.memVacuity w b R hcw hcb
      · exact S.eqVacuity a b R hca hcb)
    (S.toLogic.botVacuity R) body
  exact (Ctx.byContra h).deduction.deduction.empty

/-- Backward transport out of a member position. -/
theorem backOut (a b w β : X) (hab : a ≠ b) (haw : a ≠ w)
    (hca : S.relOut a b w ≠ a) (hcb : S.relOut a b w ≠ b) (hcw : S.relOut a b w ≠ w)
    (hcβ : S.relOut a b w ≠ β) (hβa : β ≠ a) (hβb : β ≠ b) (hβw : β ≠ w) :
    S.Prov (S.imp (S.eq a b) (S.imp (S.mem b w) (S.mem a w))) := by
  set R := S.relOut a b w
  have body : S.toLogic.Ctx (S.imp R (S.mem a R) :: S.all a (S.imp (S.mem a R) R) ::
      [S.neg (S.mem a w), S.mem b w, S.eq a b]) S.bot := by
    have hR : S.toLogic.Ctx (S.imp R (S.mem a R) :: S.all a (S.imp (S.mem a R) R) ::
        [S.neg (S.mem a w), S.mem b w, S.eq a b]) R :=
      Ctx.andIntro ((Ctx.head.up _).up _) (.thm (S.toLogic.identity _))
    have haR := Ctx.mp hR Ctx.head
    have hbR : S.toLogic.Ctx (S.imp R (S.mem a R) :: S.all a (S.imp (S.mem a R) R) ::
        [S.neg (S.mem a w), S.mem b w, S.eq a b]) (S.mem b R) :=
      .mp ((((Ctx.head.up _).up _).up _).up _) (.mp haR (.thm (S.h3 a R b)))
    have proj : S.Prov (S.imp (S.imp (S.mem a R) R) (S.imp (S.mem a R) (S.neg (S.mem a w)))) := by
      have c : S.toLogic.Ctx [S.mem a R, S.imp (S.mem a R) R] (S.neg (S.mem a w)) :=
        (Ctx.mp Ctx.head (Ctx.head.up _)).andLeft
      exact c.deduction.deduction.empty
    have hall : S.toLogic.Ctx (S.imp R (S.mem a R) :: S.all a (S.imp (S.mem a R) R) ::
        [S.neg (S.mem a w), S.mem b w, S.eq a b])
        (S.all a (S.imp (S.mem a R) (S.neg (S.mem a w)))) :=
      .mp (Ctx.head.up _) (.thm (S.toLogic.liftImp a proj))
    exact .mp (((Ctx.head.up _).up _).up _) (.mp hbR (.mp hall (.thm (S.hull_omits_out a b w R hab haw hca.symm))))
  have h := S.hull_elim hca hcβ (S.relOut_vac hβw hβa hβb) (Γ := [S.neg (S.mem a w), S.mem b w, S.eq a b])
    (fun h hh => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact S.toLogic.negationVacuity R _ (S.memVacuity a w R hca hcw)
      · exact S.memVacuity b w R hcb hcw
      · exact S.eqVacuity a b R hca hcb)
    (S.toLogic.botVacuity R) body
  exact (Ctx.byContra h).deduction.deduction.empty

/-! ## The defined equality -/

/-- Primitive equality implies the defined one, given backward transport. -/
theorem eq_ceq {z a b : X} (hza : z ≠ a) (hzb : z ≠ b)
    (hin : S.Prov (S.imp (S.eq a b) (S.imp (S.mem z b) (S.mem z a))))
    (hout : S.Prov (S.imp (S.eq a b) (S.imp (S.mem b z) (S.mem a z)))) :
    S.Prov (S.imp (S.eq a b) (S.ceq z a b)) := by
  have v : ∀ h, h ∈ [S.eq a b] → S.Prov (S.imp h (S.all z h)) := fun h hh => by
    rw [List.mem_singleton.mp hh]; exact S.eqVacuity a b z hza hzb
  have i1 : S.toLogic.Ctx [S.eq a b] (S.iff (S.mem z a) (S.mem z b)) :=
    Ctx.iffIntro (.mp Ctx.head (.mp (Ctx.head.up _) (.thm (S.h4 a b z))))
      (.mp Ctx.head (.mp (Ctx.head.up _) (.thm hin)))
  have i2 : S.toLogic.Ctx [S.eq a b] (S.iff (S.mem a z) (S.mem b z)) :=
    Ctx.iffIntro (.mp (Ctx.head.up _) (.mp Ctx.head (.thm (S.h3 a z b))))
      (.mp Ctx.head (.mp (Ctx.head.up _) (.thm hout)))
  exact (Ctx.andIntro (i1.generalize z v) (i2.generalize z v)).deduction.empty

/-- The defined equality is symmetric. -/
theorem ceq_symm (z a b : X) : S.Prov (S.imp (S.ceq z a b) (S.ceq z b a)) := by
  have sw : ∀ p q : X, S.Prov (S.imp (S.all z (S.iff p q)) (S.all z (S.iff q p))) := fun p q =>
    S.toLogic.liftImp z (Ctx.iffSymm (S := S.toLogic) (Γ := [S.iff p q]) Ctx.head).deduction.empty
  have c : S.toLogic.Ctx [S.ceq z a b] (S.ceq z b a) :=
    Ctx.andIntro (.mp Ctx.head.andLeft (.thm (sw _ _))) (.mp Ctx.head.andRight (.thm (sw _ _)))
  exact c.deduction.empty

/-- The defined equality is transitive. -/
theorem ceq_trans (z a b d : X) :
    S.Prov (S.imp (S.ceq z a b) (S.imp (S.ceq z b d) (S.ceq z a d))) := by
  have tr : ∀ p q r : X, S.Prov (S.imp (S.all z (S.iff p q))
      (S.imp (S.all z (S.iff q r)) (S.all z (S.iff p r)))) := fun p q r => by
    have t : S.Prov (S.imp (S.iff p q) (S.imp (S.iff q r) (S.iff p r))) :=
      (Ctx.iffTrans (S := S.toLogic) (Γ := [S.iff q r, S.iff p q]) (Ctx.head.up _) Ctx.head
        |>.deduction.deduction.empty)
    have c : S.toLogic.Ctx [S.all z (S.iff q r), S.all z (S.iff p q)] (S.all z (S.iff p r)) :=
      Ctx.forallMp z Ctx.head (Ctx.forallMp z (Ctx.head.up _) (.thm (S.gen z t)))
    exact c.deduction.deduction.empty
  have c : S.toLogic.Ctx [S.ceq z b d, S.ceq z a b] (S.ceq z a d) :=
    Ctx.andIntro (.mp (Ctx.head.andLeft) (.mp (Ctx.head.up _).andLeft (.thm (tr _ _ _))))
      (.mp (Ctx.head.andRight) (.mp (Ctx.head.up _).andRight (.thm (tr _ _ _))))
  exact c.deduction.deduction.empty

/-- The defined equality is vacuous in labels other than its arguments and `z`. -/
theorem ceq_vac {z a b c : X} (hz : c ≠ z) (ha : c ≠ a) (hb : c ≠ b) :
    S.Prov (S.imp (S.ceq z a b) (S.all c (S.ceq z a b))) :=
  S.toLogic.andVacuity c _ _
    (S.toLogic.universalVacuity c z _ (S.toLogic.iffVacuity c _ _
      (S.memVacuity z a c hz ha) (S.memVacuity z b c hz hb)))
    (S.toLogic.universalVacuity c z _ (S.toLogic.iffVacuity c _ _
      (S.memVacuity a z c ha hz) (S.memVacuity b z c hb hz)))

/-- The calculus with the defined equality, given backward transport for
distinct labels. -/
def toEqLogic (z : X)
    (hin : ∀ a b w, a ≠ b → a ≠ w → b ≠ w →
      S.Prov (S.imp (S.eq a b) (S.imp (S.mem w b) (S.mem w a))))
    (hout : ∀ a b w, a ≠ b → a ≠ w → b ≠ w →
      S.Prov (S.imp (S.eq a b) (S.imp (S.mem b w) (S.mem a w)))) : EqLogic X where
  toLogic := S.toLogic
  E := S.ceq z
  ok x := x ≠ z
  witness x y hxy hx hy := by
    have h : S.Prov (S.imp (S.eq y x) (S.ceq z y x)) :=
      S.eq_ceq (Ne.symm hy) (Ne.symm hx) (hin y x z hxy.symm hy hx) (hout y x z hxy.symm hy hx)
    exact S.mp (S.h5 x y) (S.toLogic.existsMono x h)
  eVac a b c hca hcb _ _ hc := S.ceq_vac hc hca hcb
  memVac := S.memVacuity
  eSymm a b _ _ := S.ceq_symm z a b
  eTrans a b d _ _ _ := S.ceq_trans z a b d

end Sys

end ZF209.CKernel.Generic
end

section
/-! unit: Internal.EqModel (from ProofSources/Internal/EqModel.lean) -/
section
/-! # The defined equality in a model

The backward-transport lemmas of `CKernel.Equality` need the gate's label (the
code of the hull relation) and an auxiliary label to differ from the labels
involved; in a model of arithmetic codes exceed their labels, so the relation's
code and its successor will do. -/
namespace ZF209.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open CKernel.Generic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma lt_mem_left (a b : V) : a < mem a b :=
  lt_of_le_of_lt (le_trans (le_cantor_left a b) (le_four_mul _)) (by simp [mem])

lemma lt_mem_right (a b : V) : b < mem a b :=
  lt_of_le_of_lt (le_trans (le_cantor_right a b) (le_four_mul _)) (by simp [mem])

/-- Both arguments of `cand` are bounded by it. -/
lemma left_le_cand (a b : V) : a ≤ cand a b :=
  le_trans (left_le_imp a (cneg b)) (left_le_imp _ 1)

lemma right_le_cand (a b : V) : b ≤ cand a b :=
  le_trans (left_le_imp b 1) (le_trans (right_le_imp a (cneg b)) (left_le_imp _ 1))

lemma relIn_gt (a b w : V) :
    a < (codes : Codes V).relIn a b w ∧ b < (codes : Codes V).relIn a b w ∧
      w < (codes : Codes V).relIn a b w := by
  have h₁ : mem w a ≤ (codes : Codes V).relIn a b w :=
    le_trans (left_le_imp _ 1) (left_le_cand _ _)
  have h₂ : mem b b ≤ (codes : Codes V).relIn a b w :=
    le_trans (left_le_imp _ _) (right_le_cand _ _)
  exact ⟨lt_of_lt_of_le (lt_mem_right w a) h₁, lt_of_lt_of_le (lt_mem_left b b) h₂,
    lt_of_lt_of_le (lt_mem_left w a) h₁⟩

lemma relOut_gt (a b w : V) :
    a < (codes : Codes V).relOut a b w ∧ b < (codes : Codes V).relOut a b w ∧
      w < (codes : Codes V).relOut a b w := by
  have h₁ : mem a w ≤ (codes : Codes V).relOut a b w :=
    le_trans (left_le_imp _ 1) (left_le_cand _ _)
  have h₂ : mem b b ≤ (codes : Codes V).relOut a b w :=
    le_trans (left_le_imp _ _) (right_le_cand _ _)
  exact ⟨lt_of_lt_of_le (lt_mem_left a w) h₁, lt_of_lt_of_le (lt_mem_left b b) h₂,
    lt_of_lt_of_le (lt_mem_right a w) h₁⟩

variable {D : 𝚺ᴬ₁.Semisentence 1}

/-- The calculus with the defined equality binding `z`. -/
noncomputable def ProvRules.eqLogic (h : ProvRules D V) (z : V) : EqLogic V :=
  h.sys.toEqLogic z
    (fun a b w hab haw _ => by
      obtain ⟨ha, hb, hw⟩ := relIn_gt (V := V) a b w
      exact h.sys.backIn a b w ((codes : Codes V).relIn a b w + 1) hab haw ha.ne' hb.ne' hw.ne'
        (ne_of_lt (lt_add_one _))
        (ne_of_gt (lt_trans ha (by simp))) (ne_of_gt (lt_trans hb (by simp)))
        (ne_of_gt (lt_trans hw (by simp))))
    (fun a b w hab haw _ => by
      obtain ⟨ha, hb, hw⟩ := relOut_gt (V := V) a b w
      exact h.sys.backOut a b w ((codes : Codes V).relOut a b w + 1) hab haw ha.ne' hb.ne' hw.ne'
        (ne_of_lt (lt_add_one _))
        (ne_of_gt (lt_trans ha (by simp))) (ne_of_gt (lt_trans hb (by simp)))
        (ne_of_gt (lt_trans hw (by simp))))

end ZF209.Internal
end

section
/-! unit: Internal.Tait.Instance (from ProofSources/Internal/Tait/Instance.lean) -/
section
/-! # The machine's calculus as the logic pass's calculus

A Σ1 provability predicate closed under the machine's rules gives an
`IntLogic`, with the defined equality binding the reserved label `rlab 0`. So
an internal refutation of a set-language theory whose axioms translate to such
theorems gives an internal proof of the falsity code. -/
namespace ZF209.Internal.Tait
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {D : 𝚺ᴬ₁.Semisentence 1}

/-- The logic pass's calculus from the machine's rules. -/
noncomputable def _root_.ZF209.Internal.ProvRules.intLogic (h : ProvRules D V) : IntLogic V where
  D := D
  S := h.eqLogic (rlab 0)
  codes_eq := rfl
  prov_iff _ := Iff.rfl
  E_eq _ _ := rfl
  ok_iff _ := Iff.rfl

/-- Internal refutations of a set-language theory become proofs of `1`. -/
theorem _root_.ZF209.Internal.ProvRules.refutation [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (h : ProvRules D V) (U : Theory ℒₛₑₜ) [U.Δ₁]
    (hU : ∀ p ∈ U.Δ₁Class (V := V), ∀ m, D.val.Evalb ![chiS m p])
    (hr : Bootstrapping.Provable U (^⊥ : V)) : D.val.Evalb ![(1 : V)] :=
  refutation_tr h.intLogic U hU hr

end ZF209.Internal.Tait
end

section
/-! unit: Halting.Craig (from ProofSources/Halting/Craig.lean) -/
section
/-! # Craig-padded theories over C-traces

For a code function `g` with a uniform Σ1 graph, the theory `craigTheory L G` has the axioms
`s ⋏ ⊤ⁿ` where `s` is a sentence and `n` is a `cRule`-trace containing `chiS 0 (g s)`. The
witnesses `s` and `n` are below the axiom, so with the Δ1 trace check the axiom predicate is
Δ1 in every model of `𝗜𝚺₁` (Craig's trick). In a model `V`, the axioms of the theory are
exactly the codes satisfying the same predicate read in `V`. -/
namespace ZF209.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ZFR.ArithmeticRepresentation
open ZF209.Internal.Tait (chiS chiSDef)

/-- A code function on every model of `𝗜𝚺₁` with a uniform Σ1 graph. -/
structure CodeFn where
  graph : 𝚺ᴬ₁.Semisentence 2
  f : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], V → V
  defined : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], 𝚺ᴬ₁-Function₁ (f V) via graph

variable (L : Language) [L.Encodable] [L.LORDefinable] (G : CodeFn)

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `p = s ⋏ ⊤ⁿ` with `s` a sentence and `n` a trace containing `chiS 0 (g s)`. -/
def CraigR (p : V) : Prop :=
  ∃ s ≤ p, ∃ n ≤ p, p = s ^⋏ qqVerums n ∧ IsFormula L s ∧ shift L s = s ∧ shift L p = p ∧
    modelTrace cRule n ∧ modelMember (chiS 0 (G.f V s)) n

end

noncomputable def craigΔ : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 1) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqVerumsGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isSemiformula L).sigma ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((shiftGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((shiftGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (cTraceΔ.sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (G.graph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (chiSDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (memberΔ.sigma ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![]))))))))))))))))))
  (.mkPi (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 0) (Semiformula.bexsLTSucc (FFL.FirstOrder.Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (qqVerumsGraph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((isSemiformula L).pi ⇜ ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((shiftGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 2)]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((shiftGraph L) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.bvar 3)]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (cTraceΔ.pi ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (G.graph ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (chiSDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (memberΔ.pi ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))))))))))))))

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance craigΔ_defined : 𝚫ᴬ₁-Predicate (CraigR L G (V := V)) via craigΔ L G := by
  have := G.defined V
  exact .mk <| by
    constructor
    · intro v
      simp [craigΔ, Bounding.HierarchySymbol.Semiformula.val_sigma,
        ZF209.Internal.Tait.Disj.chiS_defined.iff, eq_comm]
    · intro v
      simp [craigΔ, CraigR, Bounding.HierarchySymbol.Semiformula.val_sigma,
        ZF209.Internal.Tait.Disj.chiS_defined.iff, eq_comm]

end

/-- The Craig-padded theory: the sentences whose codes satisfy `CraigR` in `ℕ`. -/
def craigTheory : Theory L := {σ | CraigR L G (⌜σ⌝ : ℕ)}

lemma exists_sentence_of_shift {φ : Proposition L} (h : shift L (⌜φ⌝ : ℕ) = ⌜φ⌝) :
    ∃ σ : Sentence L, φ = ↑σ := by
  have hs : Rewriting.shift φ = φ :=
    (Semiformula.quote_inj_iff (V := ℕ)).mp (by rw [Semiformula.quote_shift]; exact h)
  have hfree := Semiformula.freeVariables_eq_empty_of_shift_eq hs
  exact ⟨φ.toEmpty hfree, (Semiformula.emb_toEmpty φ hfree).symm⟩

noncomputable instance craigTheory_delta1 : Theory.Δ₁ (craigTheory L G) where
  ch := craigΔ L G
  mem_iff φ := by
    have hd := craigΔ_defined L G (V := ℕ)
    change (craigΔ L G).val.Evalb ![(⌜φ⌝ : ℕ)] ↔ _
    refine (hd.df ![(⌜φ⌝ : ℕ)]).trans ?_
    show CraigR L G (⌜φ⌝ : ℕ) ↔ _
    constructor
    · intro h
      obtain ⟨s, -, n, -, -, -, -, hp, -⟩ := id h
      obtain ⟨σ, rfl⟩ := exists_sentence_of_shift L hp
      exact ⟨σ, by simpa [craigTheory, Sentence.quote_def] using h, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      simpa [craigTheory, Sentence.quote_def] using hσ
  isDelta1 := Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
    fun V _ _ => (craigΔ_defined L G (V := V)).proper

/-- In a model, the axioms of the Craig theory are the codes satisfying `CraigR` there. -/
lemma mem_craig_iff {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p : V) :
    p ∈ Theory.Δ₁Class (V := V) (craigTheory L G) ↔ CraigR L G p := by
  change V ⊧/![p] (craigΔ L G).val ↔ _
  exact (craigΔ_defined L G (V := V)).df ![p]

end ZF209.Halting
end

section
/-! unit: Internal.Arith.Syntax (from ProofSources/Internal/Arith/Syntax.lean) -/
section
/-! # Interpreting arithmetic formulas in set theory, internally

An `Interp` gives set-theoretic templates for the domain of numbers, equality,
order, zero, one, addition and multiplication (fixed `ℒₛₑₜ` semisentences), each
with a first argument `e` (a marker selecting one model), and a marker template.
Inside a model of arithmetic, `J ε n p` translates an internal ℒₒᵣ semiformula
with `n` bound variables into an `ℒₛₑₜ` semiformula with the same bound
variables:
* a term `t` becomes its graph `G n t`, an `ℒₛₑₜ` semiformula whose `#0` is the
  value and whose `#(j+1)` is the term's `#j`; compound terms quantify the values
  of their two arguments;
* an atom `R(t₀, t₁)` is `∃∃ (G t₀ ∧ G t₁ ∧ R(#1, #0))` with the graphs re-indexed;
* quantifiers are relativized to the domain template.
The marker `ε` is an `ℒₛₑₜ` term; it is shifted past every new bound variable.
Template codes are fixed numerals; re-indexing uses `subst` with vectors of
consecutive bound variables. -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Set-theoretic templates for arithmetic. -/
structure Interp where
  mark : Semisentence ℒₛₑₜ 1
  dom : Semisentence ℒₛₑₜ 2
  eq : Semisentence ℒₛₑₜ 3
  lt : Semisentence ℒₛₑₜ 3
  zero : Semisentence ℒₛₑₜ 2
  one : Semisentence ℒₛₑₜ 2
  add : Semisentence ℒₛₑₜ 4
  mul : Semisentence ℒₛₑₜ 4

/-- The code of a template. -/
noncomputable def tq {k : ℕ} (φ : Semisentence ℒₛₑₜ k) : ℕ := Encodable.encode φ

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma tq_eq {k : ℕ} (φ : Semisentence ℒₛₑₜ k) : ((tq φ : ℕ) : V) = ⌜φ⌝ :=
  (Sentence.quote_eq_encode φ).symm

end

/-! ## Consecutive bound variables -/

namespace Idv

noncomputable def blueprint : PR.Blueprint 0 where
  zero := .mkSigma (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])
  succ := .mkSigma ((qVecGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def construction : PR.Construction V blueprint where
  zero _ := 0
  succ _ _ v := qVec ℒₛₑₜ v
  zero_defined := .mk fun v => by simp [blueprint]
  succ_defined := .mk fun v => by simp [blueprint, qVec.defined.iff]

end Idv

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `idv n = [#0, …, #(n-1)]`. -/
noncomputable def idv (n : V) : V := Idv.construction.result ![] n

@[simp] lemma idv_zero : idv (0 : V) = 0 := by simp [idv, Idv.construction]
@[simp] lemma idv_succ (n : V) : idv (n + 1) = qVec ℒₛₑₜ (idv n) := by
  simp [idv, Idv.construction]

noncomputable def idvDef : 𝚺ᴬ₁.Semisentence 2 := Idv.blueprint.resultDef

instance idv_defined : 𝚺ᴬ₁-Function₁ (idv : V → V) via idvDef := .mk fun v => by
  have h := (Idv.construction (V := V)).result_defined_iff v
  simpa [idvDef, idv, Matrix.empty_eq] using h

instance idv_definable : 𝚺ᴬ₁-Function₁ (idv : V → V) := idv_defined.to_definable
instance idv_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (idv : V → V) := .of_sigmaOne idv_definable

/-- `bv2 n = [#2, …, #(n+1)]`, `bv3 n = [#3, …, #(n+2)]`. -/
noncomputable def bv2 (n : V) : V := termBShiftVec ℒₛₑₜ n (termBShiftVec ℒₛₑₜ n (idv n))
noncomputable def bv3 (n : V) : V := termBShiftVec ℒₛₑₜ n (bv2 n)

noncomputable def bv2Def : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (idvDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((termBShiftVecGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) ((termBShiftVecGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))

noncomputable def bv3Def : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bv2Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![])))) ((termBShiftVecGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))

instance bv2_defined : 𝚺ᴬ₁-Function₁ (bv2 : V → V) via bv2Def := .mk fun v => by
  simp [bv2Def, bv2, idv_defined.iff, termBShiftVec.defined.iff]

instance bv3_defined : 𝚺ᴬ₁-Function₁ (bv3 : V → V) via bv3Def := .mk fun v => by
  simp [bv3Def, bv3, bv2_defined.iff, termBShiftVec.defined.iff]

end

/-! ## Term graphs -/

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

/-- The marker shifted past `k` new bound variables. -/
noncomputable def bs (ε : V) : V := termBShift ℒₛₑₜ ε

/-- The equality template at a marker and two terms. -/
noncomputable def eqAt (ε a b : V) : V := subst ℒₛₑₜ (ε ∷ a ∷ b ∷ 0) (tq ι.eq : V)

/-- A unary template (zero, one, domain) at a marker and a term. -/
noncomputable def un (op : ℕ) (ε a : V) : V := subst ℒₛₑₜ (ε ∷ a ∷ 0) (op : V)

/-- A binary operation: `∃∃ (G a [#1] ∧ G b [#0] ∧ op(e, #1, #0, #2))`; `ε` is the marker for
terms with `n` bound variables. -/
noncomputable def binG (op : ℕ) (ε n a b : V) : V :=
  ^∃ ^∃ ((subst ℒₛₑₜ (^#1 ∷ bv3 n) a ^⋏ subst ℒₛₑₜ (^#0 ∷ bv3 n) b) ^⋏
    subst ℒₛₑₜ (bs (bs (bs ε)) ∷ ^#1 ∷ ^#0 ∷ ^#2 ∷ 0) (op : V))

/-- The graph of a function application. -/
noncomputable def funcG (ε n k g w : V) : V :=
  if k = 2 ∧ g = addIndex then binG (tq ι.add) ε n w.[0] w.[1]
  else if k = 2 ∧ g = mulIndex then binG (tq ι.mul) ε n w.[0] w.[1]
  else if k = 0 ∧ g = zeroIndex then un (tq ι.zero) (bs ε) ^#0
  else if k = 0 ∧ g = oneIndex then un (tq ι.one) (bs ε) ^#0
  else 0

end

noncomputable def bsDef : 𝚺ᴬ₁.Semisentence 2 := termBShiftGraph ℒₛₑₜ

noncomputable def eqAtDef (ι : Interp) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) ((substsGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral (tq ι.eq)) :> (![])))))))))))

noncomputable def unDef (op : ℕ) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) ((substsGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral op) :> (![])))))))))

noncomputable def binGDef (op : ℕ) : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bv3Def ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 2) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((substsGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((substsGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 12) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 12) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (adjoinDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((substsGraph ℒₛₑₜ) ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.numeral op) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 10) :> ((FFL.FirstOrder.Semiterm.bvar 9) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqAndDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (qqExsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 19) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))))))))))))))))))))))))))))))))

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

lemma bs_defined : 𝚺ᴬ₁-Function₁ (bs : V → V) via bsDef := termBShift.defined (L := ℒₛₑₜ)

instance bs_definable : 𝚺ᴬ₁-Function₁ (bs : V → V) := bs_defined.to_definable
instance bs_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (bs : V → V) := .of_sigmaOne bs_definable

lemma eqAt_defined : 𝚺ᴬ₁-Function₃ (eqAt ι : V → V → V → V) via eqAtDef ι := .mk fun v => by
  simp [eqAtDef, eqAt, subst.defined.iff, numeral_eq_natCast]

lemma un_defined (op : ℕ) : 𝚺ᴬ₁-Function₂ (un op : V → V → V) via unDef op := .mk fun v => by
  simp [unDef, un, subst.defined.iff, numeral_eq_natCast]

lemma binG_defined (op : ℕ) : 𝚺ᴬ₁-Function₄ (binG op : V → V → V → V → V) via binGDef op :=
  .mk fun v => by
    simp [binGDef, binG, bv3_defined.iff, subst.defined.iff, bs_defined.iff, numeral_eq_natCast]

end

namespace Graph

noncomputable def funcDef (ι : Interp) : 𝚺ᴬ₁.Semisentence 7 := .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral addIndex)])) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![]))))) ((binGDef (tq ι.add)) ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral addIndex)]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral mulIndex)])) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 5) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![]))))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (nthDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 6) :> ((FFL.FirstOrder.Semiterm.numeral 1) :> (![]))))) ((binGDef (tq ι.mul)) ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 8) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral addIndex)]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral mulIndex)]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral zeroIndex)])) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) ((unDef (tq ι.zero)) ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral addIndex)]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral mulIndex)]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral zeroIndex)]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral oneIndex)])) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 7) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) ((unDef (tq ι.one)) ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral addIndex)]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral mulIndex)]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral zeroIndex)]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 1), (FFL.FirstOrder.Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 2), (FFL.FirstOrder.Semiterm.numeral oneIndex)]))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(FFL.FirstOrder.Semiterm.bvar 0), (FFL.FirstOrder.Semiterm.numeral 0)])))))))))

noncomputable def bvarDef (ι : Interp) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((Semiterm.Operator.Add.add.operator ![(FFL.FirstOrder.Semiterm.bvar 4), (FFL.FirstOrder.Semiterm.numeral 1)]) :> (![])))) ((eqAtDef ι) ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))

noncomputable def fvarDef (ι : Interp) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (bsDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqBvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.numeral 0) :> (![])))) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (qqFvarDef ⇜ ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 4) :> (![])))) ((eqAtDef ι) ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))

noncomputable def blueprint (ι : Interp) : Language.TermRec.Blueprint 2 where
  bvar := bvarDef ι
  fvar := fvarDef ι
  func := funcDef ι

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

lemma func_defined : 𝚺ᴬ₁.DefinedFunction
    (fun v : Fin 6 → V => funcG ι (v 5) (v 4) (v 0) (v 1) (v 3)) (funcDef ι) := .mk fun v => by
  simp only [funcDef]
  simp [(binG_defined (V := V) _).iff, (un_defined (V := V) _).iff, bs_defined.iff,
    numeral_eq_natCast]
  unfold funcG
  split_ifs <;> simp_all <;> tauto

lemma bvar_defined : 𝚺ᴬ₁.DefinedFunction
    (fun v : Fin 3 → V => eqAt ι (bs (v 2)) ^#0 ^#(v 0 + 1)) (bvarDef ι) := .mk fun v => by
  simp [bvarDef, (eqAt_defined (V := V) ι).iff, bs_defined.iff]

lemma fvar_defined : 𝚺ᴬ₁.DefinedFunction
    (fun v : Fin 3 → V => eqAt ι (bs (v 2)) ^#0 ^&(v 0)) (fvarDef ι) := .mk fun v => by
  simp [fvarDef, (eqAt_defined (V := V) ι).iff, bs_defined.iff]

noncomputable def construction : Language.TermRec.Construction V (blueprint ι) where
  bvar p z := eqAt ι (bs (p 1)) ^#0 ^#(z + 1)
  fvar p x := eqAt ι (bs (p 1)) ^#0 ^&x
  func p k g _ w := funcG ι (p 1) (p 0) k g w
  bvar_defined := bvar_defined ι
  fvar_defined := fvar_defined ι
  func_defined := func_defined ι

end Graph

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

/-- The graph of a term with `n` bound variables, at the marker `ε`. -/
noncomputable def G (ε n t : V) : V := (Graph.construction ι).result ℒₒᵣ ![n, ε] t

@[simp] lemma G_bvar (ε n z : V) : G ι ε n ^#z = eqAt ι (bs ε) ^#0 ^#(z + 1) := by
  simp [G, Graph.construction]

@[simp] lemma G_fvar (ε n x : V) : G ι ε n ^&x = eqAt ι (bs ε) ^#0 ^&x := by
  simp [G, Graph.construction]

end

end ZF209.Internal.Arith
end


