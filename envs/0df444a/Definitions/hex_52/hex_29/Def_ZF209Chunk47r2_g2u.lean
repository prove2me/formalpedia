-- Prove2me | Definitions.hex_52.hex_29.Def_ZF209Chunk47r2_g2u
-- name    : ZF209Chunk47r2_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:25:07.050412+00:00
-- url     : https://prove2.me/theorems/52294663-632a-5e30-b5c6-0f8f1334dd08
-- title:
--   ZF209Chunk47r2_g2u
-- statement:
--   ZF209Chunk47r2_g2u is a MetaM-free successor chunk in the ZF209 development, importing only the published Def_ZF209Chunk46_g2u module (with the published AesopInit module). It contains the derivability-condition and arithmetic facts units with the meta-programming units removed, so downstream chunks depend only on plain theorem statements.

module

public import Definitions.hex_7e.hex_d6.Def_ZF209AesopInit
public import Definitions.hex_69.hex_41.Def_ZF209Chunk46_g2u
public import Mathlib.Tactic.NormNum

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
/-! unit: Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1 (from Vendor/Foundation/FirstOrder/Arithmetic/Bootstrapping/DerivabilityCondition/D1.lean) -/


section
/-!
# Hilbert-Bernays-Löb derivability condition $\mathbf{D1}$ and soundness of internal
provability.
-/

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FirstOrder

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {T : Theory L} [T.Δ₁]

open Classical in
lemma derivable_quote {Γ : Finset (Proposition L)} (d : T ⟹₂ Γ) : Derivable T (⌜Γ⌝ : V) :=
  open Classical in ⟨⌜d⌝, by
    simpa [Semiformula.quote_def] using! (⌜d⌝ : Theory.internalize V T ⊢!ᵈᵉʳ ⌜Γ⌝).derivationOf⟩

open Classical in
/-- Hilbert–Bernays provability condition D1 -/
theorem internalize_provability {φ} : T ⊢ φ → Provable T (⌜φ⌝ : V) := fun h ↦ by
  simpa using! derivable_quote (V := V) (provable_iff_derivable2.mp h).some

open Classical in
theorem internal_provable_of_outer_provable {φ} : T ⊢ φ → T.internalize V ⊢ ⌜φ⌝ := fun h ↦ by
  simpa [TProvable.iff_provable] using! internalize_provability (V := V) h

open Classical in
@[simp] lemma Provable.complete {φ : Sentence L} :
    T.internalize ℕ ⊢ ⌜φ⌝ ↔ T ⊢ φ :=
  ⟨by simpa [TProvable.iff_provable] using! Provable.sound, internal_provable_of_outer_provable⟩

open Classical in
@[simp] lemma provable_iff_provable {T : Theory L} [T.Δ₁] {φ : Sentence L} :
    Provable T (⌜φ⌝ : ℕ) ↔ T ⊢ φ := by simpa [TProvable.iff_provable] using! Provable.complete

end FFL.FirstOrder.Arithmetic.Bootstrapping
end
section
/-! unit: Internal.Arith.Facts (from ProofSources/Internal/Arith/Facts.lean) -/
section
/-! # Facts about the templates

`InterpFacts ι U` lists the standard sentences about the templates that the
substitution lemma uses: the domain is everything, equality is an equivalence,
the operations are total and functional up to equality, and every template
respects equality. Inside a model they become internal theorems of `U`. -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment

/-- The template facts, as standard theorems of `U`, for every marker `e`. -/
structure InterpFacts (ι : Interp) (U : Theory ℒₛₑₜ) : Prop where
  dom_all : U ⊢ (∀¹ (∀¹ (ι.dom ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  eq_refl : U ⊢ (∀¹ (∀¹ (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))
  eq_symm : U ⊢ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))))))
  eq_trans : U ⊢ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))
  zero_ex : U ⊢ (∀¹ (∃¹ (ι.zero ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  one_ex : U ⊢ (∀¹ (∃¹ (ι.one ⇜ ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))
  add_ex : U ⊢ (∀¹ (∀¹ (∀¹ (∃¹ (ι.add ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))
  mul_ex : U ⊢ (∀¹ (∀¹ (∀¹ (∃¹ (ι.mul ⇜ ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))
  zero_fun : U ⊢ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.zero ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.zero ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))
  one_fun : U ⊢ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.one ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.one ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))) (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))
  add_fun : U ⊢ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.add ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.add ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))
  mul_fun : U ⊢ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.mul ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.mul ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))))))))))
  zero_cong : U ⊢ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.zero ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (ι.zero ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))
  one_cong : U ⊢ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.one ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))) (ι.one ⇜ ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))
  add_cong₁ : U ⊢ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.add ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (ι.add ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))
  add_cong₂ : U ⊢ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.add ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (ι.add ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))
  add_cong₃ : U ⊢ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.add ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))) (ι.add ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))
  mul_cong₁ : U ⊢ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.mul ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (ι.mul ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))
  mul_cong₂ : U ⊢ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.mul ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))) (ι.mul ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))
  mul_cong₃ : U ⊢ (∀¹ (∀¹ (∀¹ (∀¹ (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.eq ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ι.mul ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 1) :> (![])))))) (ι.mul ⇜ ((FFL.FirstOrder.Semiterm.bvar 4) :> ((FFL.FirstOrder.Semiterm.bvar 3) :> ((FFL.FirstOrder.Semiterm.bvar 2) :> ((FFL.FirstOrder.Semiterm.bvar 0) :> (![])))))))))))))

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

/-- Typed template instances at a marker `e`. -/
noncomputable def tE (e a b : Term V ℒₛₑₜ) : Formula V ℒₛₑₜ :=
  (⌜ι.eq⌝ : Semiformula V ℒₛₑₜ 3).subst ![e, a, b]
noncomputable def tZ (e a : Term V ℒₛₑₜ) : Formula V ℒₛₑₜ :=
  (⌜ι.zero⌝ : Semiformula V ℒₛₑₜ 2).subst ![e, a]
noncomputable def tO (e a : Term V ℒₛₑₜ) : Formula V ℒₛₑₜ :=
  (⌜ι.one⌝ : Semiformula V ℒₛₑₜ 2).subst ![e, a]
noncomputable def tA (e a b c : Term V ℒₛₑₜ) : Formula V ℒₛₑₜ :=
  (⌜ι.add⌝ : Semiformula V ℒₛₑₜ 4).subst ![e, a, b, c]
noncomputable def tM (e a b c : Term V ℒₛₑₜ) : Formula V ℒₛₑₜ :=
  (⌜ι.mul⌝ : Semiformula V ℒₛₑₜ 4).subst ![e, a, b, c]

variable {ι} {U : Theory ℒₛₑₜ} [U.Δ₁]

lemma tE_refl (hF : InterpFacts ι U) (e a : Term V ℒₛₑₜ) : U.internalize V ⊢ tE ι e a a := by
  have h := TProof.specialize₂! (by simpa using internal_provable_of_outer_provable (V := V) hF.eq_refl) a e
  simpa [tE, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tE_symm (hF : InterpFacts ι U) (e a b : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tE ι e a b 🡒 tE ι e b a := by
  have h := TProof.specialize₃! (by simpa using internal_provable_of_outer_provable (V := V) hF.eq_symm) b a e
  simpa [tE, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tE_trans (hF : InterpFacts ι U) (e a b c : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tE ι e a b 🡒 tE ι e b c 🡒 tE ι e a c := by
  have h := TProof.specialize₄! (by simpa using internal_provable_of_outer_provable (V := V) hF.eq_trans) c b a e
  simpa [tE, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tZ_fun (hF : InterpFacts ι U) (e a b : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tZ ι e a 🡒 tZ ι e b 🡒 tE ι e a b := by
  have h := TProof.specialize₃! (by simpa using internal_provable_of_outer_provable (V := V) hF.zero_fun) b a e
  simpa [tE, tZ, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tO_fun (hF : InterpFacts ι U) (e a b : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tO ι e a 🡒 tO ι e b 🡒 tE ι e a b := by
  have h := TProof.specialize₃! (by simpa using internal_provable_of_outer_provable (V := V) hF.one_fun) b a e
  simpa [tE, tO, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tZ_cong (hF : InterpFacts ι U) (e a b : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tE ι e a b 🡒 tZ ι e a 🡒 tZ ι e b := by
  have h := TProof.specialize₃! (by simpa using internal_provable_of_outer_provable (V := V) hF.zero_cong) b a e
  simpa [tE, tZ, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tO_cong (hF : InterpFacts ι U) (e a b : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tE ι e a b 🡒 tO ι e a 🡒 tO ι e b := by
  have h := TProof.specialize₃! (by simpa using internal_provable_of_outer_provable (V := V) hF.one_cong) b a e
  simpa [tE, tO, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

/-- Five-fold specialization. -/
lemma specialize₅! {T : InternalTheory V ℒₛₑₜ} {φ : Semiformula V ℒₛₑₜ 5}
    (b : T ⊢ ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ φ) (t₁ t₂ t₃ t₄ t₅ : Term V ℒₛₑₜ) :
    T ⊢ φ.subst ![t₁, t₂, t₃, t₄, t₅] := by
  have h₁ : T ⊢ (∀¹ ∀¹ ∀¹ ∀¹ φ).subst ![t₅] := TProof.specialize! b t₅
  simp only [Bootstrapping.Semiformula.substs_all] at h₁
  have h₂ := TProof.specialize₄! h₁ t₁ t₂ t₃ t₄
  rw [Bootstrapping.Semiformula.substs_substs] at h₂
  convert h₂ using 2
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_
    (fun i => Fin.cases ?_ (fun i => i.elim0) i) i) i) i) i
  · simp [SemitermVec.q]
  · simp [SemitermVec.q]
  · simp [SemitermVec.q]
  · simp [SemitermVec.q]
  · show t₅ = Bootstrapping.Semiterm.subst ![t₁, t₂, t₃, t₄] t₅.bShift.bShift.bShift.bShift
    rw [Bootstrapping.Semiterm.bShift_substs_succ, Bootstrapping.Semiterm.bShift_substs_succ,
      Bootstrapping.Semiterm.bShift_substs_succ, Bootstrapping.Semiterm.bShift_substs_succ]
    simp

lemma tA_fun (hF : InterpFacts ι U) (e : Term V ℒₛₑₜ) (a b y z : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tA ι e a b y 🡒 tA ι e a b z 🡒 tE ι e y z := by
  have h := specialize₅! (by simpa using internal_provable_of_outer_provable (V := V) hF.add_fun) z y b a e
  simpa [tE, tA, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tM_fun (hF : InterpFacts ι U) (e : Term V ℒₛₑₜ) (a b y z : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tM ι e a b y 🡒 tM ι e a b z 🡒 tE ι e y z := by
  have h := specialize₅! (by simpa using internal_provable_of_outer_provable (V := V) hF.mul_fun) z y b a e
  simpa [tE, tM, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tA_cong₁ (hF : InterpFacts ι U) (e : Term V ℒₛₑₜ) (a c b y : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tE ι e a c 🡒 tA ι e a b y 🡒 tA ι e c b y := by
  have h := specialize₅! (by simpa using internal_provable_of_outer_provable (V := V) hF.add_cong₁) y b c a e
  simpa [tE, tA, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tA_cong₂ (hF : InterpFacts ι U) (e : Term V ℒₛₑₜ) (a b c y : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tE ι e b c 🡒 tA ι e a b y 🡒 tA ι e a c y := by
  have h := specialize₅! (by simpa using internal_provable_of_outer_provable (V := V) hF.add_cong₂) y c b a e
  simpa [tE, tA, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tA_cong₃ (hF : InterpFacts ι U) (e : Term V ℒₛₑₜ) (a b y z : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tE ι e y z 🡒 tA ι e a b y 🡒 tA ι e a b z := by
  have h := specialize₅! (by simpa using internal_provable_of_outer_provable (V := V) hF.add_cong₃) z y b a e
  simpa [tE, tA, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tM_cong₁ (hF : InterpFacts ι U) (e : Term V ℒₛₑₜ) (a c b y : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tE ι e a c 🡒 tM ι e a b y 🡒 tM ι e c b y := by
  have h := specialize₅! (by simpa using internal_provable_of_outer_provable (V := V) hF.mul_cong₁) y b c a e
  simpa [tE, tM, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tM_cong₂ (hF : InterpFacts ι U) (e : Term V ℒₛₑₜ) (a b c y : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tE ι e b c 🡒 tM ι e a b y 🡒 tM ι e a c y := by
  have h := specialize₅! (by simpa using internal_provable_of_outer_provable (V := V) hF.mul_cong₂) y c b a e
  simpa [tE, tM, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

lemma tM_cong₃ (hF : InterpFacts ι U) (e : Term V ℒₛₑₜ) (a b y z : Term V ℒₛₑₜ) :
    U.internalize V ⊢ tE ι e y z 🡒 tM ι e a b y 🡒 tM ι e a b z := by
  have h := specialize₅! (by simpa using internal_provable_of_outer_provable (V := V) hF.mul_cong₃) z y b a e
  simpa [tE, tM, Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using h

end

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.Quant (from ProofSources/Internal/Arith/Quant.lean) -/
section
/-! # Quantifier rules at the level of internal theorems

Existential elimination and introduction for internal theories, stated for
theorems (no contexts): `⊢ φ.free → ψ.shift` gives `⊢ ∃φ → ψ`, and
`⊢ φ[t] → ∃φ`. -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment Entailment.FiniteContext

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}

open Classical in
lemma exs_imp! {φ : Semiformula V L 1} {ψ : Formula V L} (h : T ⊢ φ.free 🡒 ψ.shift) :
    T ⊢ ∃¹ φ 🡒 ψ := by
  have h₁ : T ⊢ ∼ψ.shift 🡒 ∼φ.free := FFL.Entailment.contra h
  have h₂ : [∼ψ] ⊢[T] ∀¹ ∼φ := by
    apply TProof.generalize!
    simpa [Bootstrapping.Semiformula.free] using deductInv' h₁
  have h₃ : T ⊢ ∼ψ 🡒 ∀¹ ∼φ := deduct' h₂
  have h₄ : T ⊢ ∼(∀¹ ∼φ) 🡒 ψ := FFL.Entailment.C_trans (FFL.Entailment.contra h₃) (FFL.Entailment.dne : T ⊢ ∼∼ψ 🡒 ψ)
  simpa using h₄

open Classical in
lemma imp_exs! (φ : Semiformula V L 1) (t : Term V L) : T ⊢ φ.subst ![t] 🡒 ∃¹ φ := by
  have h₁ : [∀¹ ∼φ] ⊢[T] (∼φ).subst ![t] := TProof.specialize_with_ctx! by_axm₀ t
  have h₂ : T ⊢ ∀¹ ∼φ 🡒 ∼(φ.subst ![t]) := by simpa using deduct' h₁
  have h₃ : T ⊢ φ.subst ![t] 🡒 ∼(∀¹ ∼φ) := FFL.Entailment.C_trans FFL.Entailment.dni (FFL.Entailment.contra h₂)
  simpa using h₃

open Classical in
lemma all_imp! (φ : Semiformula V L 1) (t : Term V L) : T ⊢ ∀¹ φ 🡒 φ.subst ![t] :=
  deduct' (TProof.specialize_with_ctx! by_axm₀ t)

open Classical in
lemma imp_all! {C : Formula V L} {φ : Semiformula V L 1} (h : T ⊢ C.shift 🡒 φ.free) :
    T ⊢ C 🡒 ∀¹ φ := by
  apply deduct'
  apply TProof.generalize!
  simpa using deductInv' h

open Classical in
/-- Existential congruence under a side condition. -/
lemma exs_iff_of! {C : Formula V L} {φ ψ : Semiformula V L 1}
    (h : T ⊢ C.shift 🡒 (φ.free 🡘 ψ.free)) : T ⊢ C 🡒 (∃¹ φ 🡘 ∃¹ ψ) := by
  have eψ : T ⊢ ψ.free 🡒 ∃¹ ψ.shift := imp_exs! ψ.shift _
  have eφ : T ⊢ φ.free 🡒 ∃¹ φ.shift := imp_exs! φ.shift _
  have h₁ : T ⊢ φ.free 🡒 (C 🡒 ∃¹ ψ).shift := by
    simp only [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_exs]
    have s1 : [C.shift, φ.free] ⊢[T] (φ.free 🡘 ψ.free) := FFL.Entailment.FiniteContext.weakening (by simp) (FFL.Entailment.FiniteContext.deductInv' h)
    have s2 : [C.shift, φ.free] ⊢[T] (φ.free 🡒 ψ.free) := FFL.Entailment.C_of_E_mp s1
    have s3 : [C.shift, φ.free] ⊢[T] ψ.free := s2 ⨀ FFL.Entailment.FiniteContext.by_axm₁
    have s4 : [C.shift, φ.free] ⊢[T] ∃¹ ψ.shift := (FFL.Entailment.FiniteContext.of' eψ) ⨀ s3
    exact FFL.Entailment.FiniteContext.deduct' (FFL.Entailment.FiniteContext.deduct s4)
  have h₂ : T ⊢ ψ.free 🡒 (C 🡒 ∃¹ φ).shift := by
    simp only [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_exs]
    have s1 : [C.shift, ψ.free] ⊢[T] (φ.free 🡘 ψ.free) := FFL.Entailment.FiniteContext.weakening (by simp) (FFL.Entailment.FiniteContext.deductInv' h)
    have s2 : [C.shift, ψ.free] ⊢[T] (ψ.free 🡒 φ.free) := FFL.Entailment.C_of_E_mpr s1
    have s3 : [C.shift, ψ.free] ⊢[T] φ.free := s2 ⨀ FFL.Entailment.FiniteContext.by_axm₁
    have s4 : [C.shift, ψ.free] ⊢[T] ∃¹ φ.shift := (FFL.Entailment.FiniteContext.of' eφ) ⨀ s3
    exact FFL.Entailment.FiniteContext.deduct' (FFL.Entailment.FiniteContext.deduct s4)
  have k₁ := exs_imp! h₁
  have k₂ := exs_imp! h₂
  have dψ : [∃¹ φ, C] ⊢[T] ∃¹ ψ := (FFL.Entailment.FiniteContext.of' k₁) ⨀ FFL.Entailment.FiniteContext.by_axm₀ ⨀ FFL.Entailment.FiniteContext.by_axm₁
  have dφ : [∃¹ ψ, C] ⊢[T] ∃¹ φ := (FFL.Entailment.FiniteContext.of' k₂) ⨀ FFL.Entailment.FiniteContext.by_axm₀ ⨀ FFL.Entailment.FiniteContext.by_axm₁
  have e1 : [C] ⊢[T] (∃¹ φ 🡒 ∃¹ ψ) := FFL.Entailment.FiniteContext.deduct dψ
  have e2 : [C] ⊢[T] (∃¹ ψ 🡒 ∃¹ φ) := FFL.Entailment.FiniteContext.deduct dφ
  exact FFL.Entailment.FiniteContext.deduct' (FFL.Entailment.E_intro e1 e2)

local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := L)

lemma free_exs (φ : Semiformula V L 2) :
    (∃¹ φ).free = ∃¹ (φ.shift.subst ![FFL.FirstOrder.Arithmetic.Bootstrapping.Semiterm.bvar 0, &'0]) := by
  simp [Bootstrapping.Semiformula.free, SemitermVec.q]

lemma free_free₂ (φ : Semiformula V L 2) :
    (φ.shift.subst ![FFL.FirstOrder.Arithmetic.Bootstrapping.Semiterm.bvar 0, &'0]).free = φ.shift.shift.subst ![&'0, &'1] := by
  simp [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs]

lemma exs₂_imp! {φ : Semiformula V L 2} {ψ : Formula V L}
    (h : T ⊢ φ.shift.shift.subst ![&'0, &'1] 🡒 ψ.shift.shift) : T ⊢ ∃¹ ∃¹ φ 🡒 ψ := by
  apply exs_imp!
  rw [free_exs]
  apply exs_imp!
  simpa [free_free₂] using h

lemma imp_exs₂! (φ : Semiformula V L 2) (a b : Term V L) : T ⊢ φ.subst ![a, b] 🡒 ∃¹ ∃¹ φ := by
  have h₁ := imp_exs! (T := T) (∃¹ φ) b
  have h₂ := imp_exs! (T := T) (φ.subst ![Bootstrapping.Semiterm.bvar 0, b.bShift]) a
  simp only [Bootstrapping.Semiformula.substs_ex, SemitermVec.q] at h₁
  have e : (φ.subst ![Bootstrapping.Semiterm.bvar 0, b.bShift]).subst ![a] = φ.subst ![a, b] := by
    rw [Bootstrapping.Semiformula.substs_substs]; congr 1; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [Fin.fin_one_eq_zero j]; simp
  rw [e] at h₂
  have e' : (Bootstrapping.Semiterm.bvar 0 :> Bootstrapping.Semiterm.bShift ⨟ ![b]) =
      ![Bootstrapping.Semiterm.bvar 0, b.bShift] := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rw [Fin.fin_one_eq_zero j]; rfl
  rw [e'] at h₁
  exact FFL.Entailment.C_trans h₂ h₁

lemma all₂_imp! (φ : Semiformula V L 2) (a b : Term V L) : T ⊢ ∀¹ ∀¹ φ 🡒 φ.subst ![a, b] := by
  have h₁ := all_imp! (T := T) (∀¹ φ) b
  have h₂ := all_imp! (T := T) (φ.subst ![Bootstrapping.Semiterm.bvar 0, b.bShift]) a
  simp only [Bootstrapping.Semiformula.substs_all, SemitermVec.q] at h₁
  have e : (φ.subst ![Bootstrapping.Semiterm.bvar 0, b.bShift]).subst ![a] = φ.subst ![a, b] := by
    rw [Bootstrapping.Semiformula.substs_substs]; congr 1; funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [Fin.fin_one_eq_zero j]; simp
  rw [e] at h₂
  have e' : (Bootstrapping.Semiterm.bvar 0 :> Bootstrapping.Semiterm.bShift ⨟ ![b]) =
      ![Bootstrapping.Semiterm.bvar 0, b.bShift] := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rw [Fin.fin_one_eq_zero j]; rfl
  rw [e'] at h₁
  exact FFL.Entailment.C_trans h₁ h₂

lemma exs₂_iff_of! {C : Formula V L} {φ ψ : Semiformula V L 2}
    (h : T ⊢ C.shift.shift 🡒 (φ.shift.shift.subst ![&'0, &'1] 🡘 ψ.shift.shift.subst ![&'0, &'1])) :
    T ⊢ C 🡒 (∃¹ ∃¹ φ 🡘 ∃¹ ∃¹ ψ) := by
  apply exs_iff_of!
  rw [free_exs, free_exs]
  apply exs_iff_of!
  simpa [free_free₂] using h

lemma exs_imp_ctx! {C : Formula V L} {φ : Semiformula V L 1} {ψ : Formula V L}
    (h : T ⊢ C.shift 🡒 φ.free 🡒 ψ.shift) : T ⊢ C 🡒 ∃¹ φ 🡒 ψ := by
  have h' : T ⊢ φ.free 🡒 (C 🡒 ψ).shift := by
    simp only [Bootstrapping.Semiformula.shift_imp]; exact FFL.Entailment.C_swap h
  have := exs_imp! h'
  exact FFL.Entailment.C_swap this

lemma exs₂_imp_ctx! {C : Formula V L} {φ : Semiformula V L 2} {ψ : Formula V L}
    (h : T ⊢ C.shift.shift 🡒 φ.shift.shift.subst ![&'0, &'1] 🡒 ψ.shift.shift) :
    T ⊢ C 🡒 ∃¹ ∃¹ φ 🡒 ψ := by
  have h' : T ⊢ φ.shift.shift.subst ![&'0, &'1] 🡒 (C 🡒 ψ).shift.shift := by
    simp only [Bootstrapping.Semiformula.shift_imp]; exact FFL.Entailment.C_swap h
  have := exs₂_imp! h'
  exact FFL.Entailment.C_swap this

lemma imp_exs_of! {C : Formula V L} {φ : Semiformula V L 1} (a : Term V L)
    (h : T ⊢ C 🡒 φ.subst ![a]) : T ⊢ C 🡒 ∃¹ φ := by
  have := imp_exs! (T := T) φ a
  exact FFL.Entailment.C_trans h this

lemma imp_exs₂_of! {C : Formula V L} {φ : Semiformula V L 2} (a b : Term V L)
    (h : T ⊢ C 🡒 φ.subst ![a, b]) : T ⊢ C 🡒 ∃¹ ∃¹ φ := by
  have := imp_exs₂! (T := T) φ a b
  exact FFL.Entailment.C_trans h this

lemma imp_exs_of₂! {C D : Formula V L} {φ : Semiformula V L 1} (a : Term V L)
    (h : T ⊢ C 🡒 D 🡒 φ.subst ![a]) : T ⊢ C 🡒 D 🡒 ∃¹ φ := by
  have := imp_exs! (T := T) φ a
  apply FFL.Entailment.FiniteContext.deduct'
  apply FFL.Entailment.FiniteContext.deduct
  exact (FFL.Entailment.FiniteContext.of' this) ⨀ ((FFL.Entailment.FiniteContext.of' h) ⨀ FFL.Entailment.FiniteContext.by_axm₁ ⨀ FFL.Entailment.FiniteContext.by_axm₀)

lemma imp_exs₂_of₂! {C D : Formula V L} {φ : Semiformula V L 2} (a b : Term V L)
    (h : T ⊢ C 🡒 D 🡒 φ.subst ![a, b]) : T ⊢ C 🡒 D 🡒 ∃¹ ∃¹ φ := by
  have := imp_exs₂! (T := T) φ a b
  apply FFL.Entailment.FiniteContext.deduct'
  apply FFL.Entailment.FiniteContext.deduct
  exact (FFL.Entailment.FiniteContext.of' this) ⨀ ((FFL.Entailment.FiniteContext.of' h) ⨀ FFL.Entailment.FiniteContext.by_axm₁ ⨀ FFL.Entailment.FiniteContext.by_axm₀)

lemma imp_exs_of₃! {C D E : Formula V L} {φ : Semiformula V L 1} (a : Term V L)
    (h : T ⊢ C 🡒 D 🡒 E 🡒 φ.subst ![a]) : T ⊢ C 🡒 D 🡒 E 🡒 ∃¹ φ := by
  have := imp_exs! (T := T) φ a
  apply FFL.Entailment.FiniteContext.deduct'
  apply FFL.Entailment.FiniteContext.deduct
  apply FFL.Entailment.FiniteContext.deduct
  exact (FFL.Entailment.FiniteContext.of' this) ⨀ ((FFL.Entailment.FiniteContext.of' h) ⨀ FFL.Entailment.FiniteContext.by_axm₂ ⨀ FFL.Entailment.FiniteContext.by_axm₁ ⨀ FFL.Entailment.FiniteContext.by_axm₀)

lemma imp_exs₂_of₃! {C D E : Formula V L} {φ : Semiformula V L 2} (a b : Term V L)
    (h : T ⊢ C 🡒 D 🡒 E 🡒 φ.subst ![a, b]) : T ⊢ C 🡒 D 🡒 E 🡒 ∃¹ ∃¹ φ := by
  have := imp_exs₂! (T := T) φ a b
  apply FFL.Entailment.FiniteContext.deduct'
  apply FFL.Entailment.FiniteContext.deduct
  apply FFL.Entailment.FiniteContext.deduct
  exact (FFL.Entailment.FiniteContext.of' this) ⨀ ((FFL.Entailment.FiniteContext.of' h) ⨀ FFL.Entailment.FiniteContext.by_axm₂ ⨀ FFL.Entailment.FiniteContext.by_axm₁ ⨀ FFL.Entailment.FiniteContext.by_axm₀)

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.Typed (from ProofSources/Internal/Arith/Typed.lean) -/
section
/-! # Typed views of the translation

`gr t` is the graph of a typed ℒₒᵣ term and `jt p` the translation of a typed
ℒₒᵣ formula, both as typed `ℒₛₑₜ` formulas. They commute with shifts and with
substitutions of variables (every `ℒₛₑₜ` term is a variable; `lv` reads it as
an ℒₒᵣ term). -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Every `ℒₛₑₜ` semiterm vector consists of variables. -/
lemma varVec_of_set {n m w : V} (hw : IsSemitermVec ℒₛₑₜ n m w) : VarVec n w :=
  VarVec.of_cases fun i hi => by
    rcases set_term_cases.mp (hw.nth hi) with ⟨z, _, h⟩ | ⟨x, h⟩
    · exact Or.inl ⟨z, h⟩
    · exact Or.inr ⟨x, h⟩

/-- An `ℒₛₑₜ` term read as an ℒₒᵣ term. -/
noncomputable def lv {n : ℕ} (s : Bootstrapping.Semiterm V ℒₛₑₜ n) : Bootstrapping.Semiterm V ℒₒᵣ n :=
  ⟨s.val, by
    rcases set_term_cases.mp s.isSemiterm with ⟨z, hz, h⟩ | ⟨x, h⟩
    · rw [h]; simp [hz]
    · rw [h]; simp⟩

@[simp] lemma lv_val {n : ℕ} (s : Bootstrapping.Semiterm V ℒₛₑₜ n) : (lv s).val = s.val := rfl
@[simp] lemma lv_bvar {n : ℕ} (z : Fin n) :
    lv (Bootstrapping.Semiterm.bvar z : Bootstrapping.Semiterm V ℒₛₑₜ n) = Bootstrapping.Semiterm.bvar z := by ext; simp
@[simp] lemma lv_fvar {n : ℕ} (x : V) :
    lv (Bootstrapping.Semiterm.fvar x : Bootstrapping.Semiterm V ℒₛₑₜ n) = Bootstrapping.Semiterm.fvar x := by ext; simp
@[simp] lemma lv_shift {n : ℕ} (s : Bootstrapping.Semiterm V ℒₛₑₜ n) : lv s.shift = (lv s).shift := by
  rcases set_term_cases.mp s.isSemiterm with ⟨z, _, h⟩ | ⟨x, h⟩ <;> ext <;> simp [h]
@[simp] lemma lv_bShift {n : ℕ} (s : Bootstrapping.Semiterm V ℒₛₑₜ n) : lv s.bShift = (lv s).bShift := by
  rcases set_term_cases.mp s.isSemiterm with ⟨z, _, h⟩ | ⟨x, h⟩ <;> ext <;> simp [h]

lemma lv_vec_val {k n : ℕ} (w : SemitermVec V ℒₛₑₜ k n) : SemitermVec.val (lv ⨟ w) = w.val := rfl

variable (ι : Interp)

/-- A closed `ℒₛₑₜ` term seen with `n` bound variables. -/
noncomputable def cl {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) : Bootstrapping.Semiterm V ℒₛₑₜ n :=
  ⟨e.val, closed_semiterm e.isSemiterm_zero _⟩

@[simp] lemma cl_val {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) :
    (cl e : Bootstrapping.Semiterm V ℒₛₑₜ n).val = e.val := rfl

@[simp] lemma cl_zero (e : Bootstrapping.Term V ℒₛₑₜ) : (cl e : Bootstrapping.Term V ℒₛₑₜ) = e := by
  ext; simp

@[simp] lemma cl_subst {n m : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ)
    (w : SemitermVec V ℒₛₑₜ n m) : (cl e : Bootstrapping.Semiterm V ℒₛₑₜ n).subst w = cl e := by
  ext; simp [subst_closed e.isSemiterm_zero]

@[simp] lemma cl_shift {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) :
    (cl e : Bootstrapping.Semiterm V ℒₛₑₜ n).shift = cl e.shift := by ext; simp

@[simp] lemma cl_bShift {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) :
    (cl e : Bootstrapping.Semiterm V ℒₛₑₜ n).bShift = cl e := by
  ext; simp only [Bootstrapping.Semiterm.val_bShift, cl_val]; exact bs_closed e.isSemiterm_zero

@[simp] lemma bShift_eq_cl (e : Bootstrapping.Term V ℒₛₑₜ) :
    e.bShift = (cl e : Bootstrapping.Semiterm V ℒₛₑₜ 1) := by
  ext; simp only [Bootstrapping.Semiterm.val_bShift, cl_val]; exact bs_closed e.isSemiterm_zero

@[simp] lemma cl_fvar {n : ℕ} (x : V) :
    (cl (Bootstrapping.Semiterm.fvar x) : Bootstrapping.Semiterm V ℒₛₑₜ n) =
      Bootstrapping.Semiterm.fvar x := by ext; simp

/-- The graph of a typed term at a closed marker. -/
noncomputable def gr {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Semiterm V ℒₒᵣ n) :
    Bootstrapping.Semiformula V ℒₛₑₜ (n + 1) :=
  ⟨G ι e.val (n : V) t.val, by
    simpa using G_semiformula ι (closed_semiterm e.isSemiterm_zero _) _ t.isSemiterm⟩

/-- The translation of a typed formula at a closed marker. -/
noncomputable def jt {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ)
    (p : Bootstrapping.Semiformula V ℒₒᵣ n) : Bootstrapping.Semiformula V ℒₛₑₜ n :=
  ⟨J ι e.val (n : V) p.val, J_semiformula ι _ _ p.isSemiformula _ (closed_semiterm e.isSemiterm_zero _)⟩

@[simp] lemma gr_val {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Semiterm V ℒₒᵣ n) :
    (gr ι e t).val = G ι e.val (n : V) t.val := rfl
@[simp] lemma jt_val {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (p : Bootstrapping.Semiformula V ℒₒᵣ n) :
    (jt ι e p).val = J ι e.val (n : V) p.val := rfl

lemma tmpl_val {k : ℕ} (σ : Semisentence ℒₛₑₜ k) :
    (⌜σ⌝ : Bootstrapping.Semiformula V ℒₛₑₜ k).val = (tq σ : V) := by
  rw [tq_eq]; rfl

@[simp] lemma gr_shift {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Semiterm V ℒₒᵣ n) :
    (gr ι e t).shift = gr ι e.shift t.shift := by
  ext; simp [shift_G ι (closed_semiterm e.isSemiterm_zero _) _ t.isSemiterm]

@[simp] lemma jt_shift {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (p : Bootstrapping.Semiformula V ℒₒᵣ n) :
    (jt ι e p).shift = jt ι e.shift p.shift := by
  ext; simp [J_shift ι _ _ p.isSemiformula _ (closed_semiterm e.isSemiterm_zero _)]

lemma jt_subst {n m : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (w : SemitermVec V ℒₛₑₜ n m)
    (p : Bootstrapping.Semiformula V ℒₒᵣ n) :
    (jt ι e p).subst w = jt ι e (p.subst (lv ⨟ w)) := by
  ext
  simp only [Semiformula.val_substs, jt_val]
  have h := J_subst ι _ _ p.isSemiformula _ (closed_semiterm e.isSemiterm_zero _) _ _
    (SemitermVec.isSemitermVec (lv ⨟ w)) (by exact varVec_of_set w.isSemitermVec)
  rw [subst_closed e.isSemiterm_zero] at h
  rw [h, lv_vec_val]

lemma gr_subst {n m : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (w : SemitermVec V ℒₛₑₜ n m)
    (t : Bootstrapping.Semiterm V ℒₒᵣ n) :
    (gr ι e t).subst w.q = gr ι e (t.subst (lv ⨟ w)) := by
  ext
  simp only [Semiformula.val_substs, gr_val, Bootstrapping.Semiterm.val_substs]
  have h := G_subst ι (SemitermVec.isSemitermVec (lv ⨟ w)) (by exact varVec_of_set w.isSemitermVec)
    (closed_semiterm e.isSemiterm_zero _) _ t.isSemiterm
  rw [subst_closed e.isSemiterm_zero] at h
  rw [h, lv_vec_val, SemitermVec.q_val_eq_qVec]
  simp [qVec, w.isSemitermVec.lh]

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.TypedEq (from ProofSources/Internal/Arith/TypedEq.lean) -/
section
/-! # Typed equations for graphs and translations

Closed (bound-variable-free) terms and formulas only: arity-1 objects are
reduced to these by substituting a variable (`gr_subst₂`, `jt_subst`). -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (ι : Interp)

local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₛₑₜ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := ℒₛₑₜ)

lemma bv2_zero : bv2 (0 : V) = 0 :=
  (IsSemitermVec.empty_iff (L := ℒₛₑₜ) (n := 0 + 2)).mp (bv2_semitermVec 0)
lemma bv3_zero : bv3 (0 : V) = 0 :=
  (IsSemitermVec.empty_iff (L := ℒₛₑₜ) (n := 0 + 3)).mp (bv3_semitermVec 0)

@[simp] lemma tmpl_shift {k : ℕ} (σ : Semisentence ℒₛₑₜ k) :
    (⌜σ⌝ : Bootstrapping.Semiformula V ℒₛₑₜ k).shift = ⌜σ⌝ := by
  ext; simp [tmpl_val]

/-- The domain template at the marker, with one bound variable in front. -/
noncomputable def tdom {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) : Bootstrapping.Semiformula V ℒₛₑₜ (n + 1) :=
  (⌜ι.dom⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 2).subst ![cl e, #'0]

@[simp] lemma tdom_val {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) :
    (tdom ι (n := n) e).val = un (tq ι.dom) e.val (^#0 : V) := by
  simp [tdom, tmpl_val, un]

@[simp] lemma tdom_shift {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) :
    (tdom ι (n := n) e).shift = tdom ι e.shift := by
  simp [tdom, Bootstrapping.Semiformula.shift_substs]

@[simp] lemma tdom_subst {n m : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (w : SemitermVec V ℒₛₑₜ (n + 1) m) :
    (tdom ι e).subst w = (⌜ι.dom⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 2).subst ![cl e, w 0] := by
  simp [tdom, Bootstrapping.Semiformula.substs_substs]

/-! ## Translations of connectives -/

@[simp] lemma jt_verum {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) :
    jt ι e (⊤ : Bootstrapping.Semiformula V ℒₒᵣ n) = ⊤ := by ext; simp
@[simp] lemma jt_falsum {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) :
    jt ι e (⊥ : Bootstrapping.Semiformula V ℒₒᵣ n) = ⊥ := by ext; simp
@[simp] lemma jt_and {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (p q : Bootstrapping.Semiformula V ℒₒᵣ n) :
    jt ι e (p ⋏ q) = jt ι e p ⋏ jt ι e q := by ext; simp
@[simp] lemma jt_or {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (p q : Bootstrapping.Semiformula V ℒₒᵣ n) :
    jt ι e (p ⋎ q) = jt ι e p ⋎ jt ι e q := by ext; simp
@[simp] lemma jt_neg {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (p : Bootstrapping.Semiformula V ℒₒᵣ n) :
    jt ι e (∼p) = ∼jt ι e p := by
  ext; simp [J_neg ι _ _ p.isSemiformula _ (closed_semiterm e.isSemiterm_zero _)]
@[simp] lemma jt_all {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (p : Bootstrapping.Semiformula V ℒₒᵣ (n + 1)) :
    jt ι e (∀¹ p) = ∀¹ (∼tdom ι e ⋎ jt ι e p) := by
  ext; simp [bs_closed e.isSemiterm_zero]
@[simp] lemma jt_exs {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (p : Bootstrapping.Semiformula V ℒₒᵣ (n + 1)) :
    jt ι e (∃¹ p) = ∃¹ (tdom ι e ⋏ jt ι e p) := by
  ext; simp [bs_closed e.isSemiterm_zero]

lemma jt_notEquals {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (a b : Bootstrapping.Semiterm V ℒₒᵣ n) :
    jt ι e (Bootstrapping.Semiterm.notEquals a b) = ∼jt ι e (a ≐ b) := by
  rw [← jt_neg, Arithmetic.neg_equals]

lemma jt_notLessThan {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (a b : Bootstrapping.Semiterm V ℒₒᵣ n) :
    jt ι e (Bootstrapping.Semiterm.notLessThan a b) = ∼jt ι e (a <' b) := by
  rw [← jt_neg, Arithmetic.neg_lessThan]

lemma jt_equals (e : Bootstrapping.Term V ℒₛₑₜ) (a b : Bootstrapping.Term V ℒₒᵣ) :
    jt ι e (a ≐ b) = ∃¹ ∃¹ (((gr ι e a).subst ![#'1] ⋏ (gr ι e b).subst ![#'0]) ⋏
      (⌜ι.eq⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 3).subst ![cl e, #'1, #'0]) := by
  ext
  simp [qqEQ, atomJ, relT, bv2_zero, tmpl_val, bs_closed e.isSemiterm_zero]

lemma jt_lessThan (e : Bootstrapping.Term V ℒₛₑₜ) (a b : Bootstrapping.Term V ℒₒᵣ) :
    jt ι e (a <' b) = ∃¹ ∃¹ (((gr ι e a).subst ![#'1] ⋏ (gr ι e b).subst ![#'0]) ⋏
      (⌜ι.lt⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 3).subst ![cl e, #'1, #'0]) := by
  ext
  simp [qqLT, atomJ, relT, bv2_zero, tmpl_val, eqIndex_ne_ltIndex.symm, bs_closed e.isSemiterm_zero]

/-! ## Graphs of closed terms -/

@[simp] lemma gr_fvar {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (x : V) :
    gr ι e (Bootstrapping.Semiterm.fvar x : Bootstrapping.Semiterm V ℒₒᵣ n) =
      (⌜ι.eq⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 3).subst ![cl e, #'0, &'x] := by
  ext; simp [eqAt, tmpl_val, bs_closed e.isSemiterm_zero]

@[simp] lemma gr_bvar (e : Bootstrapping.Term V ℒₛₑₜ) :
    gr ι e (Bootstrapping.Semiterm.bvar 0 : Bootstrapping.Semiterm V ℒₒᵣ 1) =
      (⌜ι.eq⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 3).subst ![cl e, #'0, #'1] := by
  ext; simp [eqAt, tmpl_val, bs_closed e.isSemiterm_zero]

@[simp] lemma gr_zero {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) :
    gr ι e (𝕹 0 : Bootstrapping.Semiterm V ℒₒᵣ n) =
      (⌜ι.zero⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 2).subst ![cl e, #'0] := by
  ext; simp [G_zero, tmpl_val, un, bs_closed e.isSemiterm_zero]

@[simp] lemma gr_one {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) :
    gr ι e (𝕹 1 : Bootstrapping.Semiterm V ℒₒᵣ n) =
      (⌜ι.one⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 2).subst ![cl e, #'0] := by
  ext; simp [G_one, tmpl_val, un, bs_closed e.isSemiterm_zero]

lemma gr_add (e : Bootstrapping.Term V ℒₛₑₜ) (a b : Bootstrapping.Term V ℒₒᵣ) :
    gr ι e (a + b) = ∃¹ ∃¹ (((gr ι e a).subst ![#'1] ⋏ (gr ι e b).subst ![#'0]) ⋏
      (⌜ι.add⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 4).subst ![cl e, #'1, #'0, #'2]) := by
  ext
  simp [G_add ι a.isUTerm b.isUTerm, binG, bv3_zero, tmpl_val, bs_closed e.isSemiterm_zero]

lemma gr_mul (e : Bootstrapping.Term V ℒₛₑₜ) (a b : Bootstrapping.Term V ℒₒᵣ) :
    gr ι e (a * b) = ∃¹ ∃¹ (((gr ι e a).subst ![#'1] ⋏ (gr ι e b).subst ![#'0]) ⋏
      (⌜ι.mul⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 4).subst ![cl e, #'1, #'0, #'2]) := by
  ext
  simp [G_mul ι a.isUTerm b.isUTerm, binG, bv3_zero, tmpl_val, bs_closed e.isSemiterm_zero]

/-- A graph with one bound variable, at two variables. -/
lemma gr_subst₂ (e : Bootstrapping.Term V ℒₛₑₜ) (u : Bootstrapping.Semiterm V ℒₒᵣ 1)
    (a b : Bootstrapping.Term V ℒₛₑₜ) :
    (gr ι e u).subst ![a, b] = (gr ι e (u.subst ![lv b])).subst ![a] := by
  have h := gr_subst ι e ![b] u
  rw [show (lv ⨟ ![b]) = ![lv b] by funext i; rw [Fin.fin_one_eq_zero i]; rfl] at h
  rw [← h, Bootstrapping.Semiformula.substs_substs]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [SemitermVec.q]
  · rw [Fin.fin_one_eq_zero j]; simp [SemitermVec.q]

end ZF209.Internal.Arith
end

section
/-! unit: Internal.Arith.TermFacts (from ProofSources/Internal/Arith/TermFacts.lean) -/
section
/-! # Graphs of terms are functional, congruent and total

For every internal ℒₒᵣ term `t` without bound variables, `U` proves that the
graph of `t` is functional and closed under the equality template, and that
it has a value. Each is a Σ1 induction on `t`. -/
namespace ZF209.Internal.Arith
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open _root_.FFL.FirstOrder.Entailment

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V := V) (L := ℒₛₑₜ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V := V) (L := ℒₛₑₜ)

/-- Induction over typed ℒₒᵣ terms for a Σ1 family of provable codes. -/
theorem term_ind {n : ℕ} (U : Theory ℒₛₑₜ) [U.Δ₁] (C : V → V) (hC : 𝚺ᴬ₁-Function₁ C)
    (hbvar : ∀ z : Fin n, Bootstrapping.Provable U (C (FFL.FirstOrder.Arithmetic.Bootstrapping.Semiterm.bvar z :
      Bootstrapping.Semiterm V ℒₒᵣ n).val))
    (hfvar : ∀ x : V, Bootstrapping.Provable U (C (Bootstrapping.Semiterm.fvar x :
      Bootstrapping.Semiterm V ℒₒᵣ n).val))
    (hzero : Bootstrapping.Provable U (C (𝕹 0 : Bootstrapping.Semiterm V ℒₒᵣ n).val))
    (hone : Bootstrapping.Provable U (C (𝕹 1 : Bootstrapping.Semiterm V ℒₒᵣ n).val))
    (hadd : ∀ a b : Bootstrapping.Semiterm V ℒₒᵣ n, Bootstrapping.Provable U (C a.val) →
      Bootstrapping.Provable U (C b.val) → Bootstrapping.Provable U (C (a + b).val))
    (hmul : ∀ a b : Bootstrapping.Semiterm V ℒₒᵣ n, Bootstrapping.Provable U (C a.val) →
      Bootstrapping.Provable U (C b.val) → Bootstrapping.Provable U (C (a * b).val))
    (t : Bootstrapping.Semiterm V ℒₒᵣ n) : Bootstrapping.Provable U (C t.val) := by
  have hP : 𝚺ᴬ₁-Predicate (fun x : V => Bootstrapping.Provable U (C x)) := by
    haveI := hC; aesop (config := { terminal := true }) (rule_sets := [Definability])
  refine IsSemiterm.sigma1_induction (P := fun x => Bootstrapping.Provable U (C x)) hP ?_ ?_ ?_
    t.val t.isSemiterm
  · intro z hz
    rcases eq_fin_of_lt_nat hz with ⟨i, rfl⟩
    simpa using hbvar i
  · intro x; simpa using hfvar x
  · intro k f v hf hv ih
    rcases lor_func_cases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : v = 0 := by simpa using hv
      subst this
      simpa [qqZero_eq_qqFunc] using hzero
    · have : v = 0 := by simpa using hv
      subst this
      simpa [qqOne_eq_qqFunc] using hone
    · let a : Bootstrapping.Semiterm V ℒₒᵣ n := ⟨v.[0], by simpa using hv.nth (by simp)⟩
      let b : Bootstrapping.Semiterm V ℒₒᵣ n := ⟨v.[1], by simpa using hv.nth (by simp)⟩
      have e : (^func (2 : V) (addIndex : V) v : V) = (a + b).val := by
        simp [a, b, qqAdd, vec2_eq' hv.lh]
      rw [e]; exact hadd a b (ih 0 (by simp)) (ih 1 (by simp))
    · let a : Bootstrapping.Semiterm V ℒₒᵣ n := ⟨v.[0], by simpa using hv.nth (by simp)⟩
      let b : Bootstrapping.Semiterm V ℒₒᵣ n := ⟨v.[1], by simpa using hv.nth (by simp)⟩
      have e : (^func (2 : V) (mulIndex : V) v : V) = (a * b).val := by
        simp [a, b, qqMul, vec2_eq' hv.lh]
      rw [e]; exact hmul a b (ih 0 (by simp)) (ih 1 (by simp))

lemma num3 : (2 : V) + 1 = 3 := by norm_num
lemma num4 : (3 : V) + 1 = 4 := by norm_num
lemma num5 : (4 : V) + 1 = 5 := by norm_num
lemma num6 : (5 : V) + 1 = 6 := by norm_num
lemma num7 : (6 : V) + 1 = 7 := by norm_num
lemma num8 : (7 : V) + 1 = 8 := by norm_num

/- Normal form for typed `ℒₛₑₜ` formulas built from graphs. -/

variable (ι : Interp)

/-! ## Statements -/

noncomputable def funC (e t : V) : V :=
  ^∀ ^∀ FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (subst ℒₛₑₜ (^#1 ∷ 0) (G ι e 0 t))
    (FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (subst ℒₛₑₜ (^#0 ∷ 0) (G ι e 0 t)) (subst ℒₛₑₜ (e ∷ ^#1 ∷ ^#0 ∷ 0) (tq ι.eq : V)))

noncomputable def congC (e t : V) : V :=
  ^∀ ^∀ FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (subst ℒₛₑₜ (e ∷ ^#1 ∷ ^#0 ∷ 0) (tq ι.eq : V))
    (FFL.FirstOrder.Arithmetic.Bootstrapping.imp ℒₛₑₜ (subst ℒₛₑₜ (^#1 ∷ 0) (G ι e 0 t)) (subst ℒₛₑₜ (^#0 ∷ 0) (G ι e 0 t)))

noncomputable def totC (e t : V) : V := ^∃ G ι e 0 t

instance funC_definable : 𝚺ᴬ₁-Function₂ (funC ι : V → V → V) := by unfold funC; aesop (config := { terminal := true }) (rule_sets := [Definability])
instance congC_definable : 𝚺ᴬ₁-Function₂ (congC ι : V → V → V) := by unfold congC; aesop (config := { terminal := true }) (rule_sets := [Definability])
instance totC_definable : 𝚺ᴬ₁-Function₂ (totC ι : V → V → V) := by unfold totC; aesop (config := { terminal := true }) (rule_sets := [Definability])

/-- The equality template at the marker and two terms. -/
noncomputable abbrev tEq {n : ℕ} (e : Bootstrapping.Term V ℒₛₑₜ) (a b : Bootstrapping.Semiterm V ℒₛₑₜ n) :
    Bootstrapping.Semiformula V ℒₛₑₜ n :=
  (⌜ι.eq⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 3).subst ![cl e, a, b]

variable (e : Bootstrapping.Term V ℒₛₑₜ)

noncomputable def funF (t : Bootstrapping.Term V ℒₒᵣ) : Bootstrapping.Formula V ℒₛₑₜ :=
  ∀¹ ∀¹ ((gr ι e t).subst ![#'1] 🡒 (gr ι e t).subst ![#'0] 🡒 tEq ι e #'1 #'0)

noncomputable def congF (t : Bootstrapping.Term V ℒₒᵣ) : Bootstrapping.Formula V ℒₛₑₜ :=
  ∀¹ ∀¹ (tEq ι e #'1 #'0 🡒 (gr ι e t).subst ![#'1] 🡒 (gr ι e t).subst ![#'0])

noncomputable def totF (t : Bootstrapping.Term V ℒₒᵣ) : Bootstrapping.Formula V ℒₛₑₜ := ∃¹ gr ι e t

lemma funF_val (t : Bootstrapping.Term V ℒₒᵣ) : (funF ι e t).val = funC ι e.val t.val := by
  simp [funF, funC, tmpl_val]
lemma congF_val (t : Bootstrapping.Term V ℒₒᵣ) : (congF ι e t).val = congC ι e.val t.val := by
  simp [congF, congC, tmpl_val]
lemma totF_val (t : Bootstrapping.Term V ℒₒᵣ) : (totF ι e t).val = totC ι e.val t.val := by
  simp [totF, totC]

@[simp] lemma funF_shift (t : Bootstrapping.Term V ℒₒᵣ) :
    (funF ι e t).shift = funF ι e.shift t.shift := by
  simp [funF, Bootstrapping.Semiformula.shift_substs]
@[simp] lemma congF_shift (t : Bootstrapping.Term V ℒₒᵣ) :
    (congF ι e t).shift = congF ι e.shift t.shift := by
  simp [congF, Bootstrapping.Semiformula.shift_substs]
@[simp] lemma totF_shift (t : Bootstrapping.Term V ℒₒᵣ) :
    (totF ι e t).shift = totF ι e.shift t.shift := by
  simp [totF]

/-- The propositional skeleton of functionality for a binary operation. -/
lemma prop_fun {L : Language} [L.Encodable] [L.LORDefinable] {T : InternalTheory V L}
    {a₃ a₁ b₂ b₀ e₃₁ e₂₀ x y z w e : Bootstrapping.Formula V L}
    (ia : T ⊢ a₃ 🡒 a₁ 🡒 e₃₁) (ib : T ⊢ b₂ 🡒 b₀ 🡒 e₂₀) (c₁ : T ⊢ e₃₁ 🡒 x 🡒 y)
    (c₂ : T ⊢ e₂₀ 🡒 y 🡒 z) (f : T ⊢ z 🡒 w 🡒 e) :
    T ⊢ (a₃ ⋏ b₂) ⋏ x 🡒 (a₁ ⋏ b₀) ⋏ w 🡒 e := by
  classical
  apply Entailment.FiniteContext.deduct'
  apply Entailment.FiniteContext.deduct
  have hP : [(a₁ ⋏ b₀) ⋏ w, (a₃ ⋏ b₂) ⋏ x] ⊢[T] (a₁ ⋏ b₀) ⋏ w := Entailment.FiniteContext.by_axm₀
  have hQ : [(a₁ ⋏ b₀) ⋏ w, (a₃ ⋏ b₂) ⋏ x] ⊢[T] (a₃ ⋏ b₂) ⋏ x :=
    Entailment.FiniteContext.by_axm (by simp)
  have ha₁ := Entailment.K_left (Entailment.K_left hP)
  have hb₀ := Entailment.K_right (Entailment.K_left hP)
  have hw := Entailment.K_right hP
  have ha₃ := Entailment.K_left (Entailment.K_left hQ)
  have hb₂ := Entailment.K_right (Entailment.K_left hQ)
  have hx := Entailment.K_right hQ
  have he₃₁ := Entailment.FiniteContext.of' ia ⨀ ha₃ ⨀ ha₁
  have he₂₀ := Entailment.FiniteContext.of' ib ⨀ hb₂ ⨀ hb₀
  have hy := Entailment.FiniteContext.of' c₁ ⨀ he₃₁ ⨀ hx
  have hz := Entailment.FiniteContext.of' c₂ ⨀ he₂₀ ⨀ hy
  exact Entailment.FiniteContext.of' f ⨀ hz ⨀ hw

/-! ## Proofs -/

variable {ι e} {U : Theory ℒₛₑₜ} [U.Δ₁]

theorem tcong (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Term V ℒₒᵣ) :
    U.internalize V ⊢ congF ι e t := by
  apply tprovable_iff_provable.mpr
  rw [congF_val]
  refine term_ind U (congC ι e.val) (by aesop (config := { terminal := true }) (rule_sets := [Definability])) (fun z => z.elim0) ?_ ?_ ?_ ?_ ?_ t
  · intro x
    rw [← congF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have s := tE_symm hF (e.shift.shift) (&'1) (&'0)
    have tr := tE_trans hF (e.shift.shift) (&'0) (&'1) (&'(x + 1 + 1))
    simp only [tE] at s tr
    refine FFL.Entailment.FiniteContext.deduct' ?_
    refine FFL.Entailment.FiniteContext.deduct ?_
    exact ((FFL.Entailment.FiniteContext.of' tr) ⨀ ((FFL.Entailment.FiniteContext.of' s) ⨀ FFL.Entailment.FiniteContext.by_axm₁)) ⨀ FFL.Entailment.FiniteContext.by_axm₀
  · rw [← congF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have c := tZ_cong hF (e.shift.shift) (&'1) (&'0)
    simp only [tE, tZ] at c
    exact c
  · rw [← congF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have c := tO_cong hF (e.shift.shift) (&'1) (&'0)
    simp only [tE, tO] at c
    exact c
  · intro a b _ _
    rw [← congF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply exs₂_imp_ctx!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    refine imp_exs₂_of₂! (&'0) (&'1) ?_
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have c := tA_cong₃ hF (e.shift.shift.shift.shift) (&'1) (&'0) (&'3) (&'2)
    simp only [tE, tA] at c
    refine FFL.Entailment.FiniteContext.deduct' ?_
    refine FFL.Entailment.FiniteContext.deduct ?_
    refine FFL.Entailment.K_intro ?_ ?_
    · exact FFL.Entailment.K_left FFL.Entailment.FiniteContext.by_axm₀
    · exact ((FFL.Entailment.FiniteContext.of' c) ⨀ FFL.Entailment.FiniteContext.by_axm₁) ⨀ (FFL.Entailment.K_right FFL.Entailment.FiniteContext.by_axm₀)
  · intro a b _ _
    rw [← congF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply exs₂_imp_ctx!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    refine imp_exs₂_of₂! (&'0) (&'1) ?_
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have c := tM_cong₃ hF (e.shift.shift.shift.shift) (&'1) (&'0) (&'3) (&'2)
    simp only [tE, tM] at c
    refine FFL.Entailment.FiniteContext.deduct' ?_
    refine FFL.Entailment.FiniteContext.deduct ?_
    refine FFL.Entailment.K_intro ?_ ?_
    · exact FFL.Entailment.K_left FFL.Entailment.FiniteContext.by_axm₀
    · exact ((FFL.Entailment.FiniteContext.of' c) ⨀ FFL.Entailment.FiniteContext.by_axm₁) ⨀ (FFL.Entailment.K_right FFL.Entailment.FiniteContext.by_axm₀)

theorem tfun (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Term V ℒₒᵣ) :
    U.internalize V ⊢ funF ι e t := by
  apply tprovable_iff_provable.mpr
  rw [funF_val]
  refine term_ind U (funC ι e.val) (by aesop (config := { terminal := true }) (rule_sets := [Definability])) (fun z => z.elim0) ?_ ?_ ?_ ?_ ?_ t
  · intro x
    rw [← funF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have s := tE_symm hF (e.shift.shift) (&'0) (&'(x + 1 + 1))
    have tr := tE_trans hF (e.shift.shift) (&'1) (&'(x + 1 + 1)) (&'0)
    simp only [tE] at s tr
    refine FFL.Entailment.FiniteContext.deduct' ?_
    refine FFL.Entailment.FiniteContext.deduct ?_
    exact ((FFL.Entailment.FiniteContext.of' tr) ⨀ FFL.Entailment.FiniteContext.by_axm₁) ⨀ ((FFL.Entailment.FiniteContext.of' s) ⨀ FFL.Entailment.FiniteContext.by_axm₀)
  · rw [← funF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have c := tZ_fun hF (e.shift.shift) (&'1) (&'0)
    simp only [tE, tZ] at c
    exact c
  · rw [← funF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have c := tO_fun hF (e.shift.shift) (&'1) (&'0)
    simp only [tE, tO] at c
    exact c
  · intro a b iha ihb
    have ia : U.internalize V ⊢ funF ι e a := tprovable_iff_provable.mpr (by rwa [funF_val])
    have ib : U.internalize V ⊢ funF ι e b := tprovable_iff_provable.mpr (by rwa [funF_val])
    rw [← funF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply exs₂_imp!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply exs₂_imp_ctx!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have ia6 := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift!
      (TProof.shift! ia)))))
    have ib6 := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift!
      (TProof.shift! ib)))))
    simp only [funF_shift] at ia6 ib6
    unfold funF at ia6 ib6
    have ia' := all₂_imp! _ (&'1) (&'3) ⨀ ia6
    have ib' := all₂_imp! _ (&'0) (&'2) ⨀ ib6
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8] at ia' ib'
    have c₁ := tA_cong₁ hF (e.shift.shift.shift.shift.shift.shift) (&'3) (&'1) (&'2) (&'5)
    have c₂ := tA_cong₂ hF (e.shift.shift.shift.shift.shift.shift) (&'1) (&'2) (&'0) (&'5)
    have f := tA_fun hF (e.shift.shift.shift.shift.shift.shift) (&'1) (&'0) (&'5) (&'4)
    simp only [tE, tA] at c₁ c₂ f
    exact prop_fun ia' ib' c₁ c₂ f
  · intro a b iha ihb
    have ia : U.internalize V ⊢ funF ι e a := tprovable_iff_provable.mpr (by rwa [funF_val])
    have ib : U.internalize V ⊢ funF ι e b := tprovable_iff_provable.mpr (by rwa [funF_val])
    rw [← funF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.all₂!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply exs₂_imp!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply exs₂_imp_ctx!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    have ia6 := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift!
      (TProof.shift! ia)))))
    have ib6 := TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift! (TProof.shift!
      (TProof.shift! ib)))))
    simp only [funF_shift] at ia6 ib6
    unfold funF at ia6 ib6
    have ia' := all₂_imp! _ (&'1) (&'3) ⨀ ia6
    have ib' := all₂_imp! _ (&'0) (&'2) ⨀ ib6
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8] at ia' ib'
    have c₁ := tM_cong₁ hF (e.shift.shift.shift.shift.shift.shift) (&'3) (&'1) (&'2) (&'5)
    have c₂ := tM_cong₂ hF (e.shift.shift.shift.shift.shift.shift) (&'1) (&'2) (&'0) (&'5)
    have f := tM_fun hF (e.shift.shift.shift.shift.shift.shift) (&'1) (&'0) (&'5) (&'4)
    simp only [tE, tM] at c₁ c₂ f
    exact prop_fun ia' ib' c₁ c₂ f

lemma tZ_ex (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ) :
    U.internalize V ⊢ ∃¹ (⌜ι.zero⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 2).subst ![cl e, #'0] := by
  have h := TProof.specialize! (by simpa using internal_provable_of_outer_provable (V := V) hF.zero_ex) e
  simpa [Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb, SemitermVec.q,
    Semiformula.substs_substs, Bootstrapping.Semiformula.substs_substs, Matrix.vecHead,
    Matrix.vecTail] using h

lemma tO_ex (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ) :
    U.internalize V ⊢ ∃¹ (⌜ι.one⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 2).subst ![cl e, #'0] := by
  have h := TProof.specialize! (by simpa using internal_provable_of_outer_provable (V := V) hF.one_ex) e
  simpa [Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb, SemitermVec.q,
    Semiformula.substs_substs, Bootstrapping.Semiformula.substs_substs, Matrix.vecHead,
    Matrix.vecTail] using h

lemma tA_ex (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ) (a b : V) :
    U.internalize V ⊢
      ∃¹ (⌜ι.add⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 4).subst ![cl e, &'a, &'b, #'0] := by
  have h := TProof.specialize₃! (by simpa using internal_provable_of_outer_provable (V := V) hF.add_ex)
    (&'b) (&'a) e
  simpa [Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb, SemitermVec.q,
    Semiformula.substs_substs, Bootstrapping.Semiformula.substs_substs, Matrix.vecHead,
    Matrix.vecTail] using h

lemma tM_ex (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ) (a b : V) :
    U.internalize V ⊢
      ∃¹ (⌜ι.mul⌝ : Bootstrapping.Semiformula V ℒₛₑₜ 4).subst ![cl e, &'a, &'b, #'0] := by
  have h := TProof.specialize₃! (by simpa using internal_provable_of_outer_provable (V := V) hF.mul_ex)
    (&'b) (&'a) e
  simpa [Sentence.typed_quote_def, Rewriting.emb_subst_eq_subst_emb, SemitermVec.q,
    Semiformula.substs_substs, Bootstrapping.Semiformula.substs_substs, Matrix.vecHead,
    Matrix.vecTail] using h

theorem ttot (hF : InterpFacts ι U) (e : Bootstrapping.Term V ℒₛₑₜ) (t : Bootstrapping.Term V ℒₒᵣ) :
    U.internalize V ⊢ totF ι e t := by
  apply tprovable_iff_provable.mpr
  rw [totF_val]
  refine term_ind U (totC ι e.val) (by aesop (config := { terminal := true }) (rule_sets := [Definability])) (fun z => z.elim0) ?_ ?_ ?_ ?_ ?_ t
  · intro x
    rw [← totF_val ι e]; apply tprovable_iff_provable.mp
    apply TProof.exs! (&'x)
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    simpa [tE] using tE_refl hF e (&'x)
  · rw [← totF_val ι e]; apply tprovable_iff_provable.mp
    simpa [totF] using tZ_ex hF e
  · rw [← totF_val ι e]; apply tprovable_iff_provable.mp
    simpa [totF] using tO_ex hF e
  · intro a b iha ihb
    have ia : U.internalize V ⊢ totF ι e a := tprovable_iff_provable.mpr (by rwa [totF_val])
    have ib : U.internalize V ⊢ totF ι e b := tprovable_iff_provable.mpr (by rwa [totF_val])
    rw [← totF_val ι e]; apply tprovable_iff_provable.mp
    unfold totF at ia ib ⊢
    refine ?_ ⨀ ia ⨀ ib
    apply exs_imp!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply exs_imp_ctx!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    refine ?_ ⨀ tA_ex hF (e.shift.shift) 1 0
    apply exs_imp!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    refine imp_exs_of₃! (&'0) ?_
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    refine imp_exs₂_of₃! (&'1) (&'2) ?_
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    refine FFL.Entailment.FiniteContext.deduct' ?_
    refine FFL.Entailment.FiniteContext.deduct ?_
    refine FFL.Entailment.FiniteContext.deduct ?_
    exact FFL.Entailment.K_intro (FFL.Entailment.K_intro FFL.Entailment.FiniteContext.by_axm₁ FFL.Entailment.FiniteContext.by_axm₀) FFL.Entailment.FiniteContext.by_axm₂
  · intro a b iha ihb
    have ia : U.internalize V ⊢ totF ι e a := tprovable_iff_provable.mpr (by rwa [totF_val])
    have ib : U.internalize V ⊢ totF ι e b := tprovable_iff_provable.mpr (by rwa [totF_val])
    rw [← totF_val ι e]; apply tprovable_iff_provable.mp
    unfold totF at ia ib ⊢
    refine ?_ ⨀ ia ⨀ ib
    apply exs_imp!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    apply exs_imp_ctx!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    refine ?_ ⨀ tM_ex hF (e.shift.shift) 1 0
    apply exs_imp!
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    refine imp_exs_of₃! (&'0) ?_
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    refine imp_exs₂_of₃! (&'1) (&'2) ?_
    simp [SemitermVec.q, Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiterm.shift_substs, Bootstrapping.Semiformula.substs_substs, gr_add, gr_mul, gr_subst₂, one_add_one_eq_two, num3, num4, num5, num6, num7, num8]
    refine FFL.Entailment.FiniteContext.deduct' ?_
    refine FFL.Entailment.FiniteContext.deduct ?_
    refine FFL.Entailment.FiniteContext.deduct ?_
    exact FFL.Entailment.K_intro (FFL.Entailment.K_intro FFL.Entailment.FiniteContext.by_axm₁ FFL.Entailment.FiniteContext.by_axm₀) FFL.Entailment.FiniteContext.by_axm₂

end ZF209.Internal.Arith
end


