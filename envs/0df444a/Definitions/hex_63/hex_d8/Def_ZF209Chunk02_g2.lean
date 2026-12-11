-- Prove2me | Definitions.hex_63.hex_d8.Def_ZF209Chunk02_g2
-- name    : ZF209Chunk02_g2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:35:07.291688+00:00
-- url     : https://prove2.me/theorems/63d8488a-545d-5833-9461-57bb9c5da465
-- title:
--   ZF209Chunk02_g2
-- statement:
--   ZF209Chunk02_g2 is a continuation chunk in the ZF209 foundational development, following the published chunk 01_g2. It continues the construction with the same statements and proofs as the staged 02_g2 development, importing the published 01_g2 predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/zf209/ZF209Chunk02_g2/chunk_02_g2.lean (cont-19, gate run188).

module

public import Definitions.hex_78.hex_56.Def_ZF209Chunk01_g2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.List.MinMax

set_option autoImplicit false
set_option linter.unreachableTactic false
@[expose] public section

section
/-! unit: Foundation.Vorspiel.Finset.Basic (from Vendor/Foundation/Vorspiel/Finset/Basic.lean) -/



section

namespace Finset

variable {α : Type*} {β : Type*} {a b : α} {s : Finset α}

@[grind =]
lemma doubleton_subset [DecidableEq α] : ({a, b} : Finset α) ⊆ s ↔ a ∈ s ∧ b ∈ s := by
  constructor;
  · intro h;
    have ⟨ha, hb⟩ := Finset.insert_subset_iff.mp h;
    tauto;
  · rintro ⟨ha, hb⟩;
    apply Finset.insert_subset_iff.mpr;
    constructor;
    · assumption;
    · simpa;

/-
  Thanks to @plp127

  https://leanprover.zulipchat.com/#narrow/channel/217875-Is-there-code-for-X.3F/topic/ascending.2Fdecending.20lemmata.20related.20.60Set.60.20and.20.60Finset.60/near/539367015
-/
lemma no_ssubset_descending_chain {f : ℕ → Finset α} : ¬(∀ i, ∃ j > i, f j ⊂ f i) := by
  intro h
  have n := 0
  induction hf : f n using WellFoundedLT.fix generalizing n with subst hf | _ _ ih
  obtain ⟨m, -, hy⟩ := h n
  exact ih (f m) hy m rfl


section

noncomputable def rangeOfFinite {ι : Sort*} [Finite ι] (f : ι → α) : Finset α :=
  Set.Finite.toFinset (s := Set.range f) (Set.finite_range f)

lemma mem_rangeOfFinite_iff {ι : Sort*} [Finite ι] {f : ι → α} {a : α} :
    a ∈ rangeOfFinite f ↔ ∃ i : ι, f i = a := by simp [rangeOfFinite]

noncomputable def imageOfFinset [DecidableEq β]
    (s : Finset α) (f : (a : α) → a ∈ s → β) : Finset β :=
  Finset.biUnion s (rangeOfFinite <| f ·)

lemma mem_imageOfFinset_iff [DecidableEq β] {s : Finset α} {f : (a : α) → a ∈ s → β} {b : β} :
    b ∈ imageOfFinset s f ↔ ∃ (a : α) (ha : a ∈ s), f a ha = b := by
  simp [imageOfFinset, mem_rangeOfFinite_iff]

@[simp] lemma mem_imageOfFinset [DecidableEq β] {s : Finset α}
    (f : (a : α) → a ∈ s → β) (a : α) (ha : a ∈ s) :
    f a ha ∈ imageOfFinset s f := by simpa [mem_imageOfFinset_iff] using ⟨a, ha, rfl⟩

lemma erase_union [DecidableEq α] {a : α} {s t : Finset α} :
  (s ∪ t).erase a = (s.erase a) ∪ (t.erase a) := by ext; simp [and_or_left]

@[simp] lemma equiv_univ {α α'} [Fintype α] [Fintype α'] [DecidableEq α'] (e : α ≃ α') :
    (Finset.univ : Finset α).image e = Finset.univ := by ext x; simp

open scoped Classical in
@[simp] lemma sup_univ_equiv {α α'} [Fintype α] [Fintype α']
    [SemilatticeSup β] [OrderBot β] (f : α → β) (e : α' ≃ α) :
    Finset.sup Finset.univ (fun i => f (e i)) = Finset.sup Finset.univ f := by
  simpa [Function.comp] using! Eq.symm <| Finset.sup_image Finset.univ e f

lemma sup_univ_cast {α : Type _} [SemilatticeSup α] [OrderBot α]
    {n} (f : Fin n → α) (n') {h : n' = n} :
    Finset.sup Finset.univ (fun (i : Fin n') => f (i.cast h)) = Finset.sup Finset.univ f := by
  rcases h with rfl; simp

end

lemma biUnion_eq_empty [DecidableEq β] {s : Finset α} {f : α → Finset β} :
    s.biUnion f = ∅ ↔ ∀ i ∈ s, f i = ∅ := by
  constructor
  · intro h a ha; ext b
    have := by simpa using congrFun (congrArg Membership.mem h) b
    simpa using this a ha
  · intro h; ext b
    suffices ∀ x ∈ s, b ∉ f x by simpa
    intro a ha; simpa using congrFun (congrArg Membership.mem (h a ha)) b

end Finset

end
end

section
/-! unit: Foundation.Propositional.Entailment.Minimal (from Vendor/Foundation/Propositional/Entailment/Minimal.lean) -/


section

namespace FFL.Axioms

variable {F : Type*} [LogicalConnective F]
variable (φ ψ χ : F)

protected abbrev NegEquiv [LogicalNeutral F] := ∼φ 🡘 (φ 🡒 ⊥)

protected abbrev Verum [LogicalNeutral F] : F := ⊤

protected abbrev ImplyK := φ 🡒 ψ 🡒 φ

protected abbrev ImplyS := (φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 φ 🡒 χ

protected abbrev AndElim₁ := φ ⋏ ψ 🡒 φ

protected abbrev AndElim₂ := φ ⋏ ψ 🡒 ψ

protected abbrev AndInst := φ 🡒 ψ 🡒 φ ⋏ ψ

protected abbrev OrInst₁ := φ 🡒 φ ⋎ ψ

protected abbrev OrInst₂ := ψ 🡒 φ ⋎ ψ

protected abbrev OrElim := (φ 🡒 χ) 🡒 (ψ 🡒 χ) 🡒 (φ ⋎ ψ 🡒 χ)

end FFL.Axioms

namespace FFL.Entailment

section

variable {S F : Type*} [LogicalConnective F] [Entailment S F]
variable {𝓢 : S} {φ ψ χ : F}

class ModusPonens (𝓢 : S) where
  mdp {φ ψ : F} : 𝓢 ⊢ φ 🡒 ψ → 𝓢 ⊢ φ → 𝓢 ⊢ ψ

export ModusPonens (mdp)

infixl:90 "⨀" => mdp

/-- Negation `∼φ` is equivalent to `φ 🡒 ⊥` on **system**.

This is weaker asssumption than _"introducing `∼φ` as an abbreviation of `φ 🡒 ⊥`" (`NegAbbrev`)_.
-/
class NegationEquiv [LogicalNeutral F] (𝓢 : S) where
  neg_equiv {φ : F} : 𝓢 ⊢ Axioms.NegEquiv φ
export NegationEquiv (neg_equiv)

attribute [simp] neg_equiv

class HasAxiomVerum [LogicalNeutral F] (𝓢 : S) where
  verum : 𝓢 ⊢ Axioms.Verum
export HasAxiomVerum (verum)

attribute [simp] verum

class HasAxiomImplyK (𝓢 : S) where
  implyK {φ ψ : F} : 𝓢 ⊢ Axioms.ImplyK φ ψ
export HasAxiomImplyK (implyK)

attribute [simp] implyK

lemma C_of_conseq [ModusPonens 𝓢] [HasAxiomImplyK 𝓢] (h : 𝓢 ⊢ φ) : 𝓢 ⊢ ψ 🡒 φ := implyK ⨀ h
alias dhyp := C_of_conseq

class HasAxiomImplyS (𝓢 : S) where
  implyS {φ ψ χ : F} : 𝓢 ⊢ Axioms.ImplyS φ ψ χ
export HasAxiomImplyS (implyS)

attribute [simp] implyS

class HasAxiomAndElim (𝓢 : S) where
  and₁ {φ ψ : F} : 𝓢 ⊢ Axioms.AndElim₁ φ ψ
  and₂ {φ ψ : F} : 𝓢 ⊢ Axioms.AndElim₂ φ ψ
export HasAxiomAndElim (and₁ and₂)

attribute [simp] and₁

@[grind ->] lemma K_left [ModusPonens 𝓢] [HasAxiomAndElim 𝓢] (d : 𝓢 ⊢ φ ⋏ ψ) : 𝓢 ⊢ φ := and₁ ⨀ d

attribute [simp] and₂

@[grind ->] lemma K_right [ModusPonens 𝓢] [HasAxiomAndElim 𝓢] (d : 𝓢 ⊢ φ ⋏ ψ) : 𝓢 ⊢ ψ := and₂ ⨀ d

class HasAxiomAndInst (𝓢 : S) where
  and₃ {φ ψ : F} : 𝓢 ⊢ Axioms.AndInst φ ψ
export HasAxiomAndInst (and₃)

attribute [simp] and₃

@[grind <-] lemma K_intro [ModusPonens 𝓢] [HasAxiomAndInst 𝓢] (d₁ : 𝓢 ⊢ φ) (d₂ : 𝓢 ⊢ ψ) :
    𝓢 ⊢ φ ⋏ ψ := and₃ ⨀ d₁ ⨀ d₂

class HasAxiomOrInst (𝓢 : S) where
  or₁ {φ ψ : F} : 𝓢 ⊢ Axioms.OrInst₁ φ ψ
  or₂ {φ ψ : F} : 𝓢 ⊢ Axioms.OrInst₂ φ ψ
export HasAxiomOrInst (or₁ or₂)

attribute [simp] or₁

@[grind .] lemma A_intro_left [HasAxiomOrInst 𝓢] [ModusPonens 𝓢] (d : 𝓢 ⊢ φ) : 𝓢 ⊢ φ ⋎ ψ := or₁ ⨀ d

attribute [simp] or₂

@[grind .] lemma A_intro_right [HasAxiomOrInst 𝓢] [ModusPonens 𝓢] (d : 𝓢 ⊢ ψ) : 𝓢 ⊢ φ ⋎ ψ := or₂ ⨀ d

class HasAxiomOrElim (𝓢 : S) where
  or₃ {φ ψ χ : F} : 𝓢 ⊢ Axioms.OrElim φ ψ χ
export HasAxiomOrElim (or₃)

attribute [simp] or₃

lemma left_A_intro [HasAxiomOrElim 𝓢] [ModusPonens 𝓢] (d₁ : 𝓢 ⊢ φ 🡒 χ) (d₂ : 𝓢 ⊢ ψ 🡒 χ) :
    𝓢 ⊢ φ ⋎ ψ 🡒 χ := or₃ ⨀ d₁ ⨀ d₂
alias CA_of_C_of_C := left_A_intro

lemma of_C_of_C_of_A [HasAxiomOrElim 𝓢] [ModusPonens 𝓢] (d₁ : 𝓢 ⊢ φ 🡒 χ) (d₂ : 𝓢 ⊢ ψ 🡒 χ)
    (d₃ : 𝓢 ⊢ φ ⋎ ψ) : 𝓢 ⊢ χ := or₃ ⨀ d₁ ⨀ d₂ ⨀ d₃
alias A_cases := of_C_of_C_of_A

protected class Minimal [LogicalNeutral F] (𝓢 : S) extends
              ModusPonens 𝓢,
              NegationEquiv 𝓢,
              HasAxiomVerum 𝓢,
              HasAxiomImplyK 𝓢, HasAxiomImplyS 𝓢,
              HasAxiomAndElim 𝓢, HasAxiomAndInst 𝓢,
              HasAxiomOrInst 𝓢, HasAxiomOrElim 𝓢

end

section

variable {S F : Type*} [LogicalConnective F] [Entailment S F]
variable {𝓢 : S} [ModusPonens 𝓢] {φ ψ χ : F}
variable {φ₁ φ₂ ψ₁ ψ₂ s t u : F}

lemma CO_of_N [LogicalNeutral F] [HasAxiomAndElim 𝓢] [NegationEquiv 𝓢] :
    𝓢 ⊢ ∼φ → 𝓢 ⊢ φ 🡒 ⊥ := fun h => (K_left neg_equiv) ⨀ h
lemma N_of_CO [LogicalNeutral F] [HasAxiomAndElim 𝓢] [NegationEquiv 𝓢] :
    𝓢 ⊢ φ 🡒 ⊥ → 𝓢 ⊢ ∼φ := fun h => (K_right neg_equiv) ⨀ h
@[grind =] lemma N_iff_CO [LogicalNeutral F] [HasAxiomAndElim 𝓢] [NegationEquiv 𝓢] :
    𝓢 ⊢ ∼φ ↔ 𝓢 ⊢ φ 🡒 ⊥ := ⟨CO_of_N, N_of_CO⟩

@[grind ←] lemma E_intro [HasAxiomAndInst 𝓢] (b₁ : 𝓢 ⊢ φ 🡒 ψ) (b₂ : 𝓢 ⊢ ψ 🡒 φ) :
    𝓢 ⊢ φ 🡘 ψ := K_intro b₁ b₂

@[grind =] lemma K_intro_iff [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] :
    𝓢 ⊢ φ ⋏ ψ ↔ 𝓢 ⊢ φ ∧ 𝓢 ⊢ ψ := by grind
@[grind =] lemma E_intro_iff [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] :
    𝓢 ⊢ φ 🡘 ψ ↔ 𝓢 ⊢ φ 🡒 ψ ∧ 𝓢 ⊢ ψ 🡒 φ := ⟨fun h ↦ ⟨K_left h, K_right h⟩, by grind⟩

@[grind →] lemma C_of_E_mp [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] (h : 𝓢 ⊢ φ 🡘 ψ) :
    𝓢 ⊢ φ 🡒 ψ := K_left h

@[grind →] lemma C_of_E_mpr [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] (h : 𝓢 ⊢ φ 🡘 ψ) :
    𝓢 ⊢ ψ 🡒 φ := K_right h

@[grind →] lemma iff_of_E [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] (h : 𝓢 ⊢ φ 🡘 ψ) :
    𝓢 ⊢ φ ↔ 𝓢 ⊢ ψ := ⟨fun hp ↦ K_left h ⨀ hp, fun hq ↦ K_right h ⨀ hq⟩

@[simp] theorem C_id [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢] {φ : F} :
    𝓢 ⊢ φ 🡒 φ := implyS (φ := φ) (ψ := (φ 🡒 φ)) (χ := φ) ⨀ implyK ⨀ implyK

@[simp] theorem E_id [HasAxiomAndInst 𝓢] [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢] {φ : F} :
    𝓢 ⊢ φ 🡘 φ := K_intro C_id C_id

instance [LogicalNeutral F] [NegAbbrev F] [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢]
    [HasAxiomAndInst 𝓢] : Entailment.NegationEquiv 𝓢 where
  neg_equiv := by simp [Axioms.NegEquiv, NegAbbrev.neg]

@[simp] lemma NO [LogicalNeutral F] [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢] [NegationEquiv 𝓢]
    [HasAxiomAndElim 𝓢] : 𝓢 ⊢ ∼⊥ := N_of_CO C_id

@[grind →] lemma mdp₁ [HasAxiomImplyS 𝓢] (bqr : 𝓢 ⊢ φ 🡒 ψ 🡒 χ) (bq : 𝓢 ⊢ φ 🡒 ψ) :
    𝓢 ⊢ φ 🡒 χ := implyS ⨀ bqr ⨀ bq

infixl:90 "⨀₁" => mdp₁

@[grind →] lemma mdp₂ [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢] (bqr : 𝓢 ⊢ φ 🡒 ψ 🡒 χ 🡒 s)
    (bq : 𝓢 ⊢ φ 🡒 ψ 🡒 χ) : 𝓢 ⊢ φ 🡒 ψ 🡒 s := C_of_conseq (implyS) ⨀₁ bqr ⨀₁ bq

infixl:90 "⨀₂" => mdp₂

@[grind →] lemma mdp₃ [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢] (bqr : 𝓢 ⊢ φ 🡒 ψ 🡒 χ 🡒 s 🡒 t)
    (bq : 𝓢 ⊢ φ 🡒 ψ 🡒 χ 🡒 s) : 𝓢 ⊢ φ 🡒 ψ 🡒 χ 🡒 t :=
  (C_of_conseq <| C_of_conseq <| implyS) ⨀₂ bqr ⨀₂ bq

infixl:90 "⨀₃" => mdp₃

@[grind →] lemma mdp₄ [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢] (bqr : 𝓢 ⊢ φ 🡒 ψ 🡒 χ 🡒 s 🡒 t 🡒 u)
    (bq : 𝓢 ⊢ φ 🡒 ψ 🡒 χ 🡒 s 🡒 t) : 𝓢 ⊢ φ 🡒 ψ 🡒 χ 🡒 s 🡒 u :=
  (C_of_conseq <| C_of_conseq <| C_of_conseq <| implyS) ⨀₃ bqr ⨀₃ bq
infixl:90 "⨀₄" => mdp₄

@[grind <=] lemma C_trans [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢] (bpq : 𝓢 ⊢ φ 🡒 ψ)
    (bqr : 𝓢 ⊢ ψ 🡒 χ) : 𝓢 ⊢ φ 🡒 χ := implyS ⨀ C_of_conseq bqr ⨀ bpq

lemma C_replace [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢] (h₁ : 𝓢 ⊢ ψ₁ 🡒 φ₁) (h₂ : 𝓢 ⊢ φ₂ 🡒 ψ₂) :
    𝓢 ⊢ φ₁ 🡒 φ₂ → 𝓢 ⊢ ψ₁ 🡒 ψ₂ := fun h => C_trans h₁ <| C_trans h h₂

lemma E_replace [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢]
    (h₁ : 𝓢 ⊢ φ₁ 🡘 ψ₁) (h₂ : 𝓢 ⊢ φ₂ 🡘 ψ₂) (h₃ : 𝓢 ⊢ φ₁ 🡘 φ₂) : 𝓢 ⊢ ψ₁ 🡘 ψ₂ := by
  apply E_intro;
  · exact C_replace (C_of_E_mpr h₁) (C_of_E_mp h₂) (C_of_E_mp h₃);
  · exact C_replace (C_of_E_mpr h₂) (C_of_E_mp h₁) (C_of_E_mpr h₃);

@[grind <=]
lemma E_trans [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢]
    (h₁ : 𝓢 ⊢ φ 🡘 ψ) (h₂ : 𝓢 ⊢ ψ 🡘 χ) : 𝓢 ⊢ φ 🡘 χ := by
  apply E_intro;
  · exact C_trans (K_left h₁) (K_left h₂);
  · exact C_trans (K_right h₂) (K_right h₁);

@[grind .]
lemma CCCC [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢] :
    𝓢 ⊢ φ 🡒 ψ 🡒 χ 🡒 φ := C_trans implyK implyK

@[grind <=]
lemma CK_of_C_of_C [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢]
    (bq : 𝓢 ⊢ φ 🡒 ψ) (br : 𝓢 ⊢ φ 🡒 χ) : 𝓢 ⊢ φ 🡒 ψ ⋏ χ := C_of_conseq and₃ ⨀₁ bq ⨀₁ br

@[simp, grind .] lemma CKK [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢]
    [HasAxiomImplyS 𝓢] : 𝓢 ⊢ φ ⋏ ψ 🡒 ψ ⋏ φ := CK_of_C_of_C and₂ and₁

@[grind <-] lemma K_symm [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢]
    [HasAxiomImplyS 𝓢] (h : 𝓢 ⊢ φ ⋏ ψ) : 𝓢 ⊢ ψ ⋏ φ := CKK ⨀ h

@[simp] lemma CEE [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢] :
    𝓢 ⊢ (φ 🡘 ψ) 🡒 (ψ 🡘 φ) := CKK

@[grind <-] lemma E_symm [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢]
    [HasAxiomImplyS 𝓢] (h : 𝓢 ⊢ φ 🡘 ψ) : 𝓢 ⊢ ψ 🡘 φ := CEE ⨀ h

@[simp, grind .] lemma ECKCC [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢]
    [HasAxiomImplyS 𝓢] : 𝓢 ⊢ (φ ⋏ ψ 🡒 χ) 🡘 (φ 🡒 ψ 🡒 χ) := by
  let b₁ : 𝓢 ⊢ (φ ⋏ ψ 🡒 χ) 🡒 φ 🡒 ψ 🡒 χ := CCCC ⨀₃ C_of_conseq (ψ := φ ⋏ ψ 🡒 χ) and₃
  let b₂ : 𝓢 ⊢ (φ 🡒 ψ 🡒 χ) 🡒 φ ⋏ ψ 🡒 χ :=
    implyK ⨀₂ (C_of_conseq (ψ := φ 🡒 ψ 🡒 χ) and₁) ⨀₂ (C_of_conseq (ψ := φ 🡒 ψ 🡒 χ) and₂);
  exact E_intro b₁ b₂

lemma CC_of_CK [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢]
    (d : 𝓢 ⊢ φ ⋏ ψ 🡒 χ) : 𝓢 ⊢ φ 🡒 ψ 🡒 χ := (K_left <| ECKCC) ⨀ d
lemma CK_of_CC [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢]
    (d : 𝓢 ⊢ φ 🡒 ψ 🡒 χ) : 𝓢 ⊢ φ ⋏ ψ 🡒 χ := (K_right <| ECKCC) ⨀ d

@[grind =] lemma CK_iff_CC [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢]
    [HasAxiomImplyS 𝓢] : (𝓢 ⊢ φ ⋏ ψ 🡒 χ) ↔ (𝓢 ⊢ φ 🡒 ψ 🡒 χ) := iff_of_E ECKCC

@[simp] lemma CV [LogicalNeutral F] [HasAxiomVerum 𝓢] [HasAxiomImplyK 𝓢] :
    𝓢 ⊢ φ 🡒 ⊤ := C_of_conseq verum

@[grind →]
lemma unprovable_C_trans [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢] (hpq : 𝓢 ⊢ φ 🡒 ψ) :
    𝓢 ⊬ φ 🡒 χ → 𝓢 ⊬ ψ 🡒 χ := by
  contrapose!;
  exact C_trans hpq;

@[grind →]
lemma uniff_of_E [HasAxiomAndInst 𝓢] [HasAxiomAndElim 𝓢] [HasAxiomImplyK 𝓢] [HasAxiomImplyS 𝓢]
    (H : 𝓢 ⊢ φ 🡘 ψ) : 𝓢 ⊬ φ ↔ 𝓢 ⊬ ψ := by
  constructor;
  · intro hp hq; have := K_right H ⨀ hq; contradiction;
  · intro hq hp; have := K_left H ⨀ hp; contradiction;

end

section

variable {S F : Type*} [LogicalConnective F] [LogicalNeutral F] [Entailment S F]
variable {𝓢 : S} [Entailment.Minimal 𝓢] {φ ψ χ : F}

variable {Γ Δ : List F}

theorem conj₂_nth : (Γ : List F) → (n : ℕ) → (hn : n < Γ.length) → 𝓢 ⊢ ⋀Γ 🡒 Γ[n]
  |          [],     _, hn => by simp at hn
  |         [ψ],     0, _  => C_id
  | φ :: ψ :: Γ,     0, _  => and₁
  | φ :: ψ ::
    Γ, n + 1, hn => C_trans (and₂ (φ := φ)) (conj₂_nth (ψ :: Γ) n (Nat.succ_lt_succ_iff.mp hn))

open scoped Classical in
lemma left_Conj_intro {Γ : List F} {φ : F} (h : φ ∈ Γ) : 𝓢 ⊢ Γ.conj 🡒 φ :=
  match Γ with
  |     [] => by simp at h
  | ψ :: Γ =>
    if e : φ = ψ
    then e ▸ and₁
    else
      have : φ ∈ Γ := by simpa [e] using h
      C_trans and₂ (left_Conj_intro this)

lemma Conj_intro {Γ : List F} (b : (φ : F) → φ ∈ Γ → 𝓢 ⊢ φ) : 𝓢 ⊢ Γ.conj :=
  match Γ with
  |     [] => verum
  | ψ :: Γ => K_intro (b ψ (by simp)) (Conj_intro (fun ψ hq ↦ b ψ (by simp [hq])))

theorem right_Conj_intro (φ : F) (Γ : List F) (b : (ψ : F) → ψ ∈ Γ → 𝓢 ⊢ φ 🡒 ψ) : 𝓢 ⊢ φ 🡒 Γ.conj :=
  match Γ with
  |     [] => C_of_conseq verum
  | ψ :: Γ => CK_of_C_of_C (b ψ (by simp)) (right_Conj_intro φ Γ (fun ψ hq ↦ b ψ (by simp [hq])))

open scoped Classical in
lemma CConjConj (h : Δ ⊆ Γ) :
    𝓢 ⊢ Γ.conj 🡒 Δ.conj := right_Conj_intro _ _ (fun _ hq ↦ left_Conj_intro (h hq))

open scoped Classical in
lemma left_Conj₂_intro {Γ : List F} {φ : F} (h : φ ∈ Γ) : 𝓢 ⊢ ⋀Γ 🡒 φ :=
  have : Γ.idxOf φ < Γ.length := List.idxOf_lt_length_of_mem h
  cast <| conj₂_nth Γ (Γ.idxOf φ) (by assumption)

lemma Conj₂_intro {Γ : List F} (b : (φ : F) → φ ∈ Γ → 𝓢 ⊢ φ) : 𝓢 ⊢ ⋀Γ :=
  match Γ with
  |          [] => verum
  |         [ψ] => by apply b; simp;
  | ψ :: χ :: Γ => K_intro (b ψ (by simp)) (Conj₂_intro (by aesop))

lemma right_Conj₂_intro (φ : F) (Γ : List F) (b : (ψ : F) → ψ ∈ Γ → 𝓢 ⊢ φ 🡒 ψ) : 𝓢 ⊢ φ 🡒 ⋀Γ :=
  match Γ with
  |          [] => C_of_conseq verum
  |         [ψ] => by apply b; simp;
  | ψ :: χ :: Γ => by
    apply CK_of_C_of_C (b ψ (by simp)) (right_Conj₂_intro φ _ (fun ψ hq ↦ b ψ (by simp [hq])));

open scoped Classical in
lemma CConj₂Conj₂ {Γ Δ : List F} (h : Δ ⊆ Γ) : 𝓢 ⊢ ⋀Γ 🡒 ⋀Δ :=
  right_Conj₂_intro _ _ (fun _ hq ↦ left_Conj₂_intro (h hq))

section

variable {G T : Type*} [Entailment T G] [LogicalConnective G] [LogicalNeutral G] {𝓣 : T}

abbrev Minimal.ofEquiv (𝓢 : S) [Entailment.Minimal 𝓢] (𝓣 : T)
    (f : G →ˡᶜ F) (e : ∀ φ, 𝓢 ⊢ f φ ↔ 𝓣 ⊢ φ) : Entailment.Minimal 𝓣 where
  mdp {φ ψ} dpq dp := (e ψ).mp <| (by simpa using (e (φ 🡒 ψ)).mpr dpq) ⨀ (e φ).mpr dp
  neg_equiv := (e _).mp (by simp)
  verum := (e _).mp (by simp)
  implyK := (e _).mp (by simp)
  implyS := (e _).mp (by simp)
  and₁ := (e _).mp (by simp)
  and₂ := (e _).mp (by simp)
  and₃ := (e _).mp (by simp)
  or₁ := (e _).mp (by simp)
  or₂ := (e _).mp (by simp)
  or₃ := (e _).mp (by simp)

end

end

section

variable {F : Type*} {S : Type*}

structure FiniteContext (F) (𝓢 : S) where
  ctx : List F

namespace FiniteContext

variable {𝓢 : S}

instance : Coe (List F) (FiniteContext F 𝓢) := ⟨mk⟩

abbrev conj [LogicalConnective F] [LogicalNeutral F] (Γ : FiniteContext F 𝓢) : F := ⋀Γ.ctx

abbrev disj [LogicalConnective F] [LogicalNeutral F] (Γ : FiniteContext F 𝓢) : F := ⋁Γ.ctx

instance : EmptyCollection (FiniteContext F 𝓢) := ⟨⟨[]⟩⟩

instance : Membership F (FiniteContext F 𝓢) := ⟨fun Γ x => (x ∈ Γ.ctx)⟩

instance : HasSubset (FiniteContext F 𝓢) := ⟨(·.ctx ⊆ ·.ctx)⟩

instance : Adjoin F (FiniteContext F 𝓢) := ⟨(· :: ·.ctx)⟩

lemma mem_def {φ : F} {Γ : FiniteContext F 𝓢} : φ ∈ Γ ↔ φ ∈ Γ.ctx := iff_of_eq rfl

@[simp] lemma coe_subset_coe_iff {Γ Δ : List F} :
    (Γ : FiniteContext F 𝓢) ⊆ Δ ↔ Γ ⊆ Δ := iff_of_eq rfl

@[simp] lemma mem_coe_iff {φ : F} {Γ : List F} :
    φ ∈ (Γ : FiniteContext F 𝓢) ↔ φ ∈ Γ := iff_of_eq rfl

@[simp] lemma not_mem_empty (φ : F) :
    ¬φ ∈ (∅ : FiniteContext F 𝓢) := by simp [EmptyCollection.emptyCollection]

instance : AdjunctiveSet F (FiniteContext F 𝓢) where
  subset_iff := List.subset_def
  not_mem_empty := by simp
  mem_cons_iff := by simp [Adjoin.adjoin, mem_def]

variable [Entailment S F] [LogicalConnective F] [LogicalNeutral F]
variable {Γ : List F} {φ ψ χ : F}

instance (𝓢 : S) : Entailment (FiniteContext F 𝓢) F := ⟨(𝓢 ⊢ ·.conj 🡒 ·)⟩

abbrev Provable (𝓢 : S) (Γ : List F) (φ : F) : Prop := (Γ : FiniteContext F 𝓢) ⊢ φ

abbrev Unprovable (𝓢 : S) (Γ : List F) (φ : F) : Prop := (Γ : FiniteContext F 𝓢) ⊬ φ

abbrev ProvableSet (𝓢 : S) (Γ : List F) (s : Set F) : Prop := (Γ : FiniteContext F 𝓢) ⊢* s

notation Γ:45 " ⊢[" 𝓢 "] " φ:46 => Provable 𝓢 Γ φ

notation Γ:45 " ⊬[" 𝓢 "] " φ:46 => Unprovable 𝓢 Γ φ

notation Γ:45 " ⊢[" 𝓢 "]* " s:46 => ProvableSet 𝓢 Γ s

lemma entailment_def (Γ : FiniteContext F 𝓢) (φ : F) : (Γ ⊢ φ) = (𝓢 ⊢ Γ.conj 🡒 φ) := rfl

lemma toₛ (b : Γ ⊢[𝓢] φ) : 𝓢 ⊢ ⋀Γ 🡒 φ := b

lemma provable_iff {φ : F} : Γ ⊢[𝓢] φ ↔ 𝓢 ⊢ ⋀Γ 🡒 φ := iff_of_eq rfl

section

variable {Γ Δ E : List F}
variable [Entailment.Minimal 𝓢]

open scoped Classical in
instance : Axiomatized (FiniteContext F 𝓢) where
  prfAxm := fun hp ↦ left_Conj₂_intro hp
  weakening := fun H _ b ↦ C_trans (CConj₂Conj₂ H) b

instance : Compact (FiniteContext F 𝓢) where
  finite_provable {Γ _} b :=
    ⟨Γ, by simp, by rcases Γ; simp [AdjunctiveSet.Finite, AdjunctiveSet.set], b⟩

lemma nth_axm {Γ} (n : ℕ) (h : n < Γ.length := by simp) : Γ ⊢[𝓢] Γ[n] := conj₂_nth Γ n h

open scoped Classical in
lemma by_axm {φ} (h : φ ∈ Γ := by simp) : Γ ⊢[𝓢] φ := Axiomatized.prfAxm (by simpa)

open scoped Classical in
lemma weakening (h : Γ ⊆ Δ) {φ} : Γ ⊢[𝓢] φ → Δ ⊢[𝓢] φ := Axiomatized.weakening (by simpa)

lemma of {φ : F} (b : 𝓢 ⊢ φ) : Γ ⊢[𝓢] φ := C_of_conseq (ψ := ⋀Γ) b

lemma emptyPrf {φ : F} : [] ⊢[𝓢] φ → 𝓢 ⊢ φ := fun b ↦ b ⨀ verum

theorem provable_iff_provable {φ : F} : 𝓢 ⊢ φ ↔ [] ⊢[𝓢] φ :=
  ⟨of, emptyPrf⟩

open scoped Classical in
lemma of' (h : 𝓢 ⊢ φ) : Γ ⊢[𝓢] φ := weakening (by simp) <| provable_iff_provable.mp h

@[simp] lemma id : [φ] ⊢[𝓢] φ := nth_axm 0

lemma by_axm₀ : (φ :: Γ) ⊢[𝓢] φ := nth_axm 0

lemma by_axm₁ : (φ :: ψ :: Γ) ⊢[𝓢] ψ := nth_axm 1

lemma by_axm₂ : (φ :: ψ :: χ :: Γ) ⊢[𝓢] χ := nth_axm 2

instance (Γ : FiniteContext F 𝓢) : Entailment.ModusPonens Γ := ⟨mdp₁⟩

instance (Γ : FiniteContext F 𝓢) : Entailment.HasAxiomVerum Γ := ⟨of verum⟩

instance (Γ : FiniteContext F 𝓢) : Entailment.HasAxiomImplyK Γ := ⟨of implyK⟩

instance (Γ : FiniteContext F 𝓢) : Entailment.HasAxiomImplyS Γ := ⟨of implyS⟩

instance (Γ : FiniteContext F 𝓢) : Entailment.HasAxiomAndElim Γ := ⟨of and₁, of and₂⟩

instance (Γ : FiniteContext F 𝓢) : Entailment.HasAxiomAndInst Γ := ⟨of and₃⟩

instance (Γ : FiniteContext F 𝓢) : Entailment.HasAxiomOrInst Γ := ⟨of or₁, of or₂⟩

instance (Γ : FiniteContext F 𝓢) : Entailment.HasAxiomOrElim Γ := ⟨of or₃⟩

instance (Γ : FiniteContext F 𝓢) : Entailment.NegationEquiv Γ := ⟨of neg_equiv⟩

instance (Γ : FiniteContext F 𝓢) : Entailment.Minimal Γ where

open scoped Classical in
lemma mdp' (bΓ : Γ ⊢[𝓢] φ 🡒 ψ) (bΔ : Δ ⊢[𝓢] φ) : (Γ ++ Δ) ⊢[𝓢] ψ :=
  wk (by simp) bΓ ⨀ wk (by simp) bΔ

lemma deduct {φ ψ : F} : {Γ : List F} → (φ :: Γ) ⊢[𝓢] ψ → Γ ⊢[𝓢] φ 🡒 ψ
  | .nil => fun b ↦ provable_iff.mpr <| C_of_conseq (toₛ b)
  | .cons _ _ => fun b ↦ provable_iff.mpr <| CC_of_CK (C_trans CKK (toₛ b))

lemma deductInv {φ ψ : F} : {Γ : List F} → Γ ⊢[𝓢] φ 🡒 ψ → (φ :: Γ) ⊢[𝓢] ψ
  | .nil => fun b ↦ provable_iff.mpr <| toₛ b ⨀ verum
  | .cons _ _ => fun b ↦ provable_iff.mpr <| C_trans CKK (CK_of_CC (toₛ b))

lemma deduct_iff {φ ψ : F} {Γ : List F} : Γ ⊢[𝓢] φ 🡒 ψ ↔ (φ :: Γ) ⊢[𝓢] ψ :=
  ⟨deductInv, deduct⟩

lemma deduct' : [φ] ⊢[𝓢] ψ → 𝓢 ⊢ φ 🡒 ψ := fun b ↦ emptyPrf <| deduct b

lemma deductInv' : 𝓢 ⊢ φ 🡒 ψ → [φ] ⊢[𝓢] ψ := fun b ↦ deductInv <| of b

instance deduction : Deduction (FiniteContext F 𝓢) where
  ofInsert := deduct
  inv := deductInv

open scoped Classical in
instance : StrongCut (FiniteContext F 𝓢) (FiniteContext F 𝓢) :=
  ⟨fun {Γ Δ _} bΓ bΔ ↦
    have : Γ ⊢ Δ.conj := Conj₂_intro (fun _ hp ↦ bΓ hp)
    C_trans this bΔ⟩

end

end FiniteContext

variable (F)

structure Context (𝓢 : S) where
  ctx : Set F

variable {F}

namespace Context

variable {𝓢 : S}

instance : Coe (Set F) (Context F 𝓢) := ⟨mk⟩

instance : EmptyCollection (Context F 𝓢) := ⟨⟨∅⟩⟩

instance : Membership F (Context F 𝓢) := ⟨fun Γ x => (x ∈ Γ.ctx)⟩

instance : HasSubset (Context F 𝓢) := ⟨(·.ctx ⊆ ·.ctx)⟩

instance : Adjoin F (Context F 𝓢) := ⟨(⟨insert · ·.ctx⟩)⟩

lemma mem_def {φ : F} {Γ : Context F 𝓢} : φ ∈ Γ ↔ φ ∈ Γ.ctx := iff_of_eq rfl

@[simp] lemma coe_subset_coe_iff {Γ Δ : Set F} : (Γ : Context F 𝓢) ⊆ Δ ↔ Γ ⊆ Δ := iff_of_eq rfl

@[simp] lemma mem_coe_iff {φ : F} {Γ : Set F} : φ ∈ (Γ : Context F 𝓢) ↔ φ ∈ Γ := iff_of_eq rfl

@[simp] lemma not_mem_empty (φ : F) : ¬φ ∈ (∅ : Context F 𝓢) := by exact fun a ↦ a

instance : AdjunctiveSet F (Context F 𝓢) where
  subset_iff := by rintro ⟨s⟩ ⟨u⟩; simp [Set.subset_def]
  not_mem_empty := by simp
  mem_cons_iff := by simp [Adjoin.adjoin, mem_def]

variable [LogicalConnective F] [LogicalNeutral F] [Entailment S F]

instance (𝓢 : S) : Entailment (Context F 𝓢) F :=
  ⟨fun Γ φ ↦ ∃ Δ : List F, (∀ ψ ∈ Δ, ψ ∈ Γ) ∧ Δ ⊢[𝓢] φ⟩

variable (𝓢)

abbrev Provable (Γ : Set F) (φ : F) : Prop := (Γ : Context F 𝓢) ⊢ φ

abbrev Unprovable (Γ : Set F) (φ : F) : Prop := (Γ : Context F 𝓢) ⊬ φ

abbrev ProvableSet (Γ : Set F) (s : Set F) : Prop := (Γ : Context F 𝓢) ⊢* s

notation Γ:45 " *⊢[" 𝓢 "] " φ:46 => Provable 𝓢 Γ φ

notation Γ:45 " *⊬[" 𝓢 "] " φ:46 => Unprovable 𝓢 Γ φ

notation Γ:45 " *⊢[" 𝓢 "]* " s:46 => ProvableSet 𝓢 Γ s

section

variable {𝓢}
variable {Γ Δ : Set F} {φ ψ χ : F}

lemma provable_iff {φ : F} : Γ *⊢[𝓢] φ ↔ ∃ Δ : List F, (∀ ψ ∈ Δ, ψ ∈ Γ) ∧ Δ ⊢[𝓢] φ := Iff.rfl

section minimal

variable [Entailment.Minimal 𝓢]

open scoped Classical in
instance : Axiomatized (Context F 𝓢) where
  prfAxm := fun {Γ φ} hp ↦ ⟨[φ], by simpa using hp, FiniteContext.by_axm⟩
  weakening := fun h _ ⟨Δ, hΔ, b⟩ ↦ ⟨Δ, fun φ hp ↦ AdjunctiveSet.subset_iff.mp h φ (hΔ φ hp), b⟩

instance : Compact (Context F 𝓢) where
  finite_provable := fun {Γ _} ⟨Δ, hΔ, b⟩ ↦
    ⟨AdjunctiveSet.set Δ, by rcases Γ; exact hΔ, by simp [AdjunctiveSet.Finite, AdjunctiveSet.set],
      ⟨Δ, by simp [AdjunctiveSet.set], b⟩⟩

open scoped Classical in
lemma deduct {φ ψ : F} {Γ : Set F} : (insert φ Γ) *⊢[𝓢] ψ → Γ *⊢[𝓢] φ 🡒 ψ
  | ⟨Δ, h, b⟩ =>
    have h : ∀ ψ ∈ Δ, ψ = φ ∨ ψ ∈ Γ := by simpa using h
    have b' : (φ :: Δ.filter (· ≠ φ)) ⊢[𝓢] ψ :=
      FiniteContext.weakening
        (by simp [List.subset_def, List.mem_filter]; grind)
        b
    ⟨ Δ.filter (· ≠ φ), by
      intro ψ
      suffices ψ ∈ Δ → ψ ≠ φ → ψ ∈ Γ by simpa [List.mem_filter]
      intro hq ne
      rcases h ψ hq
      · contradiction
      · assumption,
      FiniteContext.deduct b' ⟩

lemma deductInv {φ ψ : F} {Γ : Set F} : Γ *⊢[𝓢] φ 🡒 ψ → (insert φ Γ) *⊢[𝓢] ψ
  | ⟨Δ, h, b⟩ => ⟨φ :: Δ, by simpa using fun χ hr ↦ Or.inr (h χ hr), FiniteContext.deductInv b⟩

open scoped Classical in
instance deduction : Deduction (Context F 𝓢) where
  ofInsert := deduct
  inv := deductInv

open scoped Classical in
lemma weakening (h : Γ ⊆ Δ) {φ : F} : Γ *⊢[𝓢] φ → Δ *⊢[𝓢] φ := Axiomatized.weakening (by simpa)

lemma of {φ : F} (b : 𝓢 ⊢ φ) : Γ *⊢[𝓢] φ := ⟨[], by simp, FiniteContext.of b⟩

open scoped Classical in
lemma mdp {Γ : Set F} : Γ *⊢[𝓢] φ 🡒 ψ → Γ *⊢[𝓢] φ → Γ *⊢[𝓢] ψ
  | ⟨Δ₁, h₁, b₁⟩, ⟨Δ₂, h₂, b₂⟩ =>
    ⟨Δ₁ ++ Δ₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (h₁ χ) (h₂ χ), FiniteContext.mdp' b₁ b₂⟩

open scoped Classical in
lemma by_axm (h : φ ∈ Γ) : Γ *⊢[𝓢] φ := Entailment.by_axm (by simpa)

lemma emptyPrf {φ : F} : ∅ *⊢[𝓢] φ → 𝓢 ⊢ φ := by
  rintro ⟨Γ, hΓ, h⟩;
  have := List.eq_nil_iff_forall_not_mem.mpr hΓ;
  subst this;
  exact FiniteContext.emptyPrf h;

lemma provable_iff_provable {φ : F} : 𝓢 ⊢ φ ↔ ∅ *⊢[𝓢] φ := ⟨of, emptyPrf⟩

open scoped Classical in
lemma iff_provable_context_provable_finiteContext_toList {Δ : Finset F} :
    ↑Δ *⊢[𝓢] φ ↔ Δ.toList ⊢[𝓢] φ := by
  constructor;
  · intro h;
    obtain ⟨Γ, hΓ₁, hΓ₂⟩ := Context.provable_iff.mp h;
    apply FiniteContext.weakening ?_ hΓ₂;
    intro ψ hψ;
    simpa using hΓ₁ ψ hψ;
  · intro h;
    apply Context.provable_iff.mpr;
    use Δ.toList;
    constructor;
    · simp only [Finset.mem_toList, SetLike.mem_coe];
      tauto;
    · assumption;

open scoped Classical in
instance minimal (Γ : Context F 𝓢) : Entailment.Minimal Γ where
  mdp := mdp
  verum := of verum
  implyK := of implyK
  implyS := of implyS
  and₁ := of and₁
  and₂ := of and₂
  and₃ := of and₃
  or₁ := of or₁
  or₂ := of or₂
  or₃ := of or₃
  neg_equiv := of neg_equiv

end minimal

end

end Context

end

section

variable {F : Type*} [LogicalConnective F] [LogicalNeutral F]
         {S : Type*} [Entailment S F]
         {𝓢 : S} [Entailment.Minimal 𝓢]
         {φ φ₁ φ₂ ψ ψ₁ ψ₂ χ ξ : F}
         {Γ Δ : List F}

open NegationEquiv
open FiniteContext
open List

@[simp] lemma CVNO : 𝓢 ⊢ ⊤ 🡒 ∼⊥ := deduct' NO

open scoped Classical in
lemma inner_mdp : 𝓢 ⊢ φ ⋏ (φ 🡒 ψ) 🡒 ψ := by
  apply deduct';
  have hp  : [φ, φ 🡒 ψ] ⊢[𝓢] φ := FiniteContext.by_axm;
  have hpq : [φ, φ 🡒 ψ] ⊢[𝓢] φ 🡒 ψ := FiniteContext.by_axm;
  exact hpq ⨀ hp;

open scoped Classical in
lemma bot_of_mem_either (h₁ : φ ∈ Γ) (h₂ : ∼φ ∈ Γ) : Γ ⊢[𝓢] ⊥ := by
  have hp : Γ ⊢[𝓢] φ := FiniteContext.by_axm h₁;
  have hnp : Γ ⊢[𝓢] φ 🡒 ⊥ := CO_of_N <| FiniteContext.by_axm h₂;
  exact hnp ⨀ hp

lemma neg_mdp (hnp : 𝓢 ⊢ ∼φ) (hn : 𝓢 ⊢ φ) : 𝓢 ⊢ ⊥ := (CO_of_N hnp) ⨀ hn

lemma right_A_intro_left (h : 𝓢 ⊢ φ 🡒 χ) : 𝓢 ⊢ φ 🡒 (χ ⋎ ψ) := by
  apply deduct';
  apply A_intro_left;
  apply deductInv;
  exact of h;

lemma right_A_intro_right (h : 𝓢 ⊢ ψ 🡒 χ) : 𝓢 ⊢ ψ 🡒 (φ ⋎ χ) := by
  apply deduct';
  apply A_intro_right;
  apply deductInv;
  exact of h;

open scoped Classical in
lemma right_K_intro (hq : 𝓢 ⊢ φ 🡒 ψ) (hr : 𝓢 ⊢ φ 🡒 χ) : 𝓢 ⊢ φ 🡒 ψ ⋏ χ := by
  apply deduct';
  replace hq : [] ⊢[𝓢] φ 🡒 ψ := of hq;
  replace hr : [] ⊢[𝓢] φ 🡒 χ := of hr;
  exact K_intro (mdp' hq FiniteContext.id) (mdp' hr FiniteContext.id)

lemma left_K_symm (d : 𝓢 ⊢ φ ⋏ ψ 🡒 χ) : 𝓢 ⊢ ψ ⋏ φ 🡒 χ := C_trans CKK d

open scoped Classical in
lemma left_K_intro_right (h : 𝓢 ⊢ φ 🡒 χ) : 𝓢 ⊢ (ψ ⋏ φ) 🡒 χ := by
  apply CK_iff_CC.mpr;
  apply deduct';
  exact FiniteContext.of' (Γ := [ψ]) h;

open scoped Classical in
lemma left_K_intro_left (h : 𝓢 ⊢ φ 🡒 χ) : 𝓢 ⊢ (φ ⋏ ψ) 🡒 χ := C_trans CKK (left_K_intro_right h)

open scoped Classical in
lemma cut {c : F} (d₁ : 𝓢 ⊢ φ₁ ⋏ c 🡒 ψ₁) (d₂ : 𝓢 ⊢ φ₂ 🡒 c ⋎ ψ₂) :
    𝓢 ⊢ φ₁ ⋏ φ₂ 🡒 ψ₁ ⋎ ψ₂ := by
  apply deduct';
  exact of_C_of_C_of_A (right_A_intro_left <| of' (CK_iff_CC.mp d₁) ⨀ (K_left id)) or₂
    (of' d₂ ⨀ K_right id);

lemma CAA : 𝓢 ⊢ φ ⋎ ψ 🡒 ψ ⋎ φ := by
  apply deduct';
  exact of_C_of_C_of_A or₂ or₁ <| FiniteContext.id

lemma A_symm (h : 𝓢 ⊢ φ ⋎ ψ) : 𝓢 ⊢ ψ ⋎ φ := CAA ⨀ h

lemma A_assoc : 𝓢 ⊢ φ ⋎ (ψ ⋎ χ) ↔ 𝓢 ⊢ (φ ⋎ ψ) ⋎ χ := by
  constructor;
  · intro h;
    exact of_C_of_C_of_A
      (right_A_intro_left <| right_A_intro_left C_id)
      (by
        apply provable_iff_provable.mpr;
        apply deduct_iff.mpr;
        exact of_C_of_C_of_A (right_A_intro_left <| right_A_intro_right C_id)
          (right_A_intro_right C_id) id;
      )
      h;
  · intro h;
    exact of_C_of_C_of_A
      (by
        apply provable_iff_provable.mpr;
        apply deduct_iff.mpr;
        exact of_C_of_C_of_A (right_A_intro_left C_id)
          (right_A_intro_right <| right_A_intro_left C_id) id;
      )
      (right_A_intro_right <| right_A_intro_right C_id)
      h;

lemma K_assoc : 𝓢 ⊢ (φ ⋏ ψ) ⋏ χ 🡘 φ ⋏ (ψ ⋏ χ) := by
  apply E_intro;
  · apply FiniteContext.deduct';
    have hp : [(φ ⋏ ψ) ⋏ χ] ⊢[𝓢] φ := K_left <| K_left id;
    have hq : [(φ ⋏ ψ) ⋏ χ] ⊢[𝓢] ψ := K_right <| K_left id;
    have hr : [(φ ⋏ ψ) ⋏ χ] ⊢[𝓢] χ := K_right id;
    exact K_intro hp (K_intro hq hr);
  · apply FiniteContext.deduct';
    have hp : [φ ⋏ (ψ ⋏ χ)] ⊢[𝓢] φ := K_left id;
    have hq : [φ ⋏ (ψ ⋏ χ)] ⊢[𝓢] ψ := K_left <| K_right id;
    have hr : [φ ⋏ (ψ ⋏ χ)] ⊢[𝓢] χ := K_right <| K_right id;
    apply K_intro;
    · exact K_intro hp hq;
    · exact hr;

lemma K_assoc_mp (h : 𝓢 ⊢ (φ ⋏ ψ) ⋏ χ) : 𝓢 ⊢ φ ⋏ (ψ ⋏ χ) := C_of_E_mp K_assoc ⨀ h
lemma K_assoc_mpr (h : 𝓢 ⊢ φ ⋏ (ψ ⋏ χ)) : 𝓢 ⊢ (φ ⋏ ψ) ⋏ χ := C_of_E_mpr K_assoc ⨀ h

lemma K_replace_left (hc : 𝓢 ⊢ φ ⋏ ψ) (h : 𝓢 ⊢ φ 🡒 χ) :
    𝓢 ⊢ χ ⋏ ψ := K_intro (h ⨀ K_left hc) (K_right hc)

lemma CKK_of_C (h : 𝓢 ⊢ φ 🡒 χ) : 𝓢 ⊢ φ ⋏ ψ 🡒 χ ⋏ ψ := by
  apply deduct';
  exact K_replace_left FiniteContext.id (of h)

lemma K_replace_right (hc : 𝓢 ⊢ φ ⋏ ψ) (h : 𝓢 ⊢ ψ 🡒 χ) :
    𝓢 ⊢ φ ⋏ χ := K_intro (K_left hc) (h ⨀ K_right hc)

lemma CKK_of_C' (h : 𝓢 ⊢ ψ 🡒 χ) : 𝓢 ⊢ φ ⋏ ψ 🡒 φ ⋏ χ := by
  apply deduct';
  exact K_replace_right (FiniteContext.id) (of h)

lemma K_replace (hc : 𝓢 ⊢ φ ⋏ ψ) (h₁ : 𝓢 ⊢ φ 🡒 χ) (h₂ : 𝓢 ⊢ ψ 🡒 ξ) :
    𝓢 ⊢ χ ⋏ ξ := K_replace_right (K_replace_left hc h₁) h₂

lemma CKK_of_C_of_C (h₁ : 𝓢 ⊢ φ 🡒 χ) (h₂ : 𝓢 ⊢ ψ 🡒 ξ) : 𝓢 ⊢ φ ⋏ ψ 🡒 χ ⋏ ξ := by
  apply deduct';
  exact K_replace FiniteContext.id (of h₁) (of h₂)

lemma A_replace_left (hc : 𝓢 ⊢ φ ⋎ ψ) (hp : 𝓢 ⊢ φ 🡒 χ) :
    𝓢 ⊢ χ ⋎ ψ := of_C_of_C_of_A (C_trans hp or₁) (or₂) hc

lemma CAA_of_C_left (hp : 𝓢 ⊢ φ 🡒 χ) : 𝓢 ⊢ φ ⋎ ψ 🡒 χ ⋎ ψ := by
  apply deduct';
  exact A_replace_left FiniteContext.id (of hp)

lemma A_replace_right (hc : 𝓢 ⊢ φ ⋎ ψ) (hq : 𝓢 ⊢ ψ 🡒 χ) :
    𝓢 ⊢ φ ⋎ χ := of_C_of_C_of_A (or₁) (C_trans hq or₂) hc

lemma CAA_of_C_right (hq : 𝓢 ⊢ ψ 🡒 χ) : 𝓢 ⊢ φ ⋎ ψ 🡒 φ ⋎ χ := by
  apply deduct';
  exact A_replace_right FiniteContext.id (of hq)

lemma A_replace (h : 𝓢 ⊢ φ₁ ⋎ ψ₁) (hp : 𝓢 ⊢ φ₁ 🡒 φ₂) (hq : 𝓢 ⊢ ψ₁ 🡒 ψ₂) :
    𝓢 ⊢ φ₂ ⋎ ψ₂ := A_replace_right (A_replace_left h hp) hq

lemma CAA_of_C_of_C (hp : 𝓢 ⊢ φ₁ 🡒 φ₂) (hq : 𝓢 ⊢ ψ₁ 🡒 ψ₂) : 𝓢 ⊢ φ₁ ⋎ ψ₁ 🡒 φ₂ ⋎ ψ₂ := by
  apply deduct';
  exact A_replace FiniteContext.id (of hp) (of hq) ;

lemma EAA_of_E_of_E (hp : 𝓢 ⊢ φ₁ 🡘 φ₂) (hq : 𝓢 ⊢ ψ₁ 🡘 ψ₂) : 𝓢 ⊢ φ₁ ⋎ ψ₁ 🡘 φ₂ ⋎ ψ₂ := by
  apply E_intro;
  · exact CAA_of_C_of_C (K_left hp) (K_left hq);
  · exact CAA_of_C_of_C (K_right hp) (K_right hq);

lemma EAAAA : 𝓢 ⊢ φ ⋎ (ψ ⋎ χ) 🡘 (φ ⋎ ψ) ⋎ χ := by
  apply E_intro;
  · exact deduct' <| A_assoc.mp id;
  · exact deduct' <| A_assoc.mpr id;

lemma EAA_of_E_right (d : 𝓢 ⊢ ψ 🡘 χ) : 𝓢 ⊢ φ ⋎ ψ 🡘 φ ⋎ χ := by
  apply E_intro;
  · apply CAA_of_C_right; exact K_left d;
  · apply CAA_of_C_right; exact K_right d;

lemma EAA_of_E_left (d : 𝓢 ⊢ φ 🡘 χ) : 𝓢 ⊢ φ ⋎ ψ 🡘 χ ⋎ ψ := by
  apply E_intro;
  · apply CAA_of_C_left; exact K_left d;
  · apply CAA_of_C_left; exact K_right d;

lemma EKK_of_E_of_E (hp : 𝓢 ⊢ φ₁ 🡘 φ₂) (hq : 𝓢 ⊢ ψ₁ 🡘 ψ₂) : 𝓢 ⊢ φ₁ ⋏ ψ₁ 🡘 φ₂ ⋏ ψ₂ := by
  apply E_intro;
  · exact CKK_of_C_of_C (K_left hp) (K_left hq);
  · exact CKK_of_C_of_C (K_right hp) (K_right hq);

lemma ECC_of_E_of_E (hp : 𝓢 ⊢ φ₁ 🡘 φ₂) (hq : 𝓢 ⊢ ψ₁ 🡘 ψ₂) : 𝓢 ⊢ (φ₁ 🡒 ψ₁) 🡘 (φ₂ 🡒 ψ₂) := by
  apply E_intro;
  · apply deduct'; exact C_trans (of <| K_right hp) <| C_trans (FiniteContext.id) (of <| K_left hq);
  · apply deduct'; exact C_trans (of <| K_left hp) <| C_trans (FiniteContext.id) (of <| K_right hq);

open scoped Classical in
lemma C_iff_C_of_E_of_E (hp : 𝓢 ⊢ φ₁ 🡘 φ₂) (hq : 𝓢 ⊢ ψ₁ 🡘 ψ₂) : 𝓢 ⊢ φ₁ 🡒 ψ₁ ↔ 𝓢 ⊢ φ₂ 🡒 ψ₂ :=
  iff_of_E (ECC_of_E_of_E hp hq)

open scoped Classical in
@[simp] lemma dni : 𝓢 ⊢ φ 🡒 ∼∼φ := by
  apply deduct';
  apply N_of_CO;
  apply deduct;
  exact bot_of_mem_either (φ := φ) (by simp) (by simp);

open scoped Classical in
lemma dni' (b : 𝓢 ⊢ φ) : 𝓢 ⊢ ∼∼φ := dni ⨀ b

open scoped Classical in
lemma ANNNN_of_A (d : 𝓢 ⊢ φ ⋎ ψ) :
    𝓢 ⊢ ∼∼φ ⋎ ∼∼ψ := of_C_of_C_of_A (C_trans dni or₁) (C_trans dni or₂) d

open scoped Classical in
lemma KNNNN_of_K (d : 𝓢 ⊢ φ ⋏ ψ) : 𝓢 ⊢ ∼∼φ ⋏ ∼∼ψ := K_intro (dni' <| K_left d) (dni' <| K_right d)

lemma CNNOO : 𝓢 ⊢ ∼∼⊥ 🡒 ⊥ := by
  apply deduct'
  have d₁ : [∼∼⊥] ⊢[𝓢] ∼⊥ 🡒 ⊥ := CO_of_N by_axm₀
  have d₂ : [∼∼⊥] ⊢[𝓢] ∼⊥ := N_of_CO C_id
  exact d₁ ⨀ d₂

open scoped Classical in
lemma ENNOO : 𝓢 ⊢ ∼∼⊥ 🡘 ⊥ := K_intro CNNOO dni

open scoped Classical in
@[simp] theorem CCCNN : 𝓢 ⊢ (φ 🡒 ψ) 🡒 (∼ψ 🡒 ∼φ) := by
  apply deduct';
  apply deduct;
  apply N_of_CO;
  apply deduct;
  have dp  : [φ, ∼ψ, φ 🡒 ψ] ⊢[𝓢] φ := FiniteContext.by_axm;
  have dpq : [φ, ∼ψ, φ 🡒 ψ] ⊢[𝓢] φ 🡒 ψ := FiniteContext.by_axm;
  have dq  : [φ, ∼ψ, φ 🡒 ψ] ⊢[𝓢] ψ := dpq ⨀ dp;
  have dnq : [φ, ∼ψ, φ 🡒 ψ] ⊢[𝓢] ψ 🡒 ⊥ := CO_of_N <| FiniteContext.by_axm;
  exact dnq ⨀ dq;

@[deprecated "use `CCCNN`" (since := "2026-07-20")] alias contra₀ := CCCNN

open scoped Classical in
lemma contra (b : 𝓢 ⊢ φ 🡒 ψ) : 𝓢 ⊢ ∼ψ 🡒 ∼φ := CCCNN ⨀ b

@[deprecated "use `contra`" (since := "2026-07-20")] alias contra₀' := contra

open scoped Classical in
@[grind <=] lemma CNNNN_of_C (b : 𝓢 ⊢ φ 🡒 ψ) : 𝓢 ⊢ ∼∼φ 🡒 ∼∼ψ := contra <| contra b

open scoped Classical in
@[simp] lemma CCCNNNN : 𝓢 ⊢ (φ 🡒 ψ) 🡒 (∼∼φ 🡒 ∼∼ψ) := deduct' <| CNNNN_of_C FiniteContext.id

open scoped Classical in
lemma CN_of_CN_right (b : 𝓢 ⊢ φ 🡒 ∼ψ) : 𝓢 ⊢ ψ 🡒 ∼φ := C_trans dni (contra b)

open scoped Classical in
lemma CCNCN : 𝓢 ⊢ (φ 🡒 ∼ψ) 🡒 (ψ 🡒 ∼φ) := deduct' <| CN_of_CN_right FiniteContext.id

open scoped Classical in
lemma ENN_of_E (b : 𝓢 ⊢ φ 🡘 ψ) : 𝓢 ⊢ ∼φ 🡘 ∼ψ := E_intro (contra <| K_right b) (contra <| K_left b)

section NegationEquiv

open scoped Classical in
@[simp] lemma ENNCCOO : 𝓢 ⊢ ∼∼φ 🡘 ((φ 🡒 ⊥) 🡒 ⊥) := by
  apply E_intro;
  · exact C_trans (by apply contra; exact K_right neg_equiv) (K_left neg_equiv)
  · exact C_trans (K_right neg_equiv) (by apply contra; exact K_left neg_equiv)

end NegationEquiv

open scoped Classical in
@[simp] lemma tne : 𝓢 ⊢ ∼(∼∼φ) 🡒 ∼φ := contra dni

open scoped Classical in
lemma tne' (b : 𝓢 ⊢ ∼(∼∼φ)) : 𝓢 ⊢ ∼φ := tne ⨀ b

open scoped Classical in
lemma tneIff : 𝓢 ⊢ ∼∼∼φ 🡘 ∼φ := K_intro tne dni

lemma CCC_of_C_left (h : 𝓢 ⊢ ψ 🡒 φ) : 𝓢 ⊢ (φ 🡒 χ) 🡒 (ψ 🡒 χ) := by
  apply deduct';
  exact C_trans (of h) id;

@[deprecated "use `CCC_of_C_left`" (since := "2026-07-20")] alias rev_dhyp_imp' := CCC_of_C_left

lemma C_iff_C_of_iff_left (h : 𝓢 ⊢ φ 🡘 ψ) : 𝓢 ⊢ φ 🡒 χ ↔ 𝓢 ⊢ ψ 🡒 χ := by
  constructor;
  · exact C_trans <| K_right h;
  · exact C_trans <| K_left h;

lemma C_iff_C_of_iff_right (h : 𝓢 ⊢ φ 🡘 ψ) : 𝓢 ⊢ χ 🡒 φ ↔ 𝓢 ⊢ χ 🡒 ψ := by
  constructor;
  · intro hrp; exact C_trans hrp <| K_left h;
  · intro hrq; exact C_trans hrq <| K_right h;

open scoped Classical in
lemma C_swap (h : 𝓢 ⊢ φ 🡒 ψ 🡒 χ) : 𝓢 ⊢ ψ 🡒 φ 🡒 χ := by
  apply deduct';
  apply deduct;
  exact (of (Γ := [φ, ψ]) h) ⨀ FiniteContext.by_axm ⨀ FiniteContext.by_axm;

open scoped Classical in
@[simp] lemma CCCCC : 𝓢 ⊢ (φ 🡒 ψ 🡒 χ) 🡒 (ψ 🡒 φ 🡒 χ) := deduct' <| C_swap FiniteContext.id

open scoped Classical in
lemma C_of_CC (h : 𝓢 ⊢ φ 🡒 φ 🡒 ψ) : 𝓢 ⊢ φ 🡒 ψ := by
  apply deduct';
  have := of (Γ := [φ]) h;
  exact this ⨀ (FiniteContext.by_axm) ⨀ (FiniteContext.by_axm);

open scoped Classical in
lemma CCC : 𝓢 ⊢ φ 🡒 (φ 🡒 ψ) 🡒 ψ := C_swap <| C_id

lemma CCC_of_C_right (h : 𝓢 ⊢ φ 🡒 ψ) : 𝓢 ⊢ (χ 🡒 φ) 🡒 (χ 🡒 ψ) := implyS ⨀ (C_of_conseq h)

open scoped Classical in
@[simp] lemma CNNCCNNNN : 𝓢 ⊢ ∼∼(φ 🡒 ψ) 🡒 (∼∼φ 🡒 ∼∼ψ) := by
  apply C_swap;
  apply deduct';
  exact C_trans (CNNNN_of_C <| deductInv <| of <| C_swap <| CCCNNNN) tne;

open scoped Classical in
lemma CNNNN_of_NNC (b : 𝓢 ⊢ ∼∼(φ 🡒 ψ)) : 𝓢 ⊢ ∼∼φ 🡒 ∼∼ψ := CNNCCNNNN ⨀ b

lemma O_intro_of_KN (h : 𝓢 ⊢ φ ⋏ ∼φ) : 𝓢 ⊢ ⊥ := (CO_of_N <| K_right h) ⨀ (K_left h)
/-- Law of contradiction -/
alias lac' := O_intro_of_KN

@[simp] lemma CKNO : 𝓢 ⊢ φ ⋏ ∼φ 🡒 ⊥ := by
  apply deduct';
  exact O_intro_of_KN (φ := φ) <| FiniteContext.id
/-- Law of contradiction -/
alias lac := CKNO

open scoped Classical in
@[simp] lemma CANNNK : 𝓢 ⊢ (∼φ ⋎ ∼ψ) 🡒 ∼(φ ⋏ ψ) := left_A_intro (contra and₁) (contra and₂)

open scoped Classical in
lemma NK_of_ANN (d : 𝓢 ⊢ ∼φ ⋎ ∼ψ) : 𝓢 ⊢ ∼(φ ⋏ ψ)  := CANNNK ⨀ d

open scoped Classical in
@[simp] lemma CKNNNA : 𝓢 ⊢ (∼φ ⋏ ∼ψ) 🡒 ∼(φ ⋎ ψ) := by
  apply CK_of_CC;
  apply deduct';
  apply deduct;
  apply N_of_CO;
  apply deduct;
  exact of_C_of_C_of_A (CO_of_N FiniteContext.by_axm) (CO_of_N FiniteContext.by_axm)
    (FiniteContext.by_axm (φ := φ ⋎ ψ));

open scoped Classical in
lemma NA_of_KNN (d : 𝓢 ⊢ ∼φ ⋏ ∼ψ) : 𝓢 ⊢ ∼(φ ⋎ ψ) := CKNNNA ⨀ d

open scoped Classical in
@[simp] lemma CNAKNN : 𝓢 ⊢ ∼(φ ⋎ ψ) 🡒 (∼φ ⋏ ∼ψ) := by
  apply deduct';
  exact K_intro (deductInv <| contra <| or₁) (deductInv <| contra <| or₂)

open scoped Classical in
lemma KNN_of_NA (b : 𝓢 ⊢ ∼(φ ⋎ ψ)) : 𝓢 ⊢ ∼φ ⋏ ∼ψ := CNAKNN ⨀ b

section Conjunction

variable {ι : Type*}

@[simp] lemma EConj₂Conj : {Γ : List F} → 𝓢 ⊢ ⋀Γ 🡘 Γ.conj
  | []          => E_id
  | [_]         => E_intro (deduct' <| K_intro FiniteContext.id verum) and₁
  | _ :: _ :: _ => EKK_of_E_of_E E_id EConj₂Conj

lemma CConj_iff_CConj₂ : 𝓢 ⊢ Γ.conj 🡒 φ ↔ 𝓢 ⊢ ⋀Γ 🡒 φ := C_iff_C_of_iff_left <| E_symm EConj₂Conj

open scoped Classical in
/-- Note: It may be easier to handle define `List.conj` based on `List.conj' (?)` -/
lemma right_Conj'_intro (φ : F) (l : List ι) (ψ : ι → F) (b : ∀ i ∈ l, 𝓢 ⊢ φ 🡒 ψ i) :
    𝓢 ⊢ φ 🡒 l.conj' ψ :=
  right_Conj₂_intro φ (l.map ψ) fun χ h ↦
    let ⟨i, hi, e⟩ := l.chooseX (fun i ↦ ψ i = χ) (by simpa using h)
    e ▸ (b i hi)

open scoped Classical in
lemma left_Conj'_intro {l : List ι} {i : ι} (h : i ∈ l) (φ : ι → F) :
    𝓢 ⊢ l.conj' φ 🡒 φ i :=
  left_Conj₂_intro (by simp only [mem_map]; use i)

lemma right_Fconj_intro (φ : F) (s : Finset F) (b : (ψ : F) → ψ ∈ s → 𝓢 ⊢ φ 🡒 ψ) : 𝓢 ⊢ φ 🡒 s.conj :=
  right_Conj₂_intro φ s.toList fun ψ hψ ↦ b ψ (by simpa using hψ)

lemma left_Fconj_intro [DecidableEq F] {s : Finset F} (h : φ ∈ s) :
    𝓢 ⊢ s.conj 🡒 φ := left_Conj₂_intro <| by simp [h]

open scoped Classical in
lemma right_Fconj'_intro (φ : F) (s : Finset ι) (ψ : ι → F) (b : ∀ i ∈ s, 𝓢 ⊢ φ 🡒 ψ i) :
    𝓢 ⊢ φ 🡒 (Finset.conj' s fun i ↦ ψ i):= right_Conj'_intro φ s.toList ψ (by simpa)

open scoped Classical in
lemma left_Fconj'_intro {s : Finset ι} (φ : ι → F) {i} (hi : i ∈ s) : 𝓢 ⊢ ((Finset.conj' s fun i ↦ φ i)) 🡒 φ i :=
  left_Conj'_intro (by simpa) φ

open scoped Classical in
lemma right_Uconj_intro [Fintype ι] (φ : F) (ψ : ι → F) (b : (i : ι) → 𝓢 ⊢ φ 🡒 ψ i) :
    𝓢 ⊢ φ 🡒 (Finset.uconj fun i ↦ ψ i):= right_Fconj'_intro φ Finset.univ ψ (by simpa using b)

open scoped Classical in
lemma left_Uconj_intro [Fintype ι] (φ : ι → F) (i) :
    𝓢 ⊢ ((Finset.uconj fun i ↦ φ i)) 🡒 φ i := left_Fconj'_intro _ <| by simp

open scoped Classical in
lemma Conj₂_iff_forall_provable {Γ : List F} : (𝓢 ⊢ ⋀Γ) ↔ (∀ φ ∈ Γ, 𝓢 ⊢ φ) := by
  induction Γ using List.induction_with_singleton with
  | hnil => simp;
  | hsingle => simp;
  | hcons φ Γ hΓ ih =>
    simp_all only [ne_eq, not_false_eq_true, conj₂_cons_nonempty, mem_cons, forall_eq_or_imp];
    constructor;
    · intro h;
      constructor;
      · exact K_left h;
      · exact ih.mp (K_right h);
    · rintro ⟨h₁, h₂⟩;
      exact K_intro h₁ (ih.mpr h₂);

open scoped Classical in
lemma CConj₂Conj₂_of_subset (h : ∀ φ, φ ∈ Γ → φ ∈ Δ) : 𝓢 ⊢ ⋀Δ 🡒 ⋀Γ := by
  induction Γ using List.induction_with_singleton with
  | hnil => simp;
  | hsingle =>
    simp_all only [mem_cons, not_mem_nil, or_false, forall_eq, conj₂_singleton]
    exact left_Conj₂_intro h;
  | hcons φ Γ hne ih =>
    simp_all only [ne_eq, mem_cons, or_true, implies_true, forall_const, forall_eq_or_imp,
      not_false_eq_true, conj₂_cons_nonempty];
    exact right_K_intro (left_Conj₂_intro h.1) ih;

open scoped Classical in
lemma CConj₂Conj₂_of_provable (h : ∀ φ, φ ∈ Γ → Δ ⊢[𝓢] φ) : 𝓢 ⊢ ⋀Δ 🡒 ⋀Γ :=
  by induction Γ using List.induction_with_singleton with
  | hnil => exact C_of_conseq verum;
  | hsingle =>
    simp_all only [mem_cons, not_mem_nil, or_false, forall_eq, conj₂_singleton]
    exact provable_iff.mp h;
  | hcons φ Γ hne ih =>
    simp_all only [ne_eq, mem_cons, or_true, implies_true, forall_const, forall_eq_or_imp,
      not_false_eq_true, conj₂_cons_nonempty];
    exact right_K_intro (provable_iff.mp h.1) ih;

open scoped Classical in
lemma CConj₂_of_forall_provable (h : ∀ φ, φ ∈ Γ → Δ ⊢[𝓢] φ) :
    Δ ⊢[𝓢] ⋀Γ := provable_iff.mpr <| CConj₂Conj₂_of_provable h

open scoped Classical in
lemma CConj₂_of_unique (he : ∀ g ∈ Γ, g = φ) : 𝓢 ⊢ φ 🡒 ⋀Γ := by
  induction Γ using List.induction_with_singleton with
  | hcons χ Γ h ih =>
    simp_all only [ne_eq, mem_cons, true_or, or_true, implies_true, forall_const, forall_eq_or_imp,
      not_false_eq_true, conj₂_cons_nonempty];
    have ⟨he₁, he₂⟩ := he; subst he₁;
    exact right_K_intro C_id ih;
  | _ => simp_all;

open scoped Classical in
lemma C_of_CConj₂_of_unique (he : ∀ g ∈ Γ, g = φ) (hd : 𝓢 ⊢ ⋀Γ 🡒 ψ) :
    𝓢 ⊢ φ 🡒 ψ := C_trans (CConj₂_of_unique he) hd

open scoped Classical in
lemma CConj₂_iff_CKConj₂ : 𝓢 ⊢ ⋀(φ :: Γ) 🡒 ψ ↔ 𝓢 ⊢ φ ⋏ ⋀Γ 🡒 ψ := by
  induction Γ with
  | nil =>
    simp only [conj₂_singleton, conj₂_nil, CK_iff_CC];
    constructor;
    · intro h; apply C_swap; exact C_of_conseq h;
    · intro h; exact C_swap h ⨀ verum;
  | cons ψ ih => simp;

open scoped Classical in
@[simp] lemma CConj₂AppendKConj₂Conj₂ : 𝓢 ⊢ ⋀(Γ ++ Δ) 🡒 ⋀Γ ⋏ ⋀Δ := by
  apply FiniteContext.deduct';
  have : [⋀(Γ ++ Δ)] ⊢[𝓢] ⋀(Γ ++ Δ) := id;
  have d := Conj₂_iff_forall_provable.mp this;
  apply K_intro;
  · apply Conj₂_iff_forall_provable.mpr;
    intro φ hp;
    exact d φ (by simp only [mem_append]; left; exact hp);
  · apply Conj₂_iff_forall_provable.mpr;
    intro φ hp;
    exact d φ (by simp only [mem_append]; right; exact hp);

@[simp]
lemma CKConj₂RemoveConj₂ [DecidableEq F] : 𝓢 ⊢ ⋀(Γ.remove φ) ⋏ φ 🡒 ⋀Γ := by
  apply deduct';
  apply Conj₂_iff_forall_provable.mpr;
  intro ψ hq;
  by_cases e : ψ = φ;
  · subst e; exact K_right id;
  · exact Conj₂_iff_forall_provable.mp (K_left id) ψ (by apply List.mem_remove_iff.mpr; simp_all);

lemma CKConj₂Remove_of_CConj₂ [DecidableEq F] (b : 𝓢 ⊢ ⋀Γ 🡒 ψ) :
    𝓢 ⊢ ⋀(Γ.remove φ) ⋏ φ 🡒 ψ := C_trans CKConj₂RemoveConj₂ b

open scoped Classical in
lemma Conj₂Append_iff_KConj₂Conj₂ : 𝓢 ⊢ ⋀(Γ ++ Δ) ↔ 𝓢 ⊢ ⋀Γ ⋏ ⋀Δ := by
  constructor;
  · intro h;
    replace h := Conj₂_iff_forall_provable.mp h;
    apply K_intro;
    · apply Conj₂_iff_forall_provable.mpr;
      intro φ hp; exact h φ (by simp only [List.mem_append]; left; simpa);
    · apply Conj₂_iff_forall_provable.mpr;
      intro φ hp; exact h φ (by simp only [List.mem_append]; right; simpa);
  · intro h;
    apply Conj₂_iff_forall_provable.mpr;
    simp only [List.mem_append];
    rintro φ (hp₁ | hp₂);
    · exact (Conj₂_iff_forall_provable.mp <| K_left h) φ hp₁;
    · exact (Conj₂_iff_forall_provable.mp <| K_right h) φ hp₂;

open scoped Classical in
@[simp] lemma EConj₂AppendKConj₂Conj₂ : 𝓢 ⊢ ⋀(Γ ++ Δ) 🡘 ⋀Γ ⋏ ⋀Δ := by
  apply E_intro;
  · apply deduct'; apply Conj₂Append_iff_KConj₂Conj₂.mp; exact id;
  · apply deduct'; apply Conj₂Append_iff_KConj₂Conj₂.mpr; exact id;

open scoped Classical in
lemma CConj₂Append_iff_CKConj₂Conj₂ : 𝓢 ⊢ ⋀(Γ ++ Δ) 🡒 φ ↔ 𝓢 ⊢ (⋀Γ ⋏ ⋀Δ) 🡒 φ := by
  constructor;
  · intro h; exact C_trans (K_right EConj₂AppendKConj₂Conj₂) h;
  · intro h; exact C_trans (K_left EConj₂AppendKConj₂Conj₂) h;

open scoped Classical in
@[simp] lemma CConj₂FConj {Γ : Finset F} : 𝓢 ⊢ ⋀Γ.toList 🡒 Γ.conj := by
  apply CConj₂Conj₂_of_provable;
  apply FiniteContext.by_axm;

@[simp] lemma CConj₂FConj_list [DecidableEq F] {Γ : List F} : 𝓢 ⊢ ⋀Γ 🡒 Γ.toFinset.conj := by
  apply C_trans ?_ CConj₂FConj;
  apply CConj₂Conj₂_of_subset;
  simp;

open scoped Classical in
@[simp] lemma CFConjConj₂ {Γ : Finset F} : 𝓢 ⊢ Γ.conj 🡒 ⋀Γ.toList := by
  apply right_Conj₂_intro;
  intro φ hφ;
  apply left_Fconj_intro;
  simpa using hφ;

@[simp] lemma CFConjConj₂_list [DecidableEq F] {Γ : List F} : 𝓢 ⊢ Γ.toFinset.conj 🡒 ⋀Γ := by
  apply C_trans <| CFConjConj₂;
  apply CConj₂Conj₂_of_subset;
  simp;

open scoped Classical in
lemma FConj_DT {Γ : Finset F} : 𝓢 ⊢ Γ.conj 🡒 φ ↔ Γ *⊢[𝓢] φ := by
  constructor;
  · intro h;
    apply Context.provable_iff.mpr;
    use Γ.toList;
    constructor;
    · simp;
    · apply FiniteContext.provable_iff.mpr;
      exact C_trans (by simp) h;
  · intro h;
    obtain ⟨Δ, hΔ₁, hΔ₂⟩ := Context.provable_iff.mp h;
    replace hΔ₂ : 𝓢 ⊢ ⋀Γ.toList 🡒 φ :=
      C_trans (CConj₂Conj₂_of_subset (by simpa)) <| FiniteContext.provable_iff.mp hΔ₂
    exact C_trans (by simp) hΔ₂;

lemma FConj_iff_forall_provable [DecidableEq F] {Γ : Finset F} :
    (𝓢 ⊢ Γ.conj) ↔ (∀ φ ∈ Γ, 𝓢 ⊢ φ) := by
  apply Iff.trans Conj₂_iff_forall_provable;
  constructor <;> simp_all;

open scoped Classical in
lemma FConj_of_FConj_of_subset {Γ Δ : Finset F} (h : Δ ⊆ Γ) (hΓ : 𝓢 ⊢ Γ.conj) : 𝓢 ⊢ Δ.conj := by
  rw [FConj_iff_forall_provable] at hΓ ⊢;
  intro φ hφ;
  apply hΓ;
  apply h hφ;

open scoped Classical in
lemma CFConjFConj_of_subset {Γ Δ : Finset F} (h : Δ ⊆ Γ) : 𝓢 ⊢ Γ.conj 🡒 Δ.conj := by
  apply FConj_DT.mpr;
  apply FConj_of_FConj_of_subset h;
  apply FConj_DT.mp;
  simp;

@[simp] lemma CFconjUnionKFconj [DecidableEq F] {Γ Δ : Finset F} :
    𝓢 ⊢ (Γ ∪ Δ).conj 🡒 Γ.conj ⋏ Δ.conj := by
  apply FConj_DT.mpr;
  apply K_intro <;>
  · apply FConj_DT.mp;
    apply CFConjFConj_of_subset;
    simp;

@[simp] lemma CinsertFConjKFConj [DecidableEq F] {Γ : Finset F} :
    𝓢 ⊢ (insert φ Γ).conj 🡒 φ ⋏ Γ.conj := by
  suffices 𝓢 ⊢ ({φ} ∪ Γ).conj 🡒 (Finset.conj {φ}) ⋏ Γ.conj by simpa using this;
  apply CFconjUnionKFconj;

@[simp] lemma CKFconjFconjUnion [DecidableEq F] {Γ Δ : Finset F} :
    𝓢 ⊢ Γ.conj ⋏ Δ.conj 🡒 (Γ ∪ Δ).conj := by
  apply right_Fconj_intro;
  simp only [Finset.mem_union];
  rintro φ (hφ | hφ);
  · apply left_K_intro_left
    apply left_Fconj_intro hφ;
  · apply left_K_intro_right;
    apply left_Fconj_intro hφ;

@[simp]
lemma CKFConjinsertFConj [DecidableEq F] {Γ : Finset F} : 𝓢 ⊢ φ ⋏ Γ.conj 🡒 (insert φ Γ).conj := by
  suffices 𝓢 ⊢ (Finset.conj {φ}) ⋏ Γ.conj 🡒 ({φ} ∪ Γ).conj by simpa using this;
  apply CKFconjFconjUnion;

lemma FConj_DT' [DecidableEq F] {Γ Δ : Finset F} : Γ *⊢[𝓢] Δ.conj 🡒 φ ↔ ↑(Γ ∪ Δ) *⊢[𝓢] φ := by
  constructor;
  · intro h; exact FConj_DT.mp <| C_trans CFconjUnionKFconj <| CK_iff_CC.mpr <| FConj_DT.mpr h;
  · intro h; exact FConj_DT.mp <| CK_iff_CC.mp <| C_trans CKFconjFconjUnion <| FConj_DT.mpr h;

lemma CFconjFconj_of_provable [DecidableEq F] {Γ Δ : Finset _} (h : ∀ φ, φ ∈ Γ → Δ *⊢[𝓢] φ) :
    𝓢 ⊢ Δ.conj 🡒 Γ.conj := by
  have : 𝓢 ⊢ ⋀(Δ.toList) 🡒 ⋀(Γ.toList) := CConj₂Conj₂_of_provable <| by
    intro φ hφ;
    apply Context.iff_provable_context_provable_finiteContext_toList.mp
    apply h φ;
    simpa using hφ;
  refine C_replace ?_ ?_ this;
  · simp;
  · simp;

end Conjunction

section disjunction

variable {ι : Type*}

open scoped Classical in
theorem right_Disj_intro (Γ : List F) (h : φ ∈ Γ) : 𝓢 ⊢ φ 🡒 Γ.disj :=
  match Γ with
  |     [] => by simp at h
  | ψ :: Γ =>
    if e : φ = ψ then cast (or₁ : 𝓢 ⊢ φ 🡒 φ ⋎ Γ.disj) (by simp [e])
    else
      have : φ ∈ Γ := by simpa [e] using h
      C_trans (right_Disj_intro Γ this) or₂

open scoped Classical in
theorem right_Disj_intro' (Γ : List F) (h : φ ∈ Γ) (hψ : 𝓢 ⊢ ψ 🡒 φ) : 𝓢 ⊢ ψ 🡒 Γ.disj :=
  C_trans hψ (right_Disj_intro Γ h)

open scoped Classical in
theorem right_Disj₂_intro (Γ : List F) (h : φ ∈ Γ) : 𝓢 ⊢ φ 🡒 ⋁Γ :=
  match Γ with
  |     [] => by simp at h
  |    [ψ] => (show ⋁[ψ] = φ by simp_all) ▸ C_id
  | ψ :: χ :: Γ =>
    if e : φ = ψ then cast (or₁ : 𝓢 ⊢ φ 🡒 φ ⋎ ⋁(χ :: Γ)) (by simp [e])
    else
      have : φ ∈ χ :: Γ := by simpa [e] using h
      C_trans (right_Disj₂_intro _ this) or₂

open scoped Classical in
lemma right_Disj'_intro (φ : ι → F) (l : List ι) {i : ι} (h : i ∈ l) :
    𝓢 ⊢ φ i 🡒 l.disj' φ :=
  right_Disj₂_intro (l.map φ) (by simpa using ⟨i, h, rfl⟩)

lemma right_Fdisj_intro [DecidableEq F] (s : Finset F) (h : φ ∈ s) :
    𝓢 ⊢ φ 🡒 s.disj := right_Disj₂_intro _ (by simp [h])

open scoped Classical in
lemma right_Fdisj'_intro (s : Finset ι) (φ : ι → F) {i} (hi : i ∈ s) : 𝓢 ⊢ φ i 🡒 (Finset.disj' s fun j ↦ φ j):=
  right_Disj'_intro _ _ (by simp [hi])

open scoped Classical in
lemma right_Udisj_intro [Fintype ι] (φ : ι → F) {i : ι} : 𝓢 ⊢ φ i 🡒 (Finset.udisj fun j ↦ φ j):=
  right_Fdisj'_intro _ _ (by simp)

end disjunction

section

variable {Γ Δ : Finset F}

lemma CFConjFDisj_of_K_intro [DecidableEq F] (hp : φ ∈ Γ) (hpq : ψ ∈ Γ) (hψ : φ ⋏ ψ ∈ Δ) :
    𝓢 ⊢ Γ.conj 🡒 Δ.disj := by
  apply C_trans (ψ := Finset.disj {φ ⋏ ψ});
  · apply C_trans (ψ := Finset.conj {φ, ψ}) ?_;
    · apply FConj_DT.mpr;
      simp only [Finset.coe_insert, Finset.coe_singleton, Finset.disj_singleton];
      apply K_intro <;> exact Context.by_axm <| by simp;
    · apply CFConjFConj_of_subset;
      apply Finset.doubleton_subset.mpr;
      tauto;
  · simp only [Finset.disj_singleton];
    apply right_Fdisj_intro _ hψ;

lemma CFConjFDisj_of_innerMDP [DecidableEq F] (hp : φ ∈ Γ) (hpq : φ 🡒 ψ ∈ Γ) (hψ : ψ ∈ Δ) :
    𝓢 ⊢ Γ.conj 🡒 Δ.disj := by
  apply C_trans (ψ := Finset.disj {ψ});
  · apply C_trans (ψ := Finset.conj {φ, φ 🡒 ψ}) ?_;
    · apply FConj_DT.mpr;
      have h₁ : ({φ, φ 🡒 ψ}) *⊢[𝓢] φ 🡒 ψ := Context.by_axm <| by simp;
      have h₂ : ({φ, φ 🡒 ψ}) *⊢[𝓢] φ := Context.by_axm <| by simp;
      simpa using h₁ ⨀ h₂;
    · apply CFConjFConj_of_subset;
      apply Finset.doubleton_subset.mpr;
      tauto;
  · simp only [Finset.disj_singleton];
    apply right_Fdisj_intro _ hψ;

lemma iff_FiniteContext_Context [DecidableEq F] {Γ : List F} : Γ ⊢[𝓢] φ ↔ ↑Γ.toFinset *⊢[𝓢] φ := by
  constructor;
  · intro h;
    replace h := FiniteContext.provable_iff.mp h;
    apply FConj_DT.mp;
    exact C_trans (by simp) h;
  · intro h;
    replace h := FConj_DT.mpr h;
    apply FiniteContext.provable_iff.mpr;
    exact C_trans (by simp) h;

open scoped Classical in
lemma FConj'_iff_forall_provable {α : Type*} {s : Finset α} {ι : α → F} :
    (𝓢 ⊢ (Finset.conj' s fun i ↦ ι i)) ↔ (∀ i ∈ s, 𝓢 ⊢ ι i) := by
  have : 𝓢 ⊢ ⋀(s.toList.map ι) ↔ ∀ i ∈ s, 𝓢 ⊢ ι i := by
    simpa using Conj₂_iff_forall_provable (Γ := s.toList.map ι);
  apply Iff.trans ?_ this;
  simp [Finset.conj', List.conj'];

end

namespace Context

open scoped Classical in
lemma provable_iff_finset {Γ : Set F} {φ : F} : Γ *⊢[𝓢] φ ↔ ∃ Δ :
    Finset F, (↑Δ ⊆ Γ) ∧ Δ *⊢[𝓢] φ := by
  apply Iff.trans Context.provable_iff;
  constructor;
  · rintro ⟨Δ, hΔ₁, hΔ₂⟩;
    use Δ.toFinset;
    constructor;
    · simpa;
    · apply provable_iff.mpr
      use Δ;
      constructor <;> simp_all;
  · rintro ⟨Δ, hΔ₁, hΔ₂⟩;
    use Δ.toList;
    constructor;
    · simpa;
    · apply FiniteContext.provable_iff.mpr;
      refine C_trans ?_ (FConj_DT.mpr hΔ₂);
      simp;

open scoped Classical in
lemma bot_of_mem_neg {Γ : Set F} (h₁ : φ ∈ Γ) (h₂ : ∼φ ∈ Γ) : Γ *⊢[𝓢] ⊥ := by
  replace h₁ : Γ *⊢[𝓢] φ := by_axm h₁;
  replace h₂ : Γ *⊢[𝓢] φ 🡒 ⊥ := N_iff_CO.mp <| by_axm h₂;
  exact h₂ ⨀ h₁;

end Context

end

end FFL.Entailment

end
end

section
/-! unit: Foundation.Propositional.Entailment.Int (from Vendor/Foundation/Propositional/Entailment/Int.lean) -/

section

namespace FFL.Axioms

variable {F : Type*} [LogicalConnective F] [LogicalNeutral F]
variable (φ ψ χ : F)

protected abbrev EFQ := ⊥ 🡒 φ

end FFL.Axioms

namespace FFL.Entailment

variable {S F : Type*} [LogicalConnective F] [LogicalNeutral F] [Entailment S F]
variable {𝓢 : S} {φ ψ χ : F}

class HasAxiomEFQ (𝓢 : S) where
  efq {φ : F} : 𝓢 ⊢ Axioms.EFQ φ
export HasAxiomEFQ (efq)

attribute [simp] efq

@[grind ⇒] lemma of_O [ModusPonens 𝓢] [Entailment.HasAxiomEFQ 𝓢] (b : 𝓢 ⊢ ⊥) : 𝓢 ⊢ φ := efq ⨀ b

lemma unprovable_bot [ModusPonens 𝓢] [HasAxiomEFQ 𝓢] [Consistent 𝓢] : 𝓢 ⊬ ⊥ := fun h ↦
  have ⟨_, hφ⟩ := Consistent.exists_unprovable ‹_›; hφ (of_O h)

instance [(𝓢 : S) → ModusPonens 𝓢] [(𝓢 : S) → HasAxiomEFQ 𝓢] : DeductiveExplosion S :=
  ⟨fun b _ ↦ efq ⨀ b⟩

section

variable [Entailment.Minimal 𝓢]

namespace FiniteContext

instance [Entailment.HasAxiomEFQ 𝓢] (Γ : FiniteContext F 𝓢) : HasAxiomEFQ Γ := ⟨of efq⟩

instance [Entailment.HasAxiomEFQ 𝓢] : DeductiveExplosion (FiniteContext F 𝓢) := inferInstance

end FiniteContext

namespace Context

instance [Entailment.HasAxiomEFQ 𝓢] (Γ : Context F 𝓢) : HasAxiomEFQ Γ := ⟨of efq⟩

instance [Entailment.HasAxiomEFQ 𝓢] : DeductiveExplosion (FiniteContext F 𝓢) := inferInstance

end Context

end

end FFL.Entailment

namespace FFL.Entailment

variable {F : Type*} [LogicalConnective F] [LogicalNeutral F] [DecidableEq F]
         {S : Type*} [Entailment S F]
         {𝓢 : S}
         {φ φ₁ φ₂ ψ ψ₁ ψ₂ χ ξ : F}
         {Γ Δ : List F}

protected class Int (𝓢 : S) extends Entailment.Minimal 𝓢, Entailment.HasAxiomEFQ 𝓢

variable [Entailment.Int 𝓢]

namespace FiniteContext
instance (Γ : FiniteContext F 𝓢) : Entailment.Int Γ where
end FiniteContext

namespace Context
instance (Γ : Context F 𝓢) : Entailment.Int Γ where
end Context

open NegationEquiv
open FiniteContext
open List

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma efq_of_mem_either (h₁ : φ ∈ Γ) (h₂ : ∼φ ∈ Γ) : Γ ⊢[𝓢] ψ :=
  of_O <| bot_of_mem_either h₁ h₂

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CNC : 𝓢 ⊢ ∼φ 🡒 φ 🡒 ψ := by
  apply deduct';
  apply deduct;
  apply efq_of_mem_either (φ := φ) (by simp) (by simp);

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CCN : 𝓢 ⊢ φ 🡒 ∼φ 🡒 ψ := by
  apply deduct';
  apply deduct;
  apply efq_of_mem_either (φ := φ) (by simp) (by simp);

omit [DecidableEq F] in
open scoped Classical in
lemma C_of_N (h : 𝓢 ⊢ ∼φ) : 𝓢 ⊢ φ 🡒 ψ := by
  apply provable_iff_provable.mpr;
  apply deduct_iff.mpr;
  have dnp : [φ] ⊢[𝓢] φ 🡒 ⊥ := of' <| N_iff_CO.mp h;
  exact of_O (dnp ⨀ FiniteContext.id);

omit [DecidableEq F] in
lemma CN_of_ (h : 𝓢 ⊢ φ) : 𝓢 ⊢ ∼φ 🡒 ψ := CCN ⨀ h

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CANC : 𝓢 ⊢ (∼φ ⋎ ψ) 🡒 (φ 🡒 ψ) := left_A_intro (by
    apply emptyPrf;
    apply deduct;
    apply deduct;
    exact efq_of_mem_either (φ := φ) (by simp) (by simp)
  ) implyK

omit [DecidableEq F] in
open scoped Classical in
lemma C_of_AN (b : 𝓢 ⊢ ∼φ ⋎ ψ) : 𝓢 ⊢ φ 🡒 ψ := CANC ⨀ b

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CCNNNNNNC : 𝓢 ⊢ (∼∼φ 🡒 ∼∼ψ) 🡒 ∼∼(φ 🡒 ψ) := by
  apply deduct';
  apply N_of_CO;
  exact C_trans
    (by
      apply deductInv;
      apply CC_of_CK;
      apply deduct;
      have d₁ : [(∼∼φ 🡒 ∼∼ψ) ⋏ ∼(φ 🡒 ψ)] ⊢[𝓢] ∼∼φ 🡒 ∼∼ψ :=
        K_left (ψ := ∼(φ 🡒 ψ)) <| FiniteContext.id;
      have d₂ : [(∼∼φ 🡒 ∼∼ψ) ⋏ ∼(φ 🡒 ψ)] ⊢[𝓢] ∼∼φ ⋏ ∼ψ :=
        KNN_of_NA <| (contra CANC) ⨀ (K_right (φ := (∼∼φ 🡒 ∼∼ψ)) <| FiniteContext.id)
      exact K_intro (K_right d₂) (d₁ ⨀ (K_left d₂))
    )
    (CKNO (φ := ∼ψ));

omit [DecidableEq F] in
open scoped Classical in
lemma NNC_of_CNNNN (b : 𝓢 ⊢ ∼∼φ 🡒 ∼∼ψ) : 𝓢 ⊢ ∼∼(φ 🡒 ψ) := CCNNNNNNC ⨀ b

section Conjunction

end Conjunction

section disjunction

variable {ι : Type*}

omit [DecidableEq F] in
theorem left_Disj_intro (Γ : List F) (b : (ψ : F) → ψ ∈ Γ → 𝓢 ⊢ ψ 🡒 φ) : 𝓢 ⊢ Γ.disj 🡒 φ :=
  match Γ with
  |     [] => efq
  | ψ :: Γ => left_A_intro (b ψ (by simp)) <| left_Disj_intro Γ fun ψ h ↦ b ψ (by simp [h])

omit [DecidableEq F] in
lemma left_Disj₂_intro (Γ : List F) (b : (ψ : F) → ψ ∈ Γ → 𝓢 ⊢ ψ 🡒 φ) : 𝓢 ⊢ ⋁Γ 🡒 φ :=
  match Γ with
  |     [] => efq
  |    [ψ] => b _ (by simp)
  | ψ :: χ :: Γ => left_A_intro (b ψ (by simp)) <| left_Disj₂_intro _ fun ψ h ↦ b ψ (by simp [h])

omit [DecidableEq F] in
open scoped Classical in
lemma left_Disj'_intro (l : List ι) (ψ : ι → F) (b : ∀ i ∈ l, 𝓢 ⊢ ψ i 🡒 φ) : 𝓢 ⊢ l.disj' ψ 🡒 φ :=
  left_Disj₂_intro _ fun χ h ↦
    let ⟨i, hi, e⟩ := l.chooseX (ψ · = χ) (by simpa using h);
    haveI := b i hi;
    e ▸ this

lemma left_Fdisj_intro (s : Finset F) (b : (ψ : F) → ψ ∈ s → 𝓢 ⊢ ψ 🡒 φ) : 𝓢 ⊢ s.disj 🡒 φ :=
  left_Disj₂_intro _ fun ψ h ↦ b ψ (by simpa using h)

omit [DecidableEq F] in
open scoped Classical in
lemma left_Fdisj'_intro (s : Finset ι) (ψ : ι → F) (b : ∀ i ∈ s, 𝓢 ⊢ ψ i 🡒 φ) :
    𝓢 ⊢ ((Finset.disj' s fun i ↦ ψ i)) 🡒 φ :=
  left_Disj'_intro _ _ (by simpa)

omit [DecidableEq F] in
open scoped Classical in
lemma left_Udisj_intro [Fintype ι] (ψ : ι → F) (b : (i : ι) → 𝓢 ⊢ ψ i 🡒 φ) :
    𝓢 ⊢ ((Finset.udisj fun i ↦ ψ i)) 🡒 φ :=
  left_Fdisj'_intro _ _ (by simpa)

omit [DecidableEq F] in
lemma EDisj₂AppendADisj₂Disj₂ : 𝓢 ⊢ ⋁(Γ ++ Δ) 🡘 ⋁Γ ⋎ ⋁Δ := by
  induction Γ using List.induction_with_singleton generalizing Δ <;>
    induction Δ using List.induction_with_singleton;
  case hnil.hnil =>
    apply E_intro;
    · simp;
    · exact left_A_intro efq efq;
  case hnil.hsingle =>
    apply E_intro;
    · simp;
    · exact left_A_intro efq C_id;
  case hsingle.hnil =>
    apply E_intro;
    · simp;
    · exact left_A_intro C_id efq;
  case hcons.hnil =>
    simp_all only [append_nil, disj₂_nil];
    apply E_intro;
    · simp;
    · exact left_A_intro C_id efq;
  case hnil.hcons =>
    apply E_intro;
    · simp;
    · exact left_A_intro efq C_id;
  case hsingle.hsingle => simp_all;
  case hsingle.hcons => simp_all;
  case hcons.hsingle φ ps hps ihp ψ =>
    simp_all only [cons_append, ne_eq, append_eq_nil_iff, cons_ne_self, and_false,
      not_false_eq_true, disj₂_cons_nonempty, disj₂_singleton];
    apply E_trans (by
      apply EAA_of_E_right;
      simpa using @ihp [ψ];
    ) EAAAA;
  case hcons.hcons φ ps hps ihp ψ qs hqs ihq =>
    simp_all only [cons_append, ne_eq, append_eq_nil_iff, reduceCtorEq, and_false,
      not_false_eq_true, disj₂_cons_nonempty];
    exact E_trans (by
      apply EAA_of_E_right;
      exact E_trans (@ihp (ψ :: qs)) (by
        apply EAA_of_E_right;
        simp_all;
      )
    ) EAAAA;

omit [DecidableEq F] in
lemma Disj₂Append_iff_ADisj₂Disj₂ : 𝓢 ⊢ ⋁(Γ ++ Δ) ↔ 𝓢 ⊢ ⋁Γ ⋎ ⋁Δ := by
  constructor;
  · intro h; exact (K_left EDisj₂AppendADisj₂Disj₂) ⨀ h;
  · intro h; exact (K_right EDisj₂AppendADisj₂Disj₂) ⨀ h;

omit [DecidableEq F] in
lemma CDisj₂_iff_CADisj₂ : 𝓢 ⊢ φ 🡒 ⋁(ψ :: Γ) ↔ 𝓢 ⊢ φ 🡒 ψ ⋎ ⋁Γ := by
  induction Γ with
  | nil =>
    simp only [disj₂_singleton, disj₂_nil];
    constructor;
    · intro h; exact C_trans h or₁;
    · intro h; exact C_trans h <| left_A_intro C_id efq;
  | cons ψ ih => simp;

@[simp]
lemma CDisj₂ADisj₂Remove : 𝓢 ⊢ ⋁Γ 🡒 φ ⋎ ⋁(Γ.remove φ) := by
  induction Γ using List.induction_with_singleton with
  | hnil => simp;
  | hsingle ψ =>
    simp only [disj₂_singleton];
    by_cases h: ψ = φ;
    · subst_vars; simp;
    · simp [(List.remove_singleton_of_ne h)];
  | hcons ψ Γ h ih =>
    simp_all only [ne_eq, not_false_eq_true, disj₂_cons_nonempty];
    by_cases hpq : ψ = φ;
    · simp_all only [List.remove_cons_self]; exact left_A_intro or₁ ih;
    · simp_all only [(List.remove_cons_of_ne Γ hpq)];
      by_cases hqΓ : Γ.remove φ = [];
      · simp_all only [disj₂_nil, disj₂_singleton];
        exact left_A_intro or₂ (C_trans ih <| CAA_of_C_right efq);
      · simp_all only [ne_eq, not_false_eq_true, disj₂_cons_nonempty];
        exact left_A_intro (C_trans or₁ or₂) (C_trans ih (CAA_of_C_right or₂));

omit [DecidableEq F] in
lemma left_Disj₂_intro' (hd : ∀ ψ ∈ Γ, ψ = φ) : 𝓢 ⊢ ⋁Γ 🡒 φ := by
  induction Γ using List.induction_with_singleton with
  | hcons ψ Δ hΔ ih =>
    simp_all only [ne_eq, mem_cons, true_or, or_true, implies_true, forall_const, forall_eq_or_imp,
      not_false_eq_true, disj₂_cons_nonempty];
    have ⟨hd₁, hd₂⟩ := hd; subst hd₁;
    apply provable_iff_provable.mpr;
    apply deduct_iff.mpr;
    exact of_C_of_C_of_A (by simp)
      (FiniteContext.weakening (by simp) <| provable_iff_provable.mp <| ih) id
  | _ => simp_all;

omit [DecidableEq F] in
lemma of_Disj₂_of_mem_eq (hd : ∀ ψ ∈ Γ, ψ = φ) (h : 𝓢 ⊢ ⋁Γ) : 𝓢 ⊢ φ := (left_Disj₂_intro' hd) ⨀ h

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CDisj₂FDisj {Γ : Finset F} : 𝓢 ⊢ ⋁Γ.toList 🡒 Γ.disj := by
  apply left_Disj₂_intro;
  intro ψ hψ;
  apply right_Fdisj_intro;
  simpa using hψ;

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CFDisjDisj₂ {Γ : Finset F} : 𝓢 ⊢ Γ.disj 🡒 ⋁Γ.toList := by
  apply left_Fdisj_intro;
  intro ψ hψ;
  apply right_Disj₂_intro;
  simpa;

omit [DecidableEq F] in
lemma CDisj₂Disj₂_of_subset {Γ Δ : List F} (h : ∀ φ ∈ Γ, φ ∈ Δ) : 𝓢 ⊢ ⋁Γ 🡒 ⋁Δ := by
  match Δ with
  | [] =>
    have : Γ = [] := List.iff_nil_forall.mpr h;
    subst this;
    simp;
  | [φ] =>
    apply left_Disj₂_intro;
    intro ψ hψ;
    have := h ψ hψ;
    simp_all;
  | φ :: Δ =>
    apply left_Disj₂_intro;
    intro ψ hψ;
    apply right_Disj₂_intro;
    apply h;
    exact hψ;

omit [DecidableEq F] in
lemma CFDisjFDisj_of_subset {Γ Δ : Finset F} (h : Γ ⊆ Δ) : 𝓢 ⊢ Γ.disj 🡒 Δ.disj := by
  refine C_trans (C_trans ?_ (CDisj₂Disj₂_of_subset (Γ := Γ.toList) (Δ := Δ.toList) (by simpa)))
    ?_ <;> simp;

lemma EDisj₂FDisj {Γ : List F} : 𝓢 ⊢ ⋁Γ 🡘 Γ.toFinset.disj := by
  match Γ with
  | [] => simp;
  | φ :: Γ =>
    apply E_intro;
    · apply left_Disj₂_intro;
      simp only [List.mem_cons, List.toFinset_cons, forall_eq_or_imp];
      constructor;
      · apply right_Fdisj_intro;
        simp_all;
      · intro ψ hψ;
        apply right_Fdisj_intro;
        simp_all;
    · apply left_Fdisj_intro;
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, forall_eq_or_imp];
      constructor;
      · apply right_Disj₂_intro;
        tauto;
      · intro ψ hψ;
        apply right_Disj₂_intro;
        tauto;

lemma EDisj₂FDisj_doubleton : 𝓢 ⊢ ⋁[φ, ψ] 🡘 Finset.disj {φ, ψ} := by
  convert EDisj₂FDisj (𝓢 := 𝓢) (Γ := [φ, ψ]);
  simp;

lemma EConj₂FConj_doubleton : 𝓢 ⊢ ⋁[φ, ψ] ↔ 𝓢 ⊢ Finset.disj {φ, ψ} := by
  constructor;
  · intro h; exact (C_of_E_mp <| EDisj₂FDisj_doubleton) ⨀ h;
  · intro h; exact (C_of_E_mpr <| EDisj₂FDisj_doubleton) ⨀ h;

@[simp]
lemma CAFDisjinsertFDisj {Γ : Finset F} : 𝓢 ⊢ φ ⋎ Γ.disj 🡒 (insert φ Γ).disj := by
  apply left_A_intro;
  · apply right_Fdisj_intro; simp;
  · apply CFDisjFDisj_of_subset; simp;

@[simp]
lemma CinsertFDisjAFDisj {Γ : Finset F} : 𝓢 ⊢ (insert φ Γ).disj 🡒 φ ⋎ Γ.disj := by
  apply left_Fdisj_intro;
  simp only [Finset.mem_insert, forall_eq_or_imp, or₁, true_and];
  intro ψ hψ;
  apply right_A_intro_right;
  apply right_Fdisj_intro;
  assumption;

@[simp] lemma CAFdisjFdisjUnion {Γ Δ : Finset F} : 𝓢 ⊢ Γ.disj ⋎ Δ.disj 🡒 (Γ ∪ Δ).disj := by
  apply left_A_intro <;>
  · apply CFDisjFDisj_of_subset;
    simp;

@[simp]
lemma CFdisjUnionAFdisj {Γ Δ : Finset F} : 𝓢 ⊢ (Γ ∪ Δ).disj 🡒 Γ.disj ⋎ Δ.disj := by
  apply left_Fdisj_intro;
  simp only [Finset.mem_union];
  rintro ψ (hψ | hψ);
  · apply C_trans (ψ := Γ.disj) ?_ or₁;
    apply right_Fdisj_intro;
    assumption;
  · apply C_trans (ψ := Δ.disj) ?_ or₂;
    apply right_Fdisj_intro;
    assumption;

lemma left_Fdisj_intro' {Γ : Finset _} (hd : ∀ ψ ∈ Γ, ψ = φ) : 𝓢 ⊢ Γ.disj 🡒 φ := by
  apply C_trans ?_ <| left_Disj₂_intro' (Γ := Γ.toList) (by simpa);
  simp;

end disjunction

section

variable {Γ Δ : Finset F}

lemma CFConjFDisj_of_A (hφψ : φ ⋎ ψ ∈ Γ) (hφ : φ ∈ Δ) (hψ : ψ ∈ Δ) : 𝓢 ⊢ Γ.conj 🡒 Δ.disj := by
  apply C_trans (ψ := Finset.disj {φ, ψ});
  · apply C_trans (ψ := Finset.conj {φ ⋎ ψ}) ?_;
    · apply FConj_DT.mpr;
      suffices ↑{φ ⋎ ψ} *⊢[𝓢] [φ, ψ].disj₂ by simpa using EConj₂FConj_doubleton.mp this;
      apply Context.by_axm;
      simp;
    · apply CFConjFConj_of_subset;
      simpa;
  · apply left_Fdisj_intro;
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq];
    constructor <;>
    · apply right_Fdisj_intro;
      assumption;

end

section

omit [DecidableEq F] in
/-- List version of `CNAKNN` -/
@[simp]
lemma CNDisj₁Conj₂ : 𝓢 ⊢ ∼⋁Γ 🡒 ⋀(Γ.map (∼·)) := by
  induction Γ using List.induction_with_singleton with
  | hnil => simp;
  | hsingle => simp;
  | hcons φ Γ hΓ ih =>
    simp_all only [ne_eq, not_false_eq_true, List.disj₂_cons_nonempty, List.map_cons,
      List.map_eq_nil_iff, List.conj₂_cons_nonempty];
    refine C_trans CNAKNN ?_;
    apply CKK_of_C' ih;

/-- Finset version of `CNAKNN` -/
@[simp]
lemma CNFdisjFconj {Γ : Finset F} : 𝓢 ⊢ ∼Γ.disj 🡒 (Γ.image (∼·)).conj := by
  apply C_replace ?_ ?_ <| CNDisj₁Conj₂ (Γ := Γ.toList);
  · apply contra;
    exact CDisj₂FDisj;
  · apply CConj₂Conj₂_of_provable;
    intro φ hφ;
    apply FiniteContext.by_axm
    simpa using hφ;

omit [DecidableEq F] in
/-- Finset version of `CKNNNA` -/
@[simp]
lemma CConj₂NNDisj₂ : 𝓢 ⊢ ⋀Γ.map (∼·) 🡒 ∼⋁Γ := by
  induction Γ using List.induction_with_singleton with
  | hnil => simp;
  | hsingle => simp;
  | hcons φ Γ hΓ ih =>
    simp_all only [ne_eq, not_false_eq_true, List.disj₂_cons_nonempty, List.map_cons,
      List.map_eq_nil_iff, List.conj₂_cons_nonempty];
    apply C_trans ?_ CKNNNA;
    apply CKK_of_C' ih;

/-- Finset version of `CKNNNA` -/
@[simp]
lemma CFconjNNFconj {Γ : Finset F} : 𝓢 ⊢ (Γ.image (∼·)).conj 🡒 ∼Γ.disj := by
  apply C_replace ?_ ?_ <| CConj₂NNDisj₂ (Γ := Γ.toList);
  · apply CConj₂Conj₂_of_provable;
    intro φ hφ;
    apply FiniteContext.by_axm
    simpa using hφ;
  · apply contra;
    simp;

end

section consistency

omit [DecidableEq F] in
lemma inconsistent_of_provable_of_unprovable {φ : F}
    (hp : 𝓢 ⊢ φ) (hn : 𝓢 ⊢ ∼φ) : Inconsistent 𝓢 := by
  have : 𝓢 ⊢ φ 🡒 ⊥ := N_iff_CO.mp hn
  intro ψ; exact efq ⨀ (this ⨀ hp)

end consistency

end FFL.Entailment

end
end

section
/-! unit: Foundation.Propositional.Entailment.Cl (from Vendor/Foundation/Propositional/Entailment/Cl.lean) -/

section

namespace FFL.Axioms

variable {F : Type*} [LogicalConnective F]
variable (φ ψ χ : F)

protected abbrev DNE := ∼∼φ 🡒 φ

protected abbrev LEM := φ ⋎ ∼φ

protected abbrev Peirce := ((φ 🡒 ψ) 🡒 φ) 🡒 φ

protected abbrev ElimContra := (∼ψ 🡒 ∼φ) 🡒 (φ 🡒 ψ)

end FFL.Axioms

namespace FFL.Entailment

variable {S F : Type*} [LogicalConnective F] [Entailment S F]
variable {𝓢 : S} {φ ψ χ : F}

class HasAxiomDNE (𝓢 : S) where
  dne {φ : F} : 𝓢 ⊢ Axioms.DNE φ
export HasAxiomDNE (dne)

attribute [simp] dne

@[grind ⇒] lemma of_NN [ModusPonens 𝓢] [HasAxiomDNE 𝓢] (b : 𝓢 ⊢ ∼∼φ) : 𝓢 ⊢ φ := dne ⨀ b

section

variable [LogicalNeutral F] [Entailment.Minimal 𝓢]

namespace FiniteContext

instance [Entailment.HasAxiomDNE 𝓢] (Γ : FiniteContext F 𝓢) : HasAxiomDNE Γ := ⟨of dne⟩

end FiniteContext

namespace Context

instance [Entailment.HasAxiomDNE 𝓢] (Γ : Context F 𝓢) : HasAxiomDNE Γ := ⟨of dne⟩

end Context

end

class HasAxiomLEM (𝓢 : S) where
  lem {φ : F} : 𝓢 ⊢ Axioms.LEM φ
export HasAxiomLEM (lem)

attribute [simp] lem

section

variable [LogicalNeutral F] [Entailment.Minimal 𝓢]

namespace FiniteContext

instance [Entailment.HasAxiomLEM 𝓢] (Γ : FiniteContext F 𝓢) : HasAxiomLEM Γ := ⟨of lem⟩

end FiniteContext

namespace Context

instance [Entailment.HasAxiomLEM 𝓢] (Γ : Context F 𝓢) : HasAxiomLEM Γ := ⟨of lem⟩

end Context

end

class HasAxiomPeirce (𝓢 : S) where
  peirce {φ ψ : F} : 𝓢 ⊢ Axioms.Peirce φ ψ
export HasAxiomPeirce (peirce)

attribute [simp] peirce

section

variable [LogicalNeutral F] [Entailment.Minimal 𝓢]

namespace FiniteContext

instance [Entailment.HasAxiomPeirce 𝓢] (Γ : FiniteContext F 𝓢) : HasAxiomPeirce Γ := ⟨of peirce⟩

end FiniteContext

namespace Context

instance [Entailment.HasAxiomPeirce 𝓢] (Γ : Context F 𝓢) : HasAxiomPeirce Γ := ⟨of peirce⟩

end Context

end

class HasAxiomElimContra (𝓢 : S) where
  elim_contra {φ ψ : F} : 𝓢 ⊢ Axioms.ElimContra φ ψ
export HasAxiomElimContra (elim_contra)

attribute [simp] elim_contra

variable {F : Type*} [LogicalConnective F] [LogicalNeutral F] [DecidableEq F]
         {S : Type*} [Entailment S F]
         {𝓢 : S}
         {φ φ₁ φ₂ ψ ψ₁ ψ₂ χ ξ : F}
         {Γ Δ : List F}

protected class Cl (𝓢 : S) extends Entailment.Minimal 𝓢, Entailment.HasAxiomDNE 𝓢

variable [Entailment.Cl 𝓢]

namespace FiniteContext
instance (Γ : FiniteContext F 𝓢) : Entailment.Cl Γ where
end FiniteContext

namespace Context
instance (Γ : Context F 𝓢) : Entailment.Cl Γ where
end Context

open NegationEquiv
open FiniteContext
open List

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma dn : 𝓢 ⊢ φ 🡘 ∼∼φ := E_intro dni dne

omit [DecidableEq F] in
open scoped Classical in
lemma A_of_ANNNN (d : 𝓢 ⊢ ∼∼φ ⋎ ∼∼ψ) : 𝓢 ⊢ φ ⋎ ψ :=
  of_C_of_C_of_A (C_trans dne or₁) (C_trans dne or₂) d

omit [DecidableEq F] in
open scoped Classical in
lemma CN_of_CN_left (b : 𝓢 ⊢ ∼φ 🡒 ψ) : 𝓢 ⊢ ∼ψ 🡒 φ := C_trans (contra b) dne

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CCNCN' : 𝓢 ⊢ (∼φ 🡒 ψ) 🡒 (∼ψ 🡒 φ) := deduct' <| CN_of_CN_left FiniteContext.id

omit [DecidableEq F] in
open scoped Classical in
lemma C_of_CNN (b : 𝓢 ⊢ ∼φ 🡒 ∼ψ) : 𝓢 ⊢ ψ 🡒 φ := C_trans dni (CN_of_CN_left b)

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CCNNC : 𝓢 ⊢ (∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ) := deduct' <| C_of_CNN FiniteContext.id

omit [DecidableEq F] in
open scoped Classical in
lemma EN_of_EN_right (h : 𝓢 ⊢ φ 🡘 ∼ψ) : 𝓢 ⊢ ∼φ 🡘 ψ := by
  apply E_intro;
  · apply CN_of_CN_left <| K_right h;
  · apply CN_of_CN_right <| K_left h;

omit [DecidableEq F] in
open scoped Classical in
lemma EN_of_EN_left (h : 𝓢 ⊢ ∼φ 🡘 ψ) : 𝓢 ⊢ φ 🡘 ∼ψ := E_symm <| EN_of_EN_right <| E_symm h

omit [DecidableEq F] in
open scoped Classical in
lemma ECCOO : 𝓢 ⊢ φ 🡘 ((φ 🡒 ⊥) 🡒 ⊥) := E_trans dn ENNCCOO

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CNKANN : 𝓢 ⊢ ∼(φ ⋏ ψ) 🡒 (∼φ ⋎ ∼ψ) := by
  apply CN_of_CN_left;
  apply deduct';
  exact K_replace (KNN_of_NA <| FiniteContext.id) dne dne;

omit [DecidableEq F] in
open scoped Classical in
lemma ANN_of_NK (b : 𝓢 ⊢ ∼(φ ⋏ ψ)) : 𝓢 ⊢ ∼φ ⋎ ∼ψ := CNKANN ⨀ b

omit [DecidableEq F] in
open scoped Classical in
lemma AN_of_C (d : 𝓢 ⊢ φ 🡒 ψ) : 𝓢 ⊢ ∼φ ⋎ ψ := by
  apply of_NN;
  apply N_of_CO;
  apply deduct';
  have d₁ : [∼(∼φ ⋎ ψ)] ⊢[𝓢] ∼∼φ ⋏ ∼ψ := KNN_of_NA <| FiniteContext.id;
  have d₂ : [∼(∼φ ⋎ ψ)] ⊢[𝓢] ∼φ 🡒 ⊥ := CO_of_N <| K_left d₁;
  have d₃ : [∼(∼φ ⋎ ψ)] ⊢[𝓢] ∼φ := (of (Γ := [∼(∼φ ⋎ ψ)]) <| contra d) ⨀ (K_right d₁);
  exact d₂ ⨀ d₃;

omit [DecidableEq F] in
open scoped Classical in
lemma CCAN : 𝓢 ⊢ (φ 🡒 ψ) 🡒 (∼φ ⋎ ψ) := by
  apply deduct';
  apply AN_of_C;
  exact FiniteContext.by_axm;

omit [DecidableEq F] in
open scoped Classical in
instance : HasAxiomEFQ 𝓢 where
  efq {φ} := by
    apply C_of_CNN;
    exact C_trans (K_left neg_equiv) <| C_trans (C_swap implyK) (K_right neg_equiv);

omit [DecidableEq F] in
open scoped Classical in
instance : Entailment.Int 𝓢 where

omit [DecidableEq F] in
open scoped Classical in
instance : HasAxiomElimContra 𝓢 where
  elim_contra {φ ψ} := by
    apply deduct';
    have : [∼ψ 🡒 ∼φ] ⊢[𝓢] ∼ψ 🡒 ∼φ := FiniteContext.by_axm;
    exact C_of_CNN this;

omit [DecidableEq F] in
open scoped Classical in
instance : HasAxiomLEM 𝓢 := ⟨A_of_ANNNN <| AN_of_C dni⟩

omit [DecidableEq F] in
open scoped Classical in
lemma CNC_of_C_of_CN (hpq : 𝓢 ⊢ φ 🡒 ψ) (hpnr : 𝓢 ⊢ φ 🡒 ∼ξ) : 𝓢 ⊢ φ 🡒 ∼(ψ 🡒 ξ) :=
  deduct' <| (contra <| CCAN) ⨀
    (NA_of_KNN <| K_intro (dni' <| of' hpq ⨀ FiniteContext.by_axm)
      (of' hpnr ⨀ FiniteContext.by_axm))

omit [DecidableEq F] in
open scoped Classical in
theorem of_A_of_N (b : 𝓢 ⊢ φ ⋎ ψ) (d : 𝓢 ⊢ ∼φ) : 𝓢 ⊢ ψ := A_cases (C_of_CNN (dhyp d)) (C_id) b

omit [DecidableEq F] in
open scoped Classical in
theorem ECAN : 𝓢 ⊢ (φ 🡒 ψ) 🡘 (∼φ ⋎ ψ) := E_intro CCAN (deduct' (A_cases CNC implyK by_axm₀))

section

omit [DecidableEq F] in
open scoped Classical in
@[simp]
lemma CNDisj₂NConj₂ {Γ : List F} : 𝓢 ⊢ ∼⋁(Γ.map (∼·)) 🡒 ⋀Γ := by
  induction Γ using List.induction_with_singleton with
  | hnil => simp;
  | hsingle => simp;
  | hcons φ Γ hΓ ih =>
    simp_all only [ne_eq, not_false_eq_true, List.disj₂_cons_nonempty, List.map_cons,
      List.map_eq_nil_iff, List.conj₂_cons_nonempty];
    suffices 𝓢 ⊢ ∼(∼φ ⋎ ∼∼⋁List.map (fun x ↦ ∼x) Γ) 🡒 φ ⋏ ⋀Γ by
      apply C_trans ?_ this;
      apply contra;
      apply CAA_of_C_right;
      exact dne;
    apply C_trans CNAKNN ?_;
    apply CKK_of_C_of_C;
    · exact dne;
    · exact C_trans dne ih;

lemma CNFdisj₂NFconj₂ {Γ : Finset F} : 𝓢 ⊢ ∼(Γ.image (∼·)).disj 🡒 Γ.conj := by
  apply C_replace ?_ ?_ <| CNDisj₂NConj₂ (Γ := Γ.toList);
  · apply contra;
    apply left_Disj₂_intro;
    intro ψ hψ;
    apply right_Fdisj_intro;
    simpa using hψ;
  · simp;

end

section consistency

omit [Entailment.Cl 𝓢]

variable [AdjunctiveSet F S] [Axiomatized S] [Deduction S] [∀ 𝓢 : S, Entailment.Cl 𝓢]

omit [DecidableEq F] in
open scoped Classical in
lemma provable_iff_inconsistent_adjoin {φ : F} :
    𝓢 ⊢ φ ↔ Inconsistent (adjoin (∼φ) 𝓢) := by
  constructor
  · intro h
    apply inconsistent_of_provable_of_unprovable (φ := φ)
    · exact Axiomatized.to_adjoin h
    · exact Axiomatized.adjoin _ _
  · intro h
    have : 𝓢 ⊢ ∼φ 🡒 ⊥ := Deduction.ofInsert (h _)
    refine of_NN <| N_iff_CO.mpr this

omit [DecidableEq F] in
open scoped Classical in
lemma unprovable_iff_consistent_adjoin {φ : F} :
    𝓢 ⊬ φ ↔ Consistent (adjoin (∼φ) 𝓢) := by
  simpa using provable_iff_inconsistent_adjoin.not

omit [DecidableEq F] in
instance deductiveExplosion : Entailment.DeductiveExplosion S := inferInstance

end consistency

section

omit [DecidableEq F] in
open scoped Classical in
instance : HasAxiomPeirce 𝓢 where
  peirce {φ ψ} := by
    apply of_C_of_C_of_A implyK ?_ lem;
    apply deduct';
    apply deduct;
    refine (FiniteContext.by_axm (φ := (φ 🡒 ψ) 🡒 φ)) ⨀ ?_;
    apply deduct;
    apply efq_of_mem_either (φ := φ);
    · simp;
    · simp;

omit [DecidableEq F] in
open scoped Classical in
instance : HasAxiomEFQ 𝓢 := inferInstance

omit [DecidableEq F] in
open scoped Classical in
instance : Entailment.Int 𝓢 where

end

section

variable {G T : Type*} [Entailment T G] [LogicalConnective G] [LogicalNeutral G] {𝓣 : T}

abbrev Cl.ofEquiv (𝓢 : S) [Entailment.Cl 𝓢] (𝓣 : T) (f : G →ˡᶜ F) (e : ∀ φ, 𝓢 ⊢ f φ ↔ 𝓣 ⊢ φ) :
    Entailment.Cl 𝓣 where
  mdp {φ ψ} dpq dp := (e ψ).mp <| (by simpa using (e (φ 🡒 ψ)).mpr dpq) ⨀ (e φ).mpr dp
  neg_equiv := (e _).mp (by simp)
  verum := (e _).mp (by simp)
  implyK := (e _).mp (by simp)
  implyS := (e _).mp (by simp)
  and₁ := (e _).mp (by simp)
  and₂ := (e _).mp (by simp)
  and₃ := (e _).mp (by simp)
  or₁ := (e _).mp (by simp)
  or₂ := (e _).mp (by simp)
  or₃ := (e _).mp (by simp)
  dne := (e _).mp (by simp)

end

section

variable {S F : Type*} [LogicalConnective F] [LogicalNeutral F] [DecidableEq F] [Entailment S F]
         {𝓢 : S} [Entailment.Int 𝓢]

open FiniteContext

instance [HasAxiomLEM 𝓢] : HasAxiomDNE 𝓢 where
  dne {φ} := by
    apply deduct';
    exact of_C_of_C_of_A C_id (by
      apply deduct;
      have nnp : [∼φ, ∼∼φ] ⊢[𝓢] ∼φ 🡒 ⊥ := CO_of_N <| FiniteContext.by_axm;
      have np : [∼φ, ∼∼φ] ⊢[𝓢] ∼φ := FiniteContext.by_axm;
      exact of_O <| nnp ⨀ np;
    ) <| of lem;

instance [HasAxiomLEM 𝓢] : Entailment.Cl 𝓢 where

end

end FFL.Entailment

end
end

section
/-! unit: Foundation.Logic.Calculus (from Vendor/Foundation/Logic/Calculus.lean) -/


/-!
# Sequent calculus and variants

This file defines a characterization of Tait style calculus and Gentzen style calculus.

## Main Definitions
- `FFL.OneSidedLK`
-/

section

namespace FFL

/-! ## Structural rules -/

class Structural {F : Type*} (𝔇 : Multiset F → Type*) where
  weakening {Γ : Multiset F} {φ : F} : 𝔇 Γ → 𝔇 (Γ + (Multiset.atom (φ)))
  contraction {Γ : Multiset F} {φ : F} : 𝔇 (Γ + (Multiset.atom (φ) + Multiset.atom (φ))) → 𝔇 (Γ + (Multiset.atom (φ)))

/-! ## One-sided $\mathbf{LK}$ -/

class OneSidedLK {F : Type*} [LogicalConnective F] [LogicalNeutral F]
    [TildeInvolutive F] [LogicalConnective.DeMorgan F] [LogicalNeutral.DeMorgan F]
    (𝔇 : Multiset F → Type*) extends Structural 𝔇 where
  identity (φ) : 𝔇 (Multiset.atom (φ) + Multiset.atom (∼φ))
  verum : 𝔇 (Multiset.atom (⊤))
  and {Γ : Multiset F} {φ ψ : F} : 𝔇 (Γ + (Multiset.atom (φ))) → 𝔇 (Γ + (Multiset.atom (ψ))) → 𝔇 (Γ + (Multiset.atom (φ ⋏ ψ)))
  or {Γ : Multiset F} {φ ψ : F} : 𝔇 (Γ + (Multiset.atom (φ) + Multiset.atom (ψ))) → 𝔇 (Γ + (Multiset.atom (φ ⋎ ψ)))

class OneSidedLK.Cut
    {F : Type*} [LogicalConnective F] [LogicalNeutral F]
    [TildeInvolutive F] [LogicalConnective.DeMorgan F] [LogicalNeutral.DeMorgan F]
    (𝔇 : Multiset F → Type*) extends OneSidedLK 𝔇 where
  cut {Γ Δ : Multiset F} {φ : F} : 𝔇 (Γ + (Multiset.atom (φ))) → 𝔇 (Δ + (Multiset.atom (∼φ))) → 𝔇 (Γ + Δ)

namespace Structural

variable {F : Type*} {𝔇 : Multiset F → Type*} {Γ Δ : Multiset F} {φ : F}

def cast (d : 𝔇 Γ) (h : Γ = Δ := by abel) : 𝔇 Δ := h ▸ d

/-- Repeated weakening along a traversal (a routine structural derivation). -/
def weakenMany [Structural 𝔇] {Γ Δ : Multiset F} (t : Δ.Traversal) (d : 𝔇 Γ) : 𝔇 (Γ + Δ) :=
  match t with
  | .zero => cast d
  | .succ φ t => cast (weakening (φ := φ) (weakenMany t d))

/-- Repeated contraction along a traversal (a routine structural derivation). -/
def contractMany [Structural 𝔇] {Γ Δ : Multiset F} (t : Γ.Traversal) (d : 𝔇 (Δ + Γ + Γ)) :
    𝔇 (Δ + Γ) :=
  match t with
  | .zero => cast d
  | @Multiset.Traversal.succ _ Γ φ t =>
      have d₁ : 𝔇 ((Δ + Γ + Γ) + (Multiset.atom (φ) + Multiset.atom (φ))) := cast d
      have d₂ : 𝔇 ((Δ + (Multiset.atom (φ))) + Γ + Γ) := cast (contraction d₁)
      cast (contractMany t d₂)

/-- Absorbs a formula already in the context (a routine structural derivation). -/
def absorb [Structural 𝔇] [DecidableEq F] (d : 𝔇 (Γ + (Multiset.atom (φ)))) (h : φ ∈ Γ) : 𝔇 Γ :=
  have he : Γ.erase φ + (Multiset.atom (φ)) = Γ := by
    simpa [Multiset.add_atom_eq_cons] using Multiset.cons_erase h
  have d' : 𝔇 (Γ.erase φ + (Multiset.atom (φ) + Multiset.atom (φ))) :=
    cast d (by simpa [add_assoc] using congrArg (· + (Multiset.atom (φ))) he.symm)
  cast (contraction d') he

/-- Expands multiset inclusion into local structural rules using traversals. -/
def ofSubset [Structural 𝔇] [DecidableEq F]
    (tΓ : Γ.Traversal) (tΔ : Δ.Traversal) (d : 𝔇 Γ) (h : Γ ⊆ Δ) : 𝔇 Δ :=
  let rec go {Γ : Multiset F} (t : Γ.Traversal) (h : Γ ⊆ Δ) (d : 𝔇 (Δ + Γ)) : 𝔇 Δ :=
    match t with
    | .zero => cast d
    | @Multiset.Traversal.succ _ Γ φ t =>
        have d' : 𝔇 ((Δ + Γ) + (Multiset.atom (φ))) := cast d
        have hp : φ ∈ Δ := h (by simp)
        go t (fun ψ hψ ↦ h (by simp [hψ])) (absorb d' (by simp [hp]))
  go tΓ h (cast (weakenMany tΔ d))

end Structural

namespace OneSidedLK

variable {F : Type*} [LogicalConnective F] [LogicalNeutral F]
  [TildeInvolutive F] [LogicalConnective.DeMorgan F] [LogicalNeutral.DeMorgan F]
  {𝔇 : Multiset F → Type*} {Γ Δ : Multiset F} {φ ψ : F}

alias cast := Structural.cast
alias weakenMany := Structural.weakenMany
alias ofSubset := Structural.ofSubset

def contra [OneSidedLK 𝔇] [DecidableEq F] (tΓ : Γ.Traversal) (tΔ : Δ.Traversal)
    (d : 𝔇 Γ) (h : Γ ⊆ Δ := by simp) : 𝔇 Δ := ofSubset tΓ tΔ d h

def close [OneSidedLK 𝔇] [DecidableEq F] (φ : F) (t : Γ.Traversal)
    (hp : φ ∈ Γ := by simp) (hn : ∼φ ∈ Γ := by simp) : 𝔇 Γ :=
  contra ((Multiset.Traversal.atom φ).succ (∼φ)) t (identity φ) (by
    intro ψ hψ
    rcases Multiset.mem_add.mp hψ with hψ | hψ <;> simp_all)

def top [OneSidedLK 𝔇] [DecidableEq F] (t : Γ.Traversal) (h : ⊤ ∈ Γ := by simp) : 𝔇 Γ :=
  contra (.atom ⊤) t verum (by simpa using h)

def tensor [OneSidedLK 𝔇] {φ ψ : F} (tΓ : Γ.Traversal)
    (tΔ : Δ.Traversal)
    (dφ : 𝔇 (Γ + (Multiset.atom (φ)))) (dψ : 𝔇 (Δ + (Multiset.atom (ψ)))) :
    𝔇 (Γ + Δ + (Multiset.atom (φ ⋏ ψ))) :=
  and
    (cast (weakenMany tΔ dφ) (by abel))
    (cast (weakenMany tΓ dψ) (by abel))

alias cut := OneSidedLK.Cut.cut

def eCut [Cut 𝔇] (d₁ : 𝔇 (Γ + (Multiset.atom (φ)))) (d₂ : 𝔇 (Δ + (Multiset.atom (ψ))))
    (e : ∼φ = ψ := by simp) : 𝔇 (Γ + Δ) :=
  cut d₁ (cast d₂ (by simp [e]))

/-- Eliminating falsum is the routine cut against the verum rule. -/
def removeBot [Cut 𝔇] (d : 𝔇 (Γ + (Multiset.atom (⊥)))) : 𝔇 Γ :=
  have dt : 𝔇 ((0 : Multiset F) + (Multiset.atom (∼⊥))) := cast verum (by simp)
  cast <| cut (φ := ⊥) (Γ := Γ) (Δ := 0) d dt

/-- Modus ponens with independent side contexts. This is the routine cut derivation. -/
def modusPonens [Cut 𝔇] (di : 𝔇 (Γ + (Multiset.atom (φ 🡒 ψ)))) (dp : 𝔇 (Δ + (Multiset.atom (φ)))) :
    𝔇 (Γ + Δ + (Multiset.atom (ψ))) :=
  have h₁ : 𝔇 (Multiset.atom (∼(φ 🡒 ψ)) + Multiset.atom (∼φ) + Multiset.atom (ψ)) := cast
    (tensor (𝔇 := 𝔇) (Γ := (Multiset.atom (∼φ))) (Δ := (Multiset.atom (ψ))) (φ := φ) (ψ := ∼ψ)
      (.atom _) (.atom _)
      (cast (identity φ) (by abel)) (cast (identity (∼ψ)) (by simp; abel)))
    (by simp [LogicalConnective.DeMorgan.imply]; abel)
  have h₂ : 𝔇 (Γ + (Multiset.atom (∼φ) + Multiset.atom (ψ))) := cast <|
    cut (φ := φ 🡒 ψ) (Γ := Γ) (Δ := (Multiset.atom (∼φ) + Multiset.atom (ψ))) di (cast h₁)
  cast <| cut (φ := φ) (Γ := Δ) (Δ := Γ + (Multiset.atom (ψ))) dp (cast h₂)

def disj₂ {Γ : List F} {Δ : Multiset F} [OneSidedLK 𝔇] :
    𝔇 ((Γ : Multiset F) + Δ) → 𝔇 (Δ + (Multiset.atom (⋁Γ))) := fun d ↦
  match Γ with
  | [] => cast (Structural.weakening (φ := ⊥) (cast d (by simp) : 𝔇 Δ)) (by simp)
  | [φ] => cast d (by
    change φ ::ₘ Δ = Δ + (Multiset.atom (φ))
    exact (Multiset.add_atom_eq_cons φ Δ).symm)
  | φ :: ψ :: Γ => by
    have dt : 𝔇 ((Δ + (Multiset.atom (φ))) + (Multiset.atom (⋁(ψ :: Γ)))) :=
      disj₂ (cast d (by
        change (φ ::ₘ (↑(ψ :: Γ) : Multiset F)) + Δ = (↑(ψ :: Γ) : Multiset F) + (Δ + (Multiset.atom (φ)))
        rw [← Multiset.add_atom_eq_cons]
        abel))
    exact or (Γ := Δ) (φ := φ) (ψ := ⋁(ψ :: Γ)) (cast dt (by abel))
  termination_by _ => Γ.length

def conj₂ [OneSidedLK 𝔇] {Γ : List F} {Δ : Multiset F}
    (tΔ : Δ.Traversal)
    (d : (φ : F) → φ ∈ Γ → 𝔇 (Δ + (Multiset.atom (φ)))) : 𝔇 (Δ + (Multiset.atom (⋀Γ))) :=
  match Γ with
  |          [] => cast (weakenMany tΔ verum) (by simp; abel)
  |         [φ] => d φ (by simp)
  | φ :: ψ :: Γ =>
    have : 𝔇 (Δ + (Multiset.atom (⋀(ψ :: Γ)))) := conj₂ (Γ := ψ :: Γ) tΔ (fun χ h ↦ d χ (by simp_all))
    and (Γ := Δ) (φ := φ) (ψ := ⋀(ψ :: Γ)) (d φ (by simp)) this

namespace AxiomDerivation

variable [OneSidedLK 𝔇]

def identityWith (φ : F) (t : Γ.Traversal) : 𝔇 (Γ + (Multiset.atom (φ) + Multiset.atom (∼φ))) :=
  cast (Structural.weakenMany t (identity φ))

def introOr (d : 𝔇 (Multiset.atom (φ) + Multiset.atom (ψ))) : 𝔇 (Multiset.atom (φ ⋎ ψ)) :=
  cast (or (Γ := 0) (φ := φ) (ψ := ψ) (cast d (by abel))) (by simp)

def introDisj {Γ : List F} (d : 𝔇 (Γ : Multiset F)) : 𝔇 (Multiset.atom (⋁Γ)) :=
  cast <| disj₂ (Γ := Γ) (Δ := 0) (cast d)

/-- The rule expansion of the classical negation equivalence axiom.
This is a routine syntactic derivation. -/
def negEquiv (φ : F) : 𝔇 (Multiset.atom ((φ ⋎ ∼φ ⋎ ⊥) ⋏ (φ ⋏ ⊤ ⋎ ∼φ))) :=
  have d₁ : 𝔇 (Multiset.atom (φ ⋎ ∼φ ⋎ ⊥)) := introDisj (Γ := [φ, ∼φ, ⊥]) <|
    cast (identityWith φ (.atom ⊥)) (by change (Multiset.atom (⊥)) + (Multiset.atom (φ) + Multiset.atom (∼φ)) = (Multiset.atom (φ) + Multiset.atom (∼φ) + Multiset.atom (⊥)); abel)
  have dp : 𝔇 (Multiset.atom (∼φ) + Multiset.atom (φ)) := cast (identity φ)
  have dt : 𝔇 (Multiset.atom (∼φ) + Multiset.atom (⊤)) := cast (Structural.weakening (φ := ∼φ) verum)
  have dc : 𝔇 (Multiset.atom (∼φ) + Multiset.atom (φ ⋏ ⊤)) := cast <| and (Γ := (Multiset.atom (∼φ))) (φ := φ) (ψ := ⊤) (cast dp) (cast dt)
  cast <| and (Γ := 0) (φ := φ ⋎ ∼φ ⋎ ⊥) (ψ := φ ⋏ ⊤ ⋎ ∼φ)
    (cast d₁) (cast <| introOr (φ := φ ⋏ ⊤) (ψ := ∼φ) <| cast dc (by abel))

/-- The rule expansion of the K axiom. This is a routine syntactic derivation. -/
def implyK (φ ψ : F) : 𝔇 (Multiset.atom (∼φ ⋎ ∼ψ ⋎ φ)) :=
  introDisj (Γ := [∼φ, ∼ψ, φ]) <|
    cast (identityWith φ (.atom (∼ψ))) (by change (Multiset.atom (∼ψ)) + (Multiset.atom (φ) + Multiset.atom (∼φ)) = (Multiset.atom (∼φ) + Multiset.atom (∼ψ) + Multiset.atom (φ)); abel)

/-- The rule expansion of the S axiom. This is a routine syntactic derivation. -/
def implyS (φ ψ χ : F) : 𝔇 (Multiset.atom (φ ⋏ ψ ⋏ ∼χ ⋎ φ ⋏ ∼ψ ⋎ ∼φ ⋎ χ)) :=
  let A := φ ⋏ ψ ⋏ ∼χ
  let B := φ ⋏ ∼ψ
  let C := ∼φ
  let D := χ
  have dφ : 𝔇 ((Multiset.atom B + Multiset.atom C + Multiset.atom D) + (Multiset.atom (φ))) :=
    cast (identityWith φ ((Multiset.Traversal.atom B).succ D)) (by dsimp [C]; abel)
  have dbp : 𝔇 ((Multiset.atom C + Multiset.atom D + Multiset.atom (ψ)) + (Multiset.atom (φ))) :=
    cast (identityWith φ ((Multiset.Traversal.atom D).succ ψ)) (by dsimp [C]; abel)
  have dbn : 𝔇 ((Multiset.atom C + Multiset.atom D + Multiset.atom (ψ)) + (Multiset.atom (∼ψ))) := cast (identityWith ψ ((Multiset.Traversal.atom C).succ D))
  have dψ : 𝔇 ((Multiset.atom B + Multiset.atom C + Multiset.atom D) + (Multiset.atom (ψ))) := cast <|
    and (Γ := (Multiset.atom C + Multiset.atom D + Multiset.atom (ψ))) (φ := φ) (ψ := ∼ψ) dbp dbn
  have dnχ : 𝔇 ((Multiset.atom B + Multiset.atom C + Multiset.atom D) + (Multiset.atom (∼χ))) :=
    cast (identityWith χ ((Multiset.Traversal.atom B).succ C)) (by dsimp [D]; abel)
  have dr : 𝔇 ((Multiset.atom B + Multiset.atom C + Multiset.atom D) + (Multiset.atom (ψ ⋏ ∼χ))) := and (φ := ψ) (ψ := ∼χ) dψ dnχ
  have da : 𝔇 (Multiset.atom A + Multiset.atom B + Multiset.atom C + Multiset.atom D) := cast <| and (φ := φ) (ψ := ψ ⋏ ∼χ) dφ dr
  introDisj da

/-- The rule expansion of the first conjunction axiom. This is a routine syntactic derivation. -/
def and₁ (φ ψ : F) : 𝔇 (Multiset.atom ((∼φ ⋎ ∼ψ) ⋎ φ)) :=
  introOr <| cast <| or (Γ := (Multiset.atom (φ))) (φ := ∼φ) (ψ := ∼ψ)
    (cast <| identityWith φ (.atom (∼ψ)))

/-- The rule expansion of the second conjunction axiom. This is a routine syntactic derivation. -/
def and₂ (φ ψ : F) : 𝔇 (Multiset.atom ((∼φ ⋎ ∼ψ) ⋎ ψ)) :=
  introOr <| cast <| or (Γ := (Multiset.atom (ψ))) (φ := ∼φ) (ψ := ∼ψ)
    (cast <| identityWith ψ (.atom (∼φ)))

/-- The rule expansion of conjunction introduction. This is a routine syntactic derivation. -/
def and₃ (φ ψ : F) : 𝔇 (Multiset.atom (∼φ ⋎ ∼ψ ⋎ φ ⋏ ψ)) :=
  have dp : 𝔇 (Multiset.atom (∼φ) + Multiset.atom (∼ψ) + Multiset.atom (φ)) := cast (identityWith φ (.atom (∼ψ)))
  have dq : 𝔇 (Multiset.atom (∼φ) + Multiset.atom (∼ψ) + Multiset.atom (ψ)) := cast (identityWith ψ (.atom (∼φ)))
  introDisj (Γ := [∼φ, ∼ψ, φ ⋏ ψ]) <| cast <|
    and (Γ := (Multiset.atom (∼φ) + Multiset.atom (∼ψ))) (φ := φ) (ψ := ψ)
    (cast dp (by abel)) (cast dq (by abel))

/-- The rule expansion of the first disjunction axiom. This is a routine syntactic derivation. -/
def or₁ (φ ψ : F) : 𝔇 (Multiset.atom (∼φ ⋎ φ ⋎ ψ)) :=
  introDisj (Γ := [∼φ, φ, ψ]) <|
    cast (identityWith φ (.atom ψ)) (by change (Multiset.atom (ψ)) + (Multiset.atom (φ) + Multiset.atom (∼φ)) = (Multiset.atom (∼φ) + Multiset.atom (φ) + Multiset.atom (ψ)); abel)

/-- The rule expansion of the second disjunction axiom. This is a routine syntactic derivation. -/
def or₂ (φ ψ : F) : 𝔇 (Multiset.atom (∼ψ ⋎ φ ⋎ ψ)) :=
  introDisj (Γ := [∼ψ, φ, ψ]) <|
    cast (identityWith ψ (.atom φ)) (by change (Multiset.atom (φ)) + (Multiset.atom (ψ) + Multiset.atom (∼ψ)) = (Multiset.atom (∼ψ) + Multiset.atom (φ) + Multiset.atom (ψ)); abel)

/-- The rule expansion of disjunction elimination. This is a routine syntactic derivation. -/
def or₃ (φ ψ χ : F) : 𝔇 (Multiset.atom (φ ⋏ ∼χ ⋎ ψ ⋏ ∼χ ⋎ ∼φ ⋏ ∼ψ ⋎ χ)) :=
  let A := φ ⋏ ∼χ
  let B := ψ ⋏ ∼χ
  let C := ∼φ ⋏ ∼ψ
  let D := χ
  have dap : 𝔇 ((Multiset.atom B + Multiset.atom D + Multiset.atom (∼φ)) + (Multiset.atom (φ))) := cast (identityWith φ ((Multiset.Traversal.atom B).succ D))
  have dan : 𝔇 ((Multiset.atom B + Multiset.atom D + Multiset.atom (∼φ)) + (Multiset.atom (∼χ))) :=
    cast (identityWith χ ((Multiset.Traversal.atom B).succ (∼φ))) (by dsimp [D]; abel)
  have dnp : 𝔇 ((Multiset.atom A + Multiset.atom B + Multiset.atom D) + (Multiset.atom (∼φ))) := cast <| and (φ := φ) (ψ := ∼χ) dap dan
  have dbp : 𝔇 ((Multiset.atom A + Multiset.atom D + Multiset.atom (∼ψ)) + (Multiset.atom (ψ))) := cast (identityWith ψ ((Multiset.Traversal.atom A).succ D))
  have dbn : 𝔇 ((Multiset.atom A + Multiset.atom D + Multiset.atom (∼ψ)) + (Multiset.atom (∼χ))) :=
    cast (identityWith χ ((Multiset.Traversal.atom A).succ (∼ψ))) (by dsimp [D]; abel)
  have dnn : 𝔇 ((Multiset.atom A + Multiset.atom B + Multiset.atom D) + (Multiset.atom (∼ψ))) := cast <| and (φ := ψ) (ψ := ∼χ) dbp dbn
  have dc : 𝔇 (Multiset.atom A + Multiset.atom B + Multiset.atom C + Multiset.atom D) := cast <| and (φ := ∼φ) (ψ := ∼ψ) dnp dnn
  introDisj dc

/-- The rule expansion of double-negation elimination. This is a routine syntactic derivation. -/
def dne (φ : F) : 𝔇 (Multiset.atom (∼φ ⋎ φ)) :=
  introOr <| cast (identity φ)

end AxiomDerivation

open Entailment

/-- A one-sided classical calculus induces classical entailment whenever singleton
derivations can be embedded as proofs. This is the routine translation of the
Hilbert axioms into one-sided sequent rules. -/
abbrev AxiomDerivation.cl {P : Type*} [Entailment P F] (𝓟 : P)
    [Entailment.ModusPonens 𝓟] [OneSidedLK 𝔇]
    (lift : ∀ {φ}, 𝔇 (Multiset.atom (φ)) → 𝓟 ⊢ φ) : Entailment.Cl 𝓟 where
  neg_equiv {φ} := Entailment.cast
    (show 𝓟 ⊢ (φ ⋎ ∼φ ⋎ ⊥) ⋏ (φ ⋏ ⊤ ⋎ ∼φ) from
      lift <| AxiomDerivation.negEquiv φ)
    (by simp [Axioms.NegEquiv, LogicalConnective.DeMorgan.imply, LogicalConnective.iff])
  verum := lift verum
  implyK {φ ψ} := Entailment.cast (lift <| AxiomDerivation.implyK φ ψ)
    (by simp [LogicalConnective.DeMorgan.imply])
  implyS {φ ψ χ} := Entailment.cast (lift <| AxiomDerivation.implyS φ ψ χ)
    (by simp [LogicalConnective.DeMorgan.imply])
  and₁ {φ ψ} := Entailment.cast (lift <| AxiomDerivation.and₁ φ ψ)
    (by simp [LogicalConnective.DeMorgan.imply])
  and₂ {φ ψ} := Entailment.cast (lift <| AxiomDerivation.and₂ φ ψ)
    (by simp [LogicalConnective.DeMorgan.imply])
  and₃ {φ ψ} := Entailment.cast (lift <| AxiomDerivation.and₃ φ ψ)
    (by simp [LogicalConnective.DeMorgan.imply])
  or₁ {φ ψ} := Entailment.cast (lift <| AxiomDerivation.or₁ φ ψ)
    (by simp [LogicalConnective.DeMorgan.imply])
  or₂ {φ ψ} := Entailment.cast (lift <| AxiomDerivation.or₂ φ ψ)
    (by simp [LogicalConnective.DeMorgan.imply])
  or₃ {φ ψ χ} := Entailment.cast (lift <| AxiomDerivation.or₃ φ ψ χ)
    (by simp [LogicalConnective.DeMorgan.imply])
  dne {φ} := Entailment.cast (lift <| AxiomDerivation.dne φ)
    (by simp [LogicalConnective.DeMorgan.imply])

/-- An entailment relation which is determined solely by derivability. -/
class PrincipalEntailment (𝔇 : outParam (Multiset F → Type*)) {P : Type*} [Entailment P F]
    (𝓟 : P) where
  iff {φ : F} : 𝓟 ⊢ φ ↔ Nonempty (𝔇 (Multiset.atom (φ)))

namespace PrincipalEntailment

variable {P : Type*} [Entailment P F] {𝓟 : P} [PrincipalEntailment 𝔇 𝓟]

variable [OneSidedLK.Cut 𝔇] (𝓟)

instance : Entailment.ModusPonens 𝓟 where
  mdp {φ ψ} b₁ b₂ :=
    have ⟨d₁⟩ := PrincipalEntailment.iff.mp b₁
    have ⟨d₂⟩ := PrincipalEntailment.iff.mp b₂
    PrincipalEntailment.iff.mpr ⟨cast <| modusPonens (Γ := 0) (Δ := 0) d₁ d₂⟩

instance : Entailment.Cl 𝓟 := AxiomDerivation.cl 𝓟 fun d ↦ PrincipalEntailment.iff.mpr ⟨d⟩

variable {𝓟}

lemma derivable_iff_provable_disj {Γ : List F} : Nonempty (𝔇 (Γ : Multiset F)) ↔ 𝓟 ⊢ ⋁Γ := by
  classical
  constructor
  · rintro ⟨d⟩
    have : 𝔇 ((Γ : Multiset F) + 0) := cast d
    exact PrincipalEntailment.iff.mpr ⟨disj₂ this⟩
  · intro h
    obtain ⟨d₁⟩ := PrincipalEntailment.iff.mp h
    have d₂ : 𝔇 ((Γ : Multiset F) + (Multiset.atom (⋀(∼Γ)))) :=
      conj₂ (.ofList Γ) fun φ h ↦
        close φ ((Multiset.Traversal.ofList Γ).succ φ) (by simp) (by simp_all)
    exact ⟨cast (eCut (Γ := 0) (Δ := (Γ : Multiset F)) d₁ d₂)⟩

end PrincipalEntailment

abbrev Pullback (𝔇 : Multiset F → Type*) {G : Type*} [LogicalConnective G]
    [LogicalNeutral G] (f : G →ˡᶜ F) : Multiset G → Type _ := fun Γ ↦ 𝔇 (Γ.map f)

namespace Pullback

variable {G : Type*} [LogicalConnective G] [LogicalNeutral G]
  [TildeInvolutive G] [LogicalConnective.DeMorgan G] [LogicalNeutral.DeMorgan G] {f : G →ˡᶜ F}

def cast {Γ : Multiset G} (d : 𝔇 Δ) (h : Δ = Γ.map f := by simp) : Pullback 𝔇 f Γ := by
  unfold Pullback
  exact h ▸ d

def uncast {Γ : Multiset G} (d : Pullback 𝔇 f Γ) (h : Δ = Γ.map f := by simp) : 𝔇 Δ := h ▸ d

instance oneSidedLK [OneSidedLK 𝔇] : OneSidedLK (Pullback 𝔇 f) where
  weakening {Γ φ} d := cast <| Structural.weakening (Γ := Γ.map f) (φ := f φ) (uncast d (by simp))
  contraction {Γ φ} d :=
    cast <| Structural.contraction (Γ := Γ.map f) (φ := f φ) (uncast d (by simp))
  identity φ := cast <| identity (𝔇 := 𝔇) (f φ)
  verum := cast verum
  and {Γ φ ψ} d₁ d₂ := cast <| and (Γ := Γ.map f) (φ := f φ) (ψ := f ψ)
    (uncast d₁ (by simp)) (uncast d₂ (by simp))
  or {Γ φ ψ} d := cast <| or (Γ := Γ.map f) (φ := f φ) (ψ := f ψ) (uncast d (by simp))

instance cut [Cut 𝔇] : Cut (Pullback 𝔇 f) where
  cut {Γ Δ φ} bp bn :=
    have bp : 𝔇 (Γ.map f + (Multiset.atom (f φ))) := uncast bp
    have bn : 𝔇 (Δ.map f + (Multiset.atom (∼f φ))) := uncast bn
    cast (Cut.cut (φ := f φ) bp bn)

instance {P : Type*} [Entailment P F] (𝓟 : P) [PrincipalEntailment 𝔇 𝓟] :
    PrincipalEntailment (Pullback 𝔇 f) (Entailment.pullback 𝓟 f) where
  iff {φ} := PrincipalEntailment.iff (φ := f φ)

omit [TildeInvolutive F] [LogicalConnective.DeMorgan F] [LogicalNeutral.DeMorgan F]
  [TildeInvolutive G] [LogicalConnective.DeMorgan G] [LogicalNeutral.DeMorgan G] in
@[simp] lemma nonempty_iff {Γ} : Nonempty (Pullback 𝔇 f Γ) ↔ Nonempty (𝔇 (Γ.map f)) := by
  simp [Pullback]

omit [TildeInvolutive F] [LogicalConnective.DeMorgan F] [LogicalNeutral.DeMorgan F]
  [TildeInvolutive G] [LogicalConnective.DeMorgan G] [LogicalNeutral.DeMorgan G] in
@[simp] lemma isEmpty_iff {Γ} : IsEmpty (Pullback 𝔇 f Γ) ↔ IsEmpty (𝔇 (Γ.map f)) := by
  simp [Pullback]

end Pullback

end OneSidedLK



end FFL

end
end

section
/-! unit: Foundation.FirstOrder.LJ.Basic (from Vendor/Foundation/FirstOrder/LJ/Basic.lean) -/


/-! # First-order $\mathbf{LJ}$ -/

section

namespace FFL.FirstOrder

universe u

variable {L : Language.{u}}

open Semiformulaᵢ

abbrev Theoryᵢ (L : Language.{u}) := Set (Sentenceᵢ L)

namespace LJ

abbrev Sequent (L : Language.{u}) := Multiset (Propositionᵢ L)

abbrev Head (L : Language.{u}) := Option (Propositionᵢ L)

namespace Head

def shift (Ξ : Head L) : Head L := Ξ.map Rewriting.shift

def rewrite (f : ℕ → SyntacticTerm L) (Ξ : Head L) : Head L :=
  Ξ.map (Rew.rewrite f ▹ ·)

@[simp] lemma shift_none : shift (none : Head L) = none := rfl

@[simp] lemma shift_some (φ : Propositionᵢ L) : shift φ = some (Rewriting.shift φ) := rfl

@[simp] lemma rewrite_none (f : ℕ → SyntacticTerm L) : rewrite f (none : Head L) = none := rfl

@[simp] lemma rewrite_some (f : ℕ → SyntacticTerm L) (φ : Propositionᵢ L) :
    rewrite f φ = some (Rew.rewrite f ▹ φ) := rfl

end Head

inductive Derivation : Sequent L → Head L → Type _
/-- Identity rule -/
| identity {k : ℕ} (R : L.Rel k) (v) : LJ.Derivation (Multiset.atom (rel R v)) (rel R v)
/-- Cut rule -/
| cut {φ : Propositionᵢ L} {Γ Δ : Sequent L} {Ξ : Head L} :
  Derivation Γ φ → LJ.Derivation (Δ + (Multiset.atom (φ))) Ξ → LJ.Derivation (Γ + Δ) Ξ
/-- Left contraction -/
| contraction {Γ : Sequent L} {Ξ : Head L} {φ : Propositionᵢ L} :
  LJ.Derivation (Γ + (Multiset.atom (φ) + Multiset.atom (φ))) Ξ → LJ.Derivation (Γ + (Multiset.atom (φ))) Ξ
/-- Left weakening -/
| weakening {Γ : Sequent L} {Ξ : Head L} {φ : Propositionᵢ L} :
  Derivation Γ Ξ → LJ.Derivation (Γ + (Multiset.atom (φ))) Ξ
/-- Right weakening -/
| weakeningRight {Γ : Sequent L} {φ : Propositionᵢ L} :
  Derivation Γ none → Derivation Γ (some φ)
/-- Positive introduction of verum -/
| verum : Derivation 0 (some ⊤)
/-- Negative introduction of falsum -/
| falsum : LJ.Derivation (Multiset.atom (⊥)) none
/-- Positive introduction of implication -/
| positiveImply {Γ : Sequent L} {φ ψ : Propositionᵢ L} :
  LJ.Derivation (Γ + (Multiset.atom (φ))) ψ → Derivation Γ (φ 🡒 ψ)
/-- Negative introduction of implication -/
| negativeImply {Γ Δ : Sequent L} {Ξ : Head L} {φ ψ : Propositionᵢ L} :
  Derivation Γ φ → LJ.Derivation (Δ + (Multiset.atom (ψ))) Ξ → LJ.Derivation (Γ + Δ + (Multiset.atom (φ 🡒 ψ))) Ξ
/-- Positive introduction of conjunction -/
| positiveAnd {Γ : Sequent L} {φ ψ : Propositionᵢ L} :
  Derivation Γ φ → Derivation Γ ψ → Derivation Γ (φ ⋏ ψ)
/-- Negative introduction of conjunction -/
| negativeAnd {Γ : Sequent L} {Ξ : Head L} {φ ψ : Propositionᵢ L} :
  LJ.Derivation (Γ + (Multiset.atom (φ) + Multiset.atom (ψ))) Ξ → LJ.Derivation (Γ + (Multiset.atom (φ ⋏ ψ))) Ξ
/-- Positive introduction of disjunction (left) -/
| positiveOrLeft {Γ : Sequent L} {φ ψ : Propositionᵢ L} :
  Derivation Γ φ → Derivation Γ (φ ⋎ ψ)
/-- Positive introduction of disjunction (right) -/
| positiveOrRight {Γ : Sequent L} {φ ψ : Propositionᵢ L} :
  Derivation Γ ψ → Derivation Γ (φ ⋎ ψ)
/-- Negative introduction of disjunction -/
| negativeOr {Γ : Sequent L} {Ξ : Head L} {φ ψ : Propositionᵢ L} :
  LJ.Derivation (Γ + (Multiset.atom (φ))) Ξ → LJ.Derivation (Γ + (Multiset.atom (ψ))) Ξ → LJ.Derivation (Γ + (Multiset.atom (φ ⋎ ψ))) Ξ
/-- Positive introduction of universal quantifier -/
| positiveForall {Γ : Sequent L} {φ : Semipropositionᵢ L 1} :
  Derivation Γ⁺ (Rewriting.free φ) → Derivation Γ (∀¹ φ)
/-- Negative introduction of universal quantifier -/
| negativeForall {Γ : Sequent L} {Ξ : Head L} {φ : Semipropositionᵢ L 1} {t : Term L ℕ} :
  LJ.Derivation (Γ + (Multiset.atom ((φ ⇜ ![t])))) Ξ → LJ.Derivation (Γ + (Multiset.atom (∀¹ φ))) Ξ
/-- Positive introduction of existential quantifier -/
| positiveExists {Γ : Sequent L} {φ : Semipropositionᵢ L 1} {t : Term L ℕ} :
  Derivation Γ ((φ ⇜ ![t])) → Derivation Γ (∃¹ φ)
/-- Negative introduction of existential quantifier -/
| negativeExists {Γ : Sequent L} {Ξ : Head L} {φ : Semipropositionᵢ L 1} :
  LJ.Derivation (Γ⁺ + (Multiset.atom (Rewriting.free φ))) Ξ.shift → LJ.Derivation (Γ + (Multiset.atom (∃¹ φ))) Ξ


namespace Derivation

variable {Γ Δ : Sequent L} {Ξ Λ : Head L}

open Rewriting LawfulSyntacticRewriting

def cast (d : LJ.Derivation (Γ) (Ξ)) (seq : Γ = Δ := by abel) (heq : Ξ = Λ := by simp) :
    LJ.Derivation (Δ) (Λ):= seq ▸ heq ▸ d

instance : Structural (fun Γ ↦ LJ.Derivation (Γ) (Ξ)) where
  weakening d := d.weakening
  contraction d := d.contraction

def traversal [L.DecidableEq] {Γ : Sequent L} {Ξ : Head L} :
    LJ.Derivation (Γ) (Ξ)→ Γ.Traversal
  | identity R v => .atom (Semiformulaᵢ.rel R v)
  | cut d e => d.traversal.add e.traversal.remove
  | contraction (φ := φ) d => (d.traversal.cast (by abel)).remove (a := φ)
  | weakening (φ := φ) d => d.traversal.succ φ
  | weakeningRight d => d.traversal
  | verum => .zero
  | falsum => .atom ⊥
  | positiveImply d => d.traversal.remove
  | negativeImply (φ := φ) (ψ := ψ) d e =>
      (d.traversal.add e.traversal.remove).succ (φ 🡒 ψ)
  | positiveAnd d _ => d.traversal
  | negativeAnd (φ := φ) (ψ := ψ) d =>
      ((d.traversal.cast (by abel)).remove (a := ψ)).remove (a := φ) |>.succ (φ ⋏ ψ)
  | positiveOrLeft d => d.traversal
  | positiveOrRight d => d.traversal
  | negativeOr (φ := φ) (ψ := ψ) d _ => d.traversal.remove.succ (φ ⋎ ψ)
  | positiveForall d =>
      (d.traversal.map (Rew.rewriteMap Nat.pred ▹ ·)).cast (by
        simp [Rewriting.shifts, Multiset.map_map, Rewriting.rewriteMap_pred_shift])
  | negativeForall (φ := φ) d => d.traversal.remove.succ (∀¹ φ)
  | positiveExists d => d.traversal
  | negativeExists (φ := φ) d =>
      ((d.traversal.remove.map (Rew.rewriteMap Nat.pred ▹ ·)).cast (by
        simp [Rewriting.shifts, Multiset.map_map, Rewriting.rewriteMap_pred_shift])).succ (∃¹ φ)

def contra [L.DecidableEq] (d : LJ.Derivation (Γ) (Ξ)) (t : Δ.Traversal)
    (h : Γ ⊆ Δ := by simp) : LJ.Derivation (Δ) (Ξ):=
  Structural.ofSubset (F := Propositionᵢ L)
    (𝔇 := fun Γ ↦ LJ.Derivation (Γ) (Ξ)) (Γ := Γ) (Δ := Δ) d.traversal t d h

def eta : (φ : Propositionᵢ L) → LJ.Derivation ((Multiset.atom (φ))) (φ)
  | .rel R v => identity R v
  |        ⊥ => falsum.weakeningRight
  |    φ ⋏ ψ => positiveAnd
      (cast (negativeAnd (Γ := 0) (φ := φ) (ψ := ψ) (Ξ := φ) <|
        ((eta φ).weakening (φ := ψ)).cast (by simp)))
      (cast (negativeAnd (Γ := 0) (φ := φ) (ψ := ψ) (Ξ := ψ) <|
        ((eta ψ).weakening (φ := φ)).cast (by simp [add_comm])))
  |    φ ⋎ ψ => cast (negativeOr (Γ := 0) (φ := φ) (ψ := ψ) (Ξ := φ ⋎ ψ)
      (cast (positiveOrLeft (ψ := ψ) (eta φ)))
      (cast (positiveOrRight (φ := φ) (eta ψ)))) (by simp)
  |    φ 🡒 ψ => positiveImply <|
      cast (negativeImply (φ := φ) (ψ := ψ) (Δ := 0) (Ξ := ψ)
        (eta φ)
        (cast (eta ψ) (by simp) (by simp)))
  |     ∀¹ φ => positiveForall (Γ := (Multiset.atom (∀¹ φ))) <|
      cast (negativeForall (Γ := 0) (Ξ := Rewriting.free φ) (φ := Rewriting.shift φ) (t := &0) <|
        cast (eta (Rewriting.free φ)) (by simp) (by simp)) (by simp)
  |     ∃¹ φ => negativeExists (Γ := 0) (Ξ := ∃¹ φ) <|
      cast (positiveExists (Γ := (Multiset.atom (Rewriting.free φ))) (φ := Rewriting.shift φ) (t := &0) <|
        cast (eta (Rewriting.free φ)) (by simp) (by simp))
  termination_by φ => φ.complexity

def assumption [L.DecidableEq] {φ : Propositionᵢ L} (t : Γ.Traversal)
    (h : φ ∈ Γ) : LJ.Derivation (Γ) (φ):= (eta φ).contra t (by simpa using h)

def positiveNeg {φ : Propositionᵢ L} (d : LJ.Derivation (Γ + (Multiset.atom (φ))) ((⊥ : Propositionᵢ L))) :
    LJ.Derivation (Γ) ((∼φ : Propositionᵢ L)):=
  positiveImply d

def negativeNeg {φ : Propositionᵢ L} (d : LJ.Derivation (Γ) (φ)) :
    LJ.Derivation (Γ + (Multiset.atom ((∼φ : Propositionᵢ L)))) (none):=
  cast (seq := by rw [add_zero]; rfl) <|
    negativeImply (φ := φ) (ψ := ⊥) (Γ := Γ) (Δ := 0) (Ξ := none) d <|
      cast falsum (by simp) (by rfl)

def modusPonens [L.DecidableEq] {φ ψ : Propositionᵢ L} (di : LJ.Derivation (Γ) (φ 🡒 ψ)) (dφ : LJ.Derivation (Γ) (φ)) :
    LJ.Derivation (Γ) (ψ):=
  have d : LJ.Derivation (Γ + Γ) (ψ):=
    cut (φ := φ 🡒 ψ) (Γ := Γ) (Δ := Γ) (Ξ := ψ) di <| cast (seq := by simp) <|
      negativeImply (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := 0) (Ξ := ψ)
        dφ (cast (eta ψ) (by simp) (by simp))
  cast (Structural.contractMany (F := Propositionᵢ L)
    (𝔇 := fun Δ ↦ LJ.Derivation (Δ) ((some ψ))) (Δ := 0) di.traversal
    (cast d (by simp) (by rfl))) (by simp)

def negElim [L.DecidableEq] {φ : Propositionᵢ L} (dn : LJ.Derivation (Γ) ((∼φ : Propositionᵢ L)))
    (dφ : LJ.Derivation (Γ) (φ)) : LJ.Derivation (Γ) ((⊥ : Propositionᵢ L)):=
  modusPonens dn dφ

def cutOne {φ : Propositionᵢ L} (dφ : LJ.Derivation (Γ) (φ)) (d : LJ.Derivation ((Multiset.atom (φ))) (Ξ)) : LJ.Derivation (Γ) (Ξ):=
  cast (seq := by simp) <| cut (Γ := Γ) (Δ := 0) (Ξ := Ξ) dφ <| cast d (by simp)

def andLeft {φ ψ : Propositionᵢ L} (d : LJ.Derivation (Γ) (φ ⋏ ψ)) : LJ.Derivation (Γ) (φ):=
  cutOne d <| cast <| negativeAnd (Γ := 0) (φ := φ) (ψ := ψ) (Ξ := φ) <|
    ((eta φ).weakening (φ := ψ)).cast (by simp)

def andRight {φ ψ : Propositionᵢ L} (d : LJ.Derivation (Γ) (φ ⋏ ψ)) : LJ.Derivation (Γ) (ψ):=
  cutOne d <| cast <| negativeAnd (Γ := 0) (φ := φ) (ψ := ψ) (Ξ := ψ) <|
    ((eta ψ).weakening (φ := φ)).cast (by simp [add_comm])

def specialize {φ : Semipropositionᵢ L 1} (d : LJ.Derivation (Γ) (∀¹ φ)) (t : Term L ℕ) : LJ.Derivation (Γ) ((φ ⇜ ![t])):=
  cutOne d <| cast <| negativeForall (Γ := 0) (Ξ := (φ ⇜ ![t])) (φ := φ) (t := t) <|
    (eta ((φ ⇜ ![t]))).cast (by simp)

def rewrite (f : ℕ → SyntacticTerm L) {Γ : Sequent L} {Ξ : Head L} : LJ.Derivation (Γ) (Ξ)→
    LJ.Derivation (Γ.map (Rew.rewrite f ▹ ·)) (Head.rewrite f Ξ)
  | identity R v => identity R (Rew.rewrite f ∘ v)
  | cut (φ := φ) (Γ := Γ) (Δ := Δ) dφ d =>
    (cut (φ := Rew.rewrite f ▹ φ)
      (Γ := Γ.map (Rew.rewrite f ▹ ·)) (Δ := Δ.map (Rew.rewrite f ▹ ·))
      (Ξ := Head.rewrite f Ξ)
      ((rewrite f dφ).cast) ((rewrite f d).cast (by simp))).cast (by simp)
  | contraction (Γ := Γ) (φ := φ) (Ξ := Ξ) d =>
      (contraction (Γ := Γ.map (Rew.rewrite f ▹ ·)) (φ := Rew.rewrite f ▹ φ)
        (Ξ := Head.rewrite f Ξ)
        ((rewrite f d).cast (by simp) (by cases Ξ <;> rfl))).cast
        (by simp) (by cases Ξ <;> rfl)
  | weakening (Γ := Γ) (φ := φ) (Ξ := Ξ) d =>
      (weakening (Γ := Γ.map (Rew.rewrite f ▹ ·)) (φ := Rew.rewrite f ▹ φ)
        (Ξ := Head.rewrite f Ξ) (rewrite f d)).cast
        (by simp) (by cases Ξ <;> rfl)
  | weakeningRight (φ := φ) d =>
      ((rewrite f d).weakeningRight (φ := Rew.rewrite f ▹ φ)).cast (by simp)
  | verum => verum
  | falsum => falsum
  | positiveImply (Γ := Γ) (φ := φ) (ψ := ψ) d =>
    (positiveImply (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (φ := Rew.rewrite f ▹ φ) (ψ := Rew.rewrite f ▹ ψ)
      ((rewrite f d).cast (by simp))).cast (by simp)
  | negativeImply (Γ := Γ) (Δ := Δ) (φ := φ) (ψ := ψ) dφ dψ =>
    (negativeImply (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (Δ := Δ.map (Rew.rewrite f ▹ ·)) (Ξ := Head.rewrite f Ξ)
      (φ := Rew.rewrite f ▹ φ) (ψ := Rew.rewrite f ▹ ψ)
      (rewrite f dφ).cast ((rewrite f dψ).cast (by simp))).cast (by simp)
  | positiveAnd dφ dψ => positiveAnd (rewrite f dφ) (rewrite f dψ)
  | negativeAnd (Γ := Γ) (φ := φ) (ψ := ψ) d =>
    (negativeAnd (Γ := Γ.map (Rew.rewrite f ▹ ·)) (Ξ := Head.rewrite f Ξ)
      (φ := Rew.rewrite f ▹ φ) (ψ := Rew.rewrite f ▹ ψ)
      ((rewrite f d).cast (by simp))).cast (by simp)
  | positiveOrLeft d => positiveOrLeft (rewrite f d)
  | positiveOrRight d => positiveOrRight (rewrite f d)
  | negativeOr (Γ := Γ) (φ := φ) (ψ := ψ) dφ dψ =>
    (negativeOr (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (Ξ := Head.rewrite f Ξ) (φ := Rew.rewrite f ▹ φ) (ψ := Rew.rewrite f ▹ ψ)
      ((rewrite f dφ).cast (by simp)) ((rewrite f dψ).cast (by simp))).cast (by simp)
  | positiveForall (Γ := Γ) (φ := φ) d =>
    let g : ℕ → SyntacticTerm L := &0 :>ₙ fun x ↦ Rew.shift (f x)
    (positiveForall (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (φ := Rew.rewrite (Rew.bShift ∘ f) ▹ φ) <|
      (rewrite g d).cast
        (by simp [g, Rewriting.shifts, shift_rewrite_eq])
        (by simp [g, Head.rewrite, free_rewrite_eq, Function.comp_def]))
      |>.cast (by simp) (by simp [Head.rewrite, Rew.q_rewrite])
  | negativeForall (Γ := Γ) (φ := φ) (t := t) d =>
    (negativeForall (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (Ξ := Head.rewrite f Ξ) (φ := Rew.rewrite (Rew.bShift ∘ f) ▹ φ)
      (t := Rew.rewrite f t)
      ((rewrite f d).cast (by simp [rewrite_subst_eq]))).cast (by simp [Rew.q_rewrite])
  | positiveExists (φ := φ) (t := t) d =>
    (positiveExists (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (φ := Rew.rewrite (Rew.bShift ∘ f) ▹ φ) (t := Rew.rewrite f t)
      ((rewrite f d).cast (heq := by simp [rewrite_subst_eq]))).cast
        (heq := by simp [Head.rewrite, Rew.q_rewrite])
  | negativeExists (Γ := Γ) (Ξ := Ξ) (φ := φ) d =>
    let g : ℕ → SyntacticTerm L := &0 :>ₙ fun x ↦ Rew.shift (f x)
    (negativeExists (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (Ξ := Head.rewrite f Ξ) (φ := Rew.rewrite (Rew.bShift ∘ f) ▹ φ) <|
      (rewrite g d).cast
        (by simp [g, Rewriting.shifts, free_rewrite_eq, shift_rewrite_eq, Function.comp_def])
        (by cases Ξ <;> simp [g, Head.rewrite, Head.shift, shift_rewrite_eq]))
      |>.cast (by simp [Rew.q_rewrite])

/-- Height of an LJ derivation, with initial rules at height zero (standard definition). -/
def height {Γ : Sequent L} {Ξ : Head L} : LJ.Derivation (Γ) (Ξ)→ ℕ
  | identity _ _ => 0
  | cut d₁ d₂ => max (height d₁) (height d₂) + 1
  | contraction d => height d + 1
  | weakening d => height d + 1
  | weakeningRight d => height d + 1
  | verum => 0
  | falsum => 0
  | positiveImply d => height d + 1
  | negativeImply d₁ d₂ => max (height d₁) (height d₂) + 1
  | positiveAnd d₁ d₂ => max (height d₁) (height d₂) + 1
  | negativeAnd d => height d + 1
  | positiveOrLeft d => height d + 1
  | positiveOrRight d => height d + 1
  | negativeOr d₁ d₂ => max (height d₁) (height d₂) + 1
  | positiveForall d => height d + 1
  | negativeForall d => height d + 1
  | positiveExists d => height d + 1
  | negativeExists d => height d + 1

/-- Transport along sequent equalities preserves height (routine). -/
@[simp] lemma height_cast {Γ Δ : Sequent L} {Ξ Λ : Head L}
    (d : LJ.Derivation (Γ) (Ξ)) (hΓ : Γ = Δ) (hΞ : Ξ = Λ) :
    height (d.cast hΓ hΞ) = height d := by
  subst Δ
  subst Λ
  rfl

/-- Term substitution preserves derivation height (standard syntactic property). -/
@[simp] lemma height_rewrite (f : ℕ → SyntacticTerm L) {Γ : Sequent L}
    {Ξ : Head L} (d : LJ.Derivation (Γ) (Ξ)) : height (d.rewrite f) = height d := by
  induction d generalizing f <;>
    simp only [LJ.Derivation.rewrite, height, height_cast]
  case positiveAnd a b iha ihb =>
    exact congrArg (· + 1) <| congrArg₂ max (iha f) (ihb f)
  all_goals aesop

protected def map (d : LJ.Derivation (Γ) (Ξ)) (f : ℕ → ℕ) :
    LJ.Derivation (Γ.map (Rew.rewriteMap f ▹ ·)) (Ξ.map (Rew.rewriteMap f ▹ ·)):=
  d.rewrite fun x ↦ &(f x)

protected def shift (d : LJ.Derivation (Γ) (Ξ)) : LJ.Derivation (Γ⁺) (Ξ.shift):=
  cast (d.map Nat.succ) (by rfl) (by cases Ξ <;> rfl)

def dni {φ : Propositionᵢ L} (d : LJ.Derivation (Γ) (φ)) : LJ.Derivation (Γ) ((∼∼φ : Propositionᵢ L)):=
  positiveNeg d.negativeNeg.weakeningRight

/-- Contraposition for singleton derivations (standard intuitionistic reasoning). -/
def contrapose {φ ψ : Propositionᵢ L} (d : LJ.Derivation ((Multiset.atom (φ))) (ψ)) :
    LJ.Derivation ((Multiset.atom (∼ψ))) ((∼φ : Propositionᵢ L)):=
  positiveNeg <| d.negativeNeg.weakeningRight.cast (heq := rfl)

/-- Double negation preserves derivability, by twice applying contraposition (folklore). -/
def doubleNegationMap {φ ψ : Propositionᵢ L} (d : LJ.Derivation ((Multiset.atom (φ))) (ψ)) :
    LJ.Derivation ((Multiset.atom (∼∼φ))) ((∼∼ψ : Propositionᵢ L)):= d.contrapose.contrapose

def dneOfNegative : {φ : Propositionᵢ L} → φ.IsNegative → LJ.Derivation ((Multiset.atom (∼∼φ))) (φ)
  | ⊥, _ =>
      ((positiveNeg (Γ := 0) (φ := ⊥) ((eta ⊥).cast (by simp))).negativeNeg.weakeningRight).cast
        (heq := rfl)
  | φ ⋏ ψ, h =>
    have hn : φ.IsNegative ∧ ψ.IsNegative := by simpa using h
    positiveAnd
      (cutOne (doubleNegationMap (andLeft (eta _))) (dneOfNegative hn.1))
      (cutOne (doubleNegationMap (andRight (eta _))) (dneOfNegative hn.2))
  | φ 🡒 ψ, h => by
    have ihψ := dneOfNegative (φ := ψ) (by simpa using h);
    let d₁ : LJ.Derivation ((Multiset.atom (φ)) + (Multiset.atom (φ 🡒 ψ))) (ψ):=
      negativeImply (Δ := 0) (eta φ) ((eta ψ).cast (by simp) rfl) |>.cast (heq := rfl);
    let d₂ : LJ.Derivation ((Multiset.atom (φ) + Multiset.atom (∼ψ))) ((∼(φ 🡒 ψ) : Propositionᵢ L)):=
      positiveNeg <| d₁.negativeNeg.weakeningRight.cast (heq := rfl);
    let d₃ : LJ.Derivation ((Multiset.atom (∼∼(φ 🡒 ψ)) + Multiset.atom (φ))) ((∼∼ψ : Propositionᵢ L)):=
      positiveNeg <| d₂.negativeNeg.weakeningRight.cast (heq := rfl);
    exact positiveImply (cutOne d₃ ihψ);
  | ∀¹ φ, h => positiveForall <| cutOne
      (cast (doubleNegationMap (specialize (eta (∀¹ Rewriting.shift φ)) &0))
        (by simp [Semiformulaᵢ.neg_def]) (by simp))
      (dneOfNegative (by simpa using h))
  termination_by φ _ => φ.complexity

def ofDNOfNegative {φ : Propositionᵢ L} (d : LJ.Derivation (Γ) ((∼∼φ : Propositionᵢ L)))
    (h : φ.IsNegative) : LJ.Derivation (Γ) (φ):= cutOne d (dneOfNegative h)

/-- Mutual LJ derivability from singleton antecedents. -/
abbrev InterDerivation (L : Language.{u}) (φ ψ : Propositionᵢ L) :=
  (LJ.Derivation ((Multiset.atom (φ))) (ψ)) × (LJ.Derivation ((Multiset.atom (ψ))) (φ))

namespace InterDerivation

variable {φ ψ χ φ₁ φ₂ ψ₁ ψ₂ : Propositionᵢ L}

protected def refl (φ : Propositionᵢ L) : InterDerivation L φ φ := ⟨eta φ, eta φ⟩

def symm (d : InterDerivation L φ ψ) : InterDerivation L ψ φ := ⟨d.2, d.1⟩

def trans (d₁ : InterDerivation L φ ψ) (d₂ : InterDerivation L ψ χ) :
    InterDerivation L φ χ := ⟨cutOne d₁.1 d₂.1, cutOne d₂.2 d₁.2⟩
def neg (d : InterDerivation L φ ψ) : InterDerivation L (∼φ) (∼ψ) :=
  ⟨contrapose d.2, contrapose d.1⟩

def and (dφ : InterDerivation L φ₁ φ₂) (dψ : InterDerivation L ψ₁ ψ₂) :
    InterDerivation L (φ₁ ⋏ ψ₁) (φ₂ ⋏ ψ₂) := by
  constructor
  · exact positiveAnd (cutOne (andLeft (eta _)) dφ.1) (cutOne (andRight (eta _)) dψ.1)
  · exact positiveAnd (cutOne (andLeft (eta _)) dφ.2) (cutOne (andRight (eta _)) dψ.2)

def all {φ ψ : Semipropositionᵢ L 1}
    (d : InterDerivation L (Rewriting.free φ) (Rewriting.free ψ)) :
    InterDerivation L (∀¹ φ) (∀¹ ψ) := by
  let lift : ∀ {φ ψ : Semipropositionᵢ L 1},
      (LJ.Derivation ((Multiset.atom (Rewriting.free φ))) (Rewriting.free ψ)) → LJ.Derivation ((Multiset.atom (∀¹ φ))) (∀¹ ψ):=
    fun {φ ψ} d ↦ positiveForall <| cutOne
      (cast (specialize (eta (∀¹ Rewriting.shift φ)) &0) (by simp) (by simp)) d
  exact ⟨lift d.1, lift d.2⟩

def dne (h : φ.IsNegative) : InterDerivation L (∼∼φ) φ :=
  ⟨dneOfNegative h, dni (eta φ)⟩

def iffnegOfNegIff (h : φ.IsNegative)
    (d : InterDerivation L (∼φ) ψ) : InterDerivation L φ (∼ψ) :=
  (dne h).symm.trans d.neg

end InterDerivation

end Derivation

end LJ

inductive LJ (L : Language.{u})
  | symbol

notation "𝐋𝐉¹" => LJ.symbol

notation "𝐋𝐉¹[" L "]" => LJ.symbol (L := L)

abbrev LJ.Proof (φ : Propositionᵢ L) := LJ.Derivation (0) (some φ)

instance : Entailment (LJ L) (Propositionᵢ L) where
  Entails _ φ := Nonempty (LJ.Proof φ)

namespace LJ

namespace Proof

lemma def_eq (φ : Propositionᵢ L) : (𝐋𝐉¹ ⊢ φ) = Nonempty (LJ.Derivation (0) (some φ)) := rfl

end Proof

end LJ

structure Theoryᵢ.Proof (T : Theoryᵢ L) (σ : Sentenceᵢ L) where
  axioms : Multiset (Sentenceᵢ L)
  axioms_mem : ∀ ψ ∈ axioms, ψ ∈ T
  derivation : LJ.Derivation (axioms.map Rewriting.emb) (↑σ)

instance : Entailment (Theoryᵢ L) (Sentenceᵢ L) := ⟨fun T σ ↦ Nonempty (Theoryᵢ.Proof T σ)⟩

namespace Theoryᵢ.Proof

variable {T U : Theoryᵢ L} {σ φ ψ : Sentenceᵢ L} [L.DecidableEq]

def weakening (ss : T ⊆ U) : T.Proof σ → U.Proof σ
  | ⟨Γ, hΓ, d⟩ => ⟨Γ, fun ψ hψ ↦ ss (hΓ ψ hψ), d⟩

instance : Entailment.Axiomatized (Theoryᵢ L) where
  prfAxm {T} φ h := ⟨(Multiset.atom (φ)), by simpa using AdjunctiveSet.mem_set_iff.mp h,
    LJ.Derivation.cast (LJ.Derivation.eta (φ : Propositionᵢ L)) (by simp)⟩
  weakening ss := Nonempty.map (weakening ss)

def deduct : (adjoin φ T).Proof ψ → T.Proof (φ 🡒 ψ)
  | ⟨Γ, hΓ, d⟩ =>
    ⟨Γ.filter (· ≠ φ), by
      intro θ hθ
      have hθΓ : θ ∈ Γ := (Multiset.mem_filter.mp hθ).1
      have hθφ : θ ≠ φ := (Multiset.mem_filter.mp hθ).2
      simpa [hθφ] using hΓ θ hθΓ,
    LJ.Derivation.cast (heq := by rfl) <|
      LJ.Derivation.positiveImply (φ := (φ : Propositionᵢ L)) (ψ := (ψ : Propositionᵢ L)) <|
      LJ.Derivation.contra d
        (((d.traversal.filter (· ≠ (φ : Propositionᵢ L))).cast (by
          simp [Multiset.filter_map, Rewriting.emb_injective.eq_iff])).succ
          (φ : Propositionᵢ L)) (by
        intro θ hθ
        rcases Multiset.mem_map.mp hθ with ⟨χ, hχ, rfl⟩
        by_cases h : χ = φ
        · subst χ
          simp
        · exact Multiset.mem_add.mpr <| Or.inl <|
            Multiset.mem_map_of_mem Rewriting.emb <| Multiset.mem_filter_of_mem hχ h)⟩

def deductInv : T.Proof (φ 🡒 ψ) → (adjoin φ T).Proof ψ
  | ⟨Γ, hΓ, d⟩ =>
    ⟨Γ + (Multiset.atom (φ)), by
      intro θ hθ
      rcases Multiset.mem_add.mp hθ with hθ | hθ
      · exact Set.mem_insert_of_mem φ (hΓ θ hθ)
      · exact Or.inl (by simpa using hθ),
    LJ.Derivation.cast (seq := by simp) (heq := by rfl) <| LJ.Derivation.cut
      (φ := ((φ : Propositionᵢ L) 🡒 (ψ : Propositionᵢ L)))
      (Γ := Γ.map Rewriting.emb) (Δ := (Multiset.atom ((φ : Propositionᵢ L)))) (Ξ := (ψ : Propositionᵢ L))
      (LJ.Derivation.cast d (heq := by rfl))
      (LJ.Derivation.cast (heq := rfl) <| LJ.Derivation.negativeImply
        (φ := (φ : Propositionᵢ L)) (ψ := (ψ : Propositionᵢ L))
        (Γ := (Multiset.atom ((φ : Propositionᵢ L)))) (Δ := 0) (Ξ := (ψ : Propositionᵢ L))
        (LJ.Derivation.eta (φ : Propositionᵢ L))
        (LJ.Derivation.cast (LJ.Derivation.eta (ψ : Propositionᵢ L)) (by simp) (by simp)))⟩

instance : Entailment.Deduction (Theoryᵢ L) where
  ofInsert := Nonempty.map deduct
  inv := Nonempty.map deductInv

end Theoryᵢ.Proof

end FFL.FirstOrder
end

section
/-! unit: Foundation.FirstOrder.Syntax.Classical.Rew (from Vendor/Foundation/FirstOrder/Syntax/Classical/Rew.lean) -/


section

/-!
# Rewriting Entailment

term/formula morphisms such as Rewritings, substitutions, and embs are handled by the structure
`FFL.FirstOrder.Rew`.
- `FFL.FirstOrder.Rew.rewrite f` is a Rewriting of the free variables occurring in the term by
  `f : ξ₁ → Semiterm L ξ₂ n`.
- `FFL.FirstOrder.Rew.subst v` is a substitution of the bounded variables occurring in the term by
  `v : Fin n → Semiterm L ξ n'`.
- `FFL.FirstOrder.Rew.bShift` is a transformation of the bounded variables occurring in the term by
  `#x ↦ #(Fin.succ x)`.
- `FFL.FirstOrder.Rew.shift` is a transformation of the free variables occurring in the term by
  `&x ↦ &(x + 1)`.
- `FFL.FirstOrder.Rew.emb` is a emb of the term with no free variables.

Rewritings `FFL.FirstOrder.Rew` is naturally converted to formula Rewritings by
`FFL.FirstOrder.Rew.hom`.

-/

namespace FFL

namespace FirstOrder

namespace Semiformula

universe u u₁ u₂ u₃

variable
  {L L₁ L₂ L₃ : Language}
  {ξ ξ₁ ξ₂ ξ₃ : Type*}
  {n n₁ n₂ n₃ : ℕ}

def rewAux ⦃n₁ n₂ : ℕ⦄ (ω : Rew L ξ₁ n₁ ξ₂ n₂) : Semiformula L ξ₁ n₁ → Semiformula L ξ₂ n₂
  |        ⊤ => ⊤
  |        ⊥ => ⊥
  |  rel r v => rel r (ω ∘ v)
  | nrel r v => nrel r (ω ∘ v)
  |    φ ⋏ ψ => rewAux ω φ ⋏ rewAux ω ψ
  |    φ ⋎ ψ => rewAux ω φ ⋎ rewAux ω ψ
  |     ∀¹ φ => ∀¹ rewAux ω.q φ
  |     ∃¹ φ => ∃¹ rewAux ω.q φ

lemma rewAux_neg (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformula L ξ₁ n₁) :
    rewAux ω (∼φ) = ∼rewAux ω φ :=
  by induction φ using Semiformula.rec' generalizing n₂ <;> simp [*, rewAux]

lemma ext_rewAux' {ω₁ ω₂ : Rew L ξ₁ n₁ ξ₂ n₂} (h : ω₁ = ω₂) (φ : Semiformula L ξ₁ n₁) :
    rewAux ω₁ φ = rewAux ω₂ φ := by simp [h]

def rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) : Semiformula L ξ₁ n₁ →ˡᶜ Semiformula L ξ₂ n₂ where
  toTr := rewAux ω
  map_top' := by rfl
  map_bot' := by rfl
  map_neg' := rewAux_neg ω
  map_and' := fun φ ψ ↦ rfl
  map_or' := fun φ ψ ↦ rfl
  map_imply' := fun φ ψ ↦ by simp [imp_eq, rewAux_neg, rewAux, ←neg_eq]

instance {ζ : Type*} : Rewriting L ξ (Semiformula L ξ) ζ (Semiformula L ζ) where
  app := rew
  app_all (_ _) := rfl
  app_exs (_ _) := rfl

abbrev subst {m : ℕ} (φ : Semiformula L ξ n) (v : Fin n → Semiterm L ξ m) : Semiformula L ξ m :=
  Rewriting.subst φ v

@[coe] abbrev emb {o : Type*} [IsEmpty o] (φ : Semiformula L o n) : Semiformula L ξ n :=
  Rewriting.emb φ

abbrev free (φ : Semiproposition L (n + 1)) : Semiproposition L n := Rewriting.free φ

abbrev shift (φ : Semiproposition L n) : Semiproposition L n := Rewriting.shift φ

lemma rew_rel (ω : Rew L ξ₁ n₁ ξ₂ n₂) {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω ▹ rel r v = rel r fun i ↦ ω (v i) := rfl

lemma rew_nrel (ω : Rew L ξ₁ n₁ ξ₂ n₂) {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω ▹ nrel r v = nrel r fun i ↦ ω (v i) := rfl

@[simp] lemma rew_rel_eq_comp (ω : Rew L ξ₁ n₁ ξ₂ n₂) {k} {r : L.Rel k}
    {v : Fin k → Semiterm L ξ₁ n₁} :
    ω ▹ rel r v = rel r (ω ∘ v) := rfl

@[simp] lemma rew_nrel_eq_comp (ω : Rew L ξ₁ n₁ ξ₂ n₂) {k} {r : L.Rel k}
    {v : Fin k → Semiterm L ξ₁ n₁} :
    ω ▹ nrel r v = nrel r (ω ∘ v) := rfl

@[simp] lemma rew_rel0 (ω : Rew L ξ₁ n₁ ξ₂ n₂) {r : L.Rel 0} {v : Fin 0 → Semiterm L ξ₁ n₁} :
    ω ▹ rel r v = rel r ![] := by simp [Matrix.empty_eq]

@[simp] lemma rew_rel1 (ω : Rew L ξ₁ n₁ ξ₂ n₂) {r : L.Rel 1} {t : Semiterm L ξ₁ n₁} :
    ω ▹ rel r ![t] = rel r ![ω t] := by simp

@[simp] lemma rew_rel2 (ω : Rew L ξ₁ n₁ ξ₂ n₂) {r : L.Rel 2} {t₁ t₂ : Semiterm L ξ₁ n₁} :
    ω ▹ rel r ![t₁, t₂] = rel r ![ω t₁, ω t₂] := by simp

@[simp] lemma rew_rel3 (ω : Rew L ξ₁ n₁ ξ₂ n₂) {r : L.Rel 3} {t₁ t₂ t₃ : Semiterm L ξ₁ n₁} :
    ω ▹ rel r ![t₁, t₂, t₃] = rel r ![ω t₁, ω t₂, ω t₃] := by simp

@[simp] lemma rew_nrel0 (ω : Rew L ξ₁ n₁ ξ₂ n₂) {r : L.Rel 0} {v : Fin 0 → Semiterm L ξ₁ n₁} :
    ω ▹ nrel r v = nrel r ![] := by simp [Matrix.empty_eq]

@[simp] lemma rew_nrel1 (ω : Rew L ξ₁ n₁ ξ₂ n₂) {r : L.Rel 1} {t : Semiterm L ξ₁ n₁} :
    ω ▹ nrel r ![t] = nrel r ![ω t] := by simp

@[simp] lemma rew_nrel2 (ω : Rew L ξ₁ n₁ ξ₂ n₂) {r : L.Rel 2} {t₁ t₂ : Semiterm L ξ₁ n₁} :
    ω ▹ nrel r ![t₁, t₂] = nrel r ![ω t₁, ω t₂] := by simp

@[simp] lemma rew_nrel3 (ω : Rew L ξ₁ n₁ ξ₂ n₂) {r : L.Rel 3} {t₁ t₂ t₃ : Semiterm L ξ₁ n₁} :
    ω ▹ nrel r ![t₁, t₂, t₃] = nrel r ![ω t₁, ω t₂, ω t₃] := by simp

private lemma map_inj {n₁ n₂ : ℕ} {b : Fin n₁ → Fin n₂} {f : ξ₁ → ξ₂}
    (hb : Function.Injective b) (hf : Function.Injective f) :
    Function.Injective fun φ : Semiformula L ξ₁ n₁ ↦ @Rew.map L ξ₁ ξ₂ n₁ n₂ b f ▹ φ
  | rel r v => fun φ ↦
    match φ with
    | rel s w => by
      simp only [rew_rel, rel.injEq, and_imp]
      rintro rfl; simp only [heq_eq_eq, true_and]; rintro rfl h; simp only [true_and]
      funext i; exact Rew.map_inj hb hf (congr_fun h i)
    | nrel _ _ | ⊤ | ⊥ | _ ⋏ _ | _ ⋎ _ | ∀¹ _ | ∃¹ _ => by simp
  | nrel r v => fun φ ↦
    match φ with
    | nrel s w => by
      simp only [rew_nrel, nrel.injEq, and_imp]
      rintro rfl; simp only [heq_eq_eq, true_and]; rintro rfl h; simp only [true_and]
      funext i; exact Rew.map_inj hb hf (congr_fun h i)
     | rel _ _ | ⊤ | ⊥ | _ ⋏ _ | _ ⋎ _ | ∀¹ _ | ∃¹ _ => by simp
  | ⊤ => by intro φ; cases φ using cases' <;> simp
  | ⊥ => by intro φ; cases φ using cases' <;> simp
  | φ ⋏ ψ => fun χ ↦
    match χ with
    | _ ⋏ _ => by
      simp only [LogicalConnective.HomClass.map_and, and_inj, and_imp]
      intro hp hq; exact ⟨map_inj hb hf hp, map_inj hb hf hq⟩
    | rel _ _ | nrel _ _ | ⊤ | ⊥ | _ ⋎ _ | ∀¹ _ | ∃¹ _ => by simp
  | φ ⋎ ψ => fun χ ↦
    match χ with
    | _ ⋎ _ => by
      simp only [LogicalConnective.HomClass.map_or, or_inj, and_imp]
      intro hp hq; exact ⟨map_inj hb hf hp, map_inj hb hf hq⟩
    | rel _ _ | nrel _ _ | ⊤ | ⊥ | _ ⋏ _ | ∀¹ _ | ∃¹ _ => by simp
  | ∀¹ φ => fun ψ ↦
    match ψ with
    | ∀¹ _ => by
      simp only [Rewriting.app_all, Rew.q_map, Nat.succ_eq_add_one, all_inj]
      exact fun h ↦ map_inj (b := 0 :> Fin.succ ∘ b)
        (Matrix.injective_vecCons ((Fin.succ_injective _).comp hb)
            (fun _ ↦ (Fin.succ_ne_zero _).symm)) hf h
    | rel _ _ | nrel _ _ | ⊤ | ⊥ | _ ⋏ _ | _ ⋎ _ | ∃¹ _ => by simp
  | ∃¹ φ => fun ψ ↦
    match ψ with
    | ∃¹ _ => by
      simp only [Rewriting.app_exs, Rew.q_map, Nat.succ_eq_add_one, exs_inj]
      exact fun h ↦ map_inj (b := 0 :> Fin.succ ∘ b)
        (Matrix.injective_vecCons ((Fin.succ_injective _).comp hb)
            (fun _ ↦ (Fin.succ_ne_zero _).symm)) hf h
    | rel _ _ | nrel _ _ | ⊤ | ⊥ | _ ⋏ _ | _ ⋎ _ | ∀¹ _ => by simp

instance : ReflectiveRewriting L ξ (Semiformula L ξ) where
  id_app (φ) := by induction φ using rec' <;> simp [*, Function.comp_def]

instance :
    TransitiveRewriting L ξ₁ (Semiformula L ξ₁) ξ₂ (Semiformula L ξ₂) ξ₃ (Semiformula L ξ₃) where
  comp_app {n₁ n₂ n₃ ω₁₂ ω₂₃ φ} := by
    induction φ using rec' generalizing n₂ n₃ <;>
      simp [Rew.comp_app, Rew.q_comp, *, Function.comp_def]

instance {ζ : Type*} : InjMapRewriting L ξ (Semiformula L ξ) ζ (Semiformula L ζ) where
  smul_map_injective := map_inj

instance : LawfulSyntacticRewriting L (Semiproposition L) where

@[simp] lemma complexity_rew (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformula L ξ₁ n₁) :
    (ω ▹ φ).complexity = φ.complexity := by
  induction φ using Semiformula.rec' generalizing n₂ <;> simp [*]

section

variable (ω : Rew L ξ₁ n₁ ξ₂ n₂)

@[simp] lemma eq_top_iff {φ : Semiformula L ξ₁ n₁} : ω ▹ φ = (⊤ : Semiformula L ξ₂ n₂) ↔ φ = ⊤ := by
  cases φ using Semiformula.rec' <;> simp

@[simp] lemma eq_bot_iff {φ : Semiformula L ξ₁ n₁} : ω ▹ φ = (⊥ : Semiformula L ξ₂ n₂) ↔ φ = ⊥ := by
  cases φ using Semiformula.rec' <;> simp

lemma eq_rel_iff {φ : Semiformula L ξ₁ n₁} {k} {r : L.Rel k} {v} :
    ω ▹ φ = Semiformula.rel r v ↔ ∃ v', ω ∘ v' = v ∧ φ = Semiformula.rel r v' := by
  match φ with
  | rel (arity := k') r' v' =>
    simp only [rew_rel, rel.injEq]
    by_cases hk : k' = k <;> simp [hk]; rcases hk with rfl; simp
    by_cases hr : r' = r <;> simp [hr, funext_iff]
  | nrel _ _ | ⊤ | ⊥ | _ ⋏ _ | _ ⋎ _ | ∀¹ _ | ∃¹ _ => simp

lemma eq_nrel_iff {φ : Semiformula L ξ₁ n₁} {k} {r : L.Rel k} {v} :
    ω ▹ φ = Semiformula.nrel r v ↔ ∃ v', ω ∘ v' = v ∧ φ = Semiformula.nrel r v' := by
  match φ with
  | nrel (arity := k') r' v' =>
    simp only [rew_nrel]
    by_cases hk : k' = k <;> simp [hk]; rcases hk with rfl; simp
    by_cases hr : r' = r <;> simp [hr, funext_iff]
  | rel _ _ | ⊤ | ⊥ | _ ⋏ _ | _ ⋎ _ | ∀¹ _ | ∃¹ _ => simp

@[simp] lemma eq_and_iff {φ : Semiformula L ξ₁ n₁} {ψ₁ ψ₂ : Semiformula L ξ₂ n₂} :
    ω ▹ φ = ψ₁ ⋏ ψ₂ ↔ ∃ φ₁ φ₂ : Semiformula L ξ₁ n₁, ω ▹ φ₁ = ψ₁ ∧ ω ▹ φ₂ = ψ₂ ∧ φ = φ₁ ⋏ φ₂ := by
  cases φ using Semiformula.rec' <;> simp

@[simp] lemma eq_or_iff {φ : Semiformula L ξ₁ n₁} {ψ₁ ψ₂ : Semiformula L ξ₂ n₂} :
    ω ▹ φ = ψ₁ ⋎ ψ₂ ↔ ∃ φ₁ φ₂ : Semiformula L ξ₁ n₁, ω ▹ φ₁ = ψ₁ ∧ ω ▹ φ₂ = ψ₂ ∧ φ = φ₁ ⋎ φ₂ := by
  cases φ using Semiformula.rec' <;> simp

lemma eq_all_iff {φ : Semiformula L ξ₁ n₁} {ψ : Semiformula L ξ₂ (n₂ + 1)} :
    ω ▹ φ = ∀¹ ψ ↔ ∃ φ' : Semiformula L ξ₁ (n₁ + 1), ω.q ▹ φ' = ψ ∧ φ = ∀¹ φ' := by
  cases φ using Semiformula.rec' <;> simp

lemma eq_exs_iff {φ : Semiformula L ξ₁ n₁} {ψ : Semiformula L ξ₂ (n₂ + 1)} :
    ω ▹ φ = ∃¹ ψ ↔ ∃ φ' : Semiformula L ξ₁ (n₁ + 1), ω.q ▹ φ' = ψ ∧ φ = ∃¹ φ' := by
  cases φ using Semiformula.rec' <;> simp

@[simp] lemma eq_neg_iff {φ : Semiformula L ξ₁ n₁} {ψ₁ ψ₂ : Semiformula L ξ₂ n₂} :
    ω ▹ φ = ψ₁ 🡒 ψ₂ ↔ ∃ φ₁ φ₂ : Semiformula L ξ₁ n₁, ω ▹ φ₁ = ψ₁ ∧ ω ▹ φ₂ = ψ₂ ∧ φ = φ₁ 🡒 φ₂ := by
  simp only [imp_eq, eq_or_iff, exists_and_left]; constructor
  · rintro ⟨φ₁, hp₁, ψ₂, rfl, rfl⟩; exact ⟨∼φ₁, by simp [hp₁]⟩
  · rintro ⟨φ₁, rfl, φ₂, rfl, rfl⟩; exact ⟨∼φ₁, by simp, φ₂, by simp⟩

lemma eq_ball_iff {φ : Semiformula L ξ₁ n₁} {ψ₁ ψ₂ : Semiformula L ξ₂ (n₂ + 1)} :
    (ω ▹ φ = ∀¹[ψ₁] ψ₂) ↔
      ∃ φ₁ φ₂ : Semiformula L ξ₁ (n₁ + 1), ω.q ▹ φ₁ = ψ₁ ∧ ω.q ▹ φ₂ = ψ₂ ∧ φ = ∀¹[φ₁] φ₂ := by
  simp only [ball, eq_all_iff, eq_neg_iff, exists_and_left]; constructor
  · rintro ⟨φ', ⟨φ₁, rfl, φ₂, rfl, rfl⟩, rfl⟩; exact ⟨φ₁, rfl, φ₂, rfl, rfl⟩
  · rintro ⟨φ₁, rfl, φ₂, rfl, rfl⟩; simp

lemma eq_bexs_iff {φ : Semiformula L ξ₁ n₁} {ψ₁ ψ₂ : Semiformula L ξ₂ (n₂ + 1)} :
    (ω ▹ φ = ∃¹[ψ₁] ψ₂) ↔
      ∃ φ₁ φ₂ : Semiformula L ξ₁ (n₁ + 1), ω.q ▹ φ₁ = ψ₁ ∧ ω.q ▹ φ₂ = ψ₂ ∧ φ = ∃¹[φ₁] φ₂ := by
  simp only [bexs, eq_exs_iff, eq_and_iff, exists_and_left]; constructor
  · rintro ⟨φ', ⟨φ₁, rfl, φ₂, rfl, rfl⟩, rfl⟩; exact ⟨φ₁, rfl, φ₂, rfl, rfl⟩
  · rintro ⟨φ₁, rfl, φ₂, rfl, rfl⟩; simp

end

instance : Coe (Semisentence L n) (Semiproposition L n) := ⟨Rewriting.emb (ξ := ℕ)⟩

@[simp] lemma coe_inj (σ π : Semisentence L n) : (σ : Semiproposition L n) = π ↔ σ = π :=
  Rewriting.emb_injective.eq_iff

lemma coe_rel {ο : Type*} [IsEmpty ο] {k : ℕ} (R : L.Rel k) (v : Fin k → Semiterm L ο n) :
    (Rewriting.emb (rel R v) : Semiformula L ξ n) = (rel R fun i ↦ Rew.emb (v i)) := by rfl

lemma coe_nrel {ο : Type*} [IsEmpty ο] {k : ℕ} (R : L.Rel k) (v : Fin k → Semiterm L ο n) :
    (Rewriting.emb (nrel R v) : Semiformula L ξ n) = (nrel R fun i ↦ Rew.emb (v i)) := by rfl

lemma coe_subst_eq_subst_coe {k : ℕ} (φ : Semisentence L k) (v : Fin k → ClosedSemiterm L n) :
    (↑(φ ⇜ v) : Semiproposition L n) =
        (↑φ : Semiproposition L k)⇜(fun i ↦ (↑(v i) : Semiterm L ℕ n)) :=
  Rewriting.emb_subst_eq_subst_emb φ v

lemma coe_subst_eq_subst_coe₁ (φ : Semisentence L 1) (t : ClosedSemiterm L n) :
    (↑((φ ⇜ ![t])) : Semiproposition L n) = ((↑φ : Semiproposition L 1) ⇜ ![(↑t : Semiterm L ℕ n)]) :=
  Rewriting.emb_subst_eq_subst_coe₁ φ t

@[elab_as_elim]
def formulaRec {C : Proposition L → Sort _}
  (verum : C ⊤)
  (falsum : C ⊥)
  (rel : ∀ {l : ℕ} (r : L.Rel l) (v : Fin l → SyntacticTerm L), C (rel r v))
  (nrel : ∀ {l : ℕ} (r : L.Rel l) (v : Fin l → SyntacticTerm L), C (nrel r v))
  (and : ∀ (φ ψ : Proposition L), C φ → C ψ → C (φ ⋏ ψ))
  (or : ∀ (φ ψ : Proposition L), C φ → C ψ → C (φ ⋎ ψ))
  (all : ∀ (φ : Semiproposition L 1), C (Rewriting.free φ) → C (∀¹ φ))
  (ex : ∀ (φ : Semiproposition L 1), C (Rewriting.free φ) → C (∃¹ φ)) :
    ∀ (φ : Proposition L), C φ
  | ⊤ => verum
  | ⊥ => falsum
  | .rel r v => rel r v
  | .nrel r v => nrel r v
  | φ ⋏ ψ => and φ ψ (formulaRec verum falsum rel nrel and or all ex φ)
      (formulaRec verum falsum rel nrel and or all ex ψ)
  | φ ⋎ ψ => or φ ψ  (formulaRec verum falsum rel nrel and or all ex φ)
      (formulaRec verum falsum rel nrel and or all ex ψ)
  | ∀¹ φ => all φ   (formulaRec verum falsum rel nrel and or all ex (Rewriting.free φ))
  | ∃¹ φ => ex φ    (formulaRec verum falsum rel nrel and or all ex (Rewriting.free φ))
  termination_by φ => φ.complexity

lemma fvar?_rew [DecidableEq ξ₁] [DecidableEq ξ₂]
    {φ : Semiformula L ξ₁ n₁} {ω : Rew L ξ₁ n₁ ξ₂ n₂}
    {x} (h : (ω ▹ φ).FVar? x) :
    (∃ i : Fin n₁, (ω #i).FVar? x) ∨ (∃ z : ξ₁, φ.FVar? z ∧ (ω &z).FVar? x) := by
  induction φ using rec' generalizing n₂
  case hverum => simp [FVar?] at h
  case hfalsum => simp [FVar?] at h
  case hrel n k r v =>
    have : ∃ i, (ω (v i)).FVar? x := by simpa [rew_rel, fvar?_rel] using h
    rcases this with ⟨i, hi⟩
    rcases Semiterm.fvar?_rew hi with (h | ⟨z, hi, hz⟩)
    · left; exact h
    · right; exact ⟨z, by simpa using ⟨i, hi⟩, hz⟩
  case hnrel n k r v =>
    have : ∃ i, (ω (v i)).FVar? x := by simpa [rew_nrel, fvar?_rel] using h
    rcases this with ⟨i, hi⟩
    rcases Semiterm.fvar?_rew hi with (h | ⟨z, hi, hz⟩)
    · left; exact h
    · right; exact ⟨z, by simpa using ⟨i, hi⟩, hz⟩
  case hand n φ ψ ihp ihq =>
    have : (ω ▹ φ).FVar? x ∨ (ω ▹ ψ).FVar? x := by simpa using h
    rcases this with (h | h)
    · rcases ihp h with (h | ⟨z, hi, hz⟩)
      · exact .inl h
      · exact .inr ⟨z, by simp [hi], hz⟩
    · rcases ihq h with (h | ⟨z, hi, hz⟩)
      · exact .inl h
      · exact .inr ⟨z, by simp [hi], hz⟩
  case hor n φ ψ ihp ihq =>
    have : (ω ▹ φ).FVar? x ∨ (ω ▹ ψ).FVar? x := by simpa using h
    rcases this with (h | h)
    · rcases ihp h with (h | ⟨z, hi, hz⟩)
      · exact .inl h
      · exact .inr ⟨z, by simp [hi], hz⟩
    · rcases ihq h with (h | ⟨z, hi, hz⟩)
      · exact .inl h
      · exact .inr ⟨z, by simp [hi], hz⟩
  case hall n φ ihp =>
    have : (Rew.bind (#0 :> fun i ↦ Rew.bShift (ω #i)) (fun z ↦ Rew.bShift (ω &z)) ▹ φ).FVar? x := h
    rcases ihp this with (⟨z, hz⟩ | ⟨z, hz⟩)
    · cases z using Fin.cases
      case zero => simp at hz
      case succ i =>
        have : (ω #i).FVar? x := by simpa using hz
        exact .inl ⟨i, this⟩
    · have : φ.FVar? z ∧ (ω &z).FVar? x := by simpa using hz
      exact .inr ⟨z, this⟩
  case hexs n φ ihp =>
    have : (Rew.bind (#0 :> fun i ↦ Rew.bShift (ω #i)) (fun z ↦ Rew.bShift (ω &z)) ▹ φ).FVar? x := h
    rcases ihp this with (⟨z, hz⟩ | ⟨z, hz⟩)
    · cases z using Fin.cases
      case zero => simp at hz
      case succ i =>
        have : (ω #i).FVar? x := by simpa using hz
        left; exact ⟨i, this⟩
    · have : φ.FVar? z ∧ (ω &z).FVar? x := by simpa using hz
      right; exact ⟨z, this⟩

@[simp] lemma freeVariables_emb [DecidableEq ξ] {ο : Type*} [IsEmpty ο] (φ : Semiformula L ο n) :
    (Rewriting.emb φ : Semiformula L ξ n).freeVariables = ∅ := by
  ext x
  suffices x ∉ (Rewriting.emb φ : Semiformula L ξ n).freeVariables by simpa using this
  intro hx
  rcases fvar?_rew hx with (⟨i, hi⟩ | ⟨z, _⟩)
  · simp at hi
  · exact IsEmpty.elim inferInstance z

lemma freeVariables_eq_empty_of_shift_eq {φ : Semiformula L ℕ n} (h : Rewriting.shift φ = φ) :
    φ.freeVariables = ∅ := by
  classical
  by_contra hne;
  have hex : ∃ x, φ.FVar? x := Finset.nonempty_iff_ne_empty.mpr hne;
  have hx : (Rewriting.shift φ).FVar? (Nat.find hex) := by rw [h]; exact Nat.find_spec hex;
  rcases fvar?_rew hx with ⟨i, hi⟩ | ⟨z, hz, hzx⟩;
  · simp at hi;
  · simp at hzx;
    exact Nat.find_min hex (by omega) hz;

lemma rew_eq_of_funEqOn [DecidableEq ξ₁] {ω₁ ω₂ : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformula L ξ₁ n₁}
  (hb : ∀ x, ω₁ #x = ω₂ #x)
  (hf : Function.funEqOn φ.FVar? (ω₁ ∘ Semiterm.fvar) (ω₂ ∘ Semiterm.fvar)) :
    ω₁ ▹ φ = ω₂ ▹ φ := by
  induction φ using rec' generalizing n₂
  case hverum => simp
  case hfalsum => simp
  case hrel =>
    simp only [rew_rel, rel.injEq, heq_eq_eq, true_and]
    funext i
    exact Semiterm.rew_eq_of_funEqOn _ _ _ hb
      (hf.of_subset fun x hx ↦ fvar?_rel.mpr ⟨i, hx⟩)
  case hnrel =>
    simp only [rew_nrel, nrel.injEq, heq_eq_eq, true_and]
    funext i
    exact Semiterm.rew_eq_of_funEqOn _ _ _ hb
      (hf.of_subset fun x hx ↦ fvar?_nrel.mpr ⟨i, hx⟩)
  case hand ihp ihq =>
    simp only [LogicalConnective.HomClass.map_and, and_inj]
    exact ⟨ihp hb (hf.of_subset fun x hx ↦ by simp [hx]),
        ihq hb (hf.of_subset fun x hx ↦ by simp [hx])⟩
  case hor ihp ihq =>
    simp only [LogicalConnective.HomClass.map_or, or_inj]
    exact ⟨ihp hb (hf.of_subset fun x hx ↦ by simp [hx]),
        ihq hb (hf.of_subset fun x hx ↦ by simp [hx])⟩
  case hall ih =>
    simp only [Rewriting.app_all, all_inj]
    exact ih (fun x ↦ by cases x using Fin.cases <;> simp [hb])
        (fun x hx ↦ by simpa using congr_arg _ (hf x hx))
  case hexs ih =>
    simp only [Rewriting.app_exs, exs_inj]
    exact ih (fun x ↦ by cases x using Fin.cases <;> simp [hb])
        (fun x hx ↦ by simpa using congr_arg _ (hf x hx))

lemma rew_eq_of_funEqOn₀ [DecidableEq ξ₁] {ω₁ ω₂ : Rew L ξ₁ 0 ξ₂ n₂} {φ : Semiformula L ξ₁ 0}
    (hf : Function.funEqOn (φ.FVar?) (ω₁ ∘ Semiterm.fvar) (ω₂ ∘ Semiterm.fvar)) : ω₁ ▹ φ = ω₂ ▹ φ :=
  rew_eq_of_funEqOn (fun x ↦ Fin.elim0 x) hf

lemma rew_eq_self_of [DecidableEq ξ] {ω : Rew L ξ n ξ n} {φ : Semiformula L ξ n}
  (hb : ∀ x, ω #x = #x) (hf : ∀ x, φ.FVar? x → ω &x = &x) :
    ω ▹ φ = φ := by
  suffices ω ▹ φ = Rew.id ▹ φ by rwa [ReflectiveRewriting.id_app] at this
  apply rew_eq_of_funEqOn
  · intro x; simpa using hb x
  · intro x hx; simp [hf x hx]

@[simp] lemma ex_ne_subst (φ : Semiformula L ξ 1) (t) : (φ ⇜ ![t]) ≠ ∃¹ φ :=
  ne_of_ne_complexity (by simp)

section univCl

@[simp] lemma fvSup_sentence (σ : Semisentence L n) : (Rewriting.emb σ).fvSup = 0 := by
    induction σ using rec' <;> simp [fvSup, -rew_rel_eq_comp, -rew_nrel_eq_comp]

private lemma not_fvar?_fixitr_fvSup (φ : Proposition L) {x : ℕ} :
    ¬(Rew.fixitr 0 φ.fvSup ▹ φ).FVar? x := by
  rw [Rew.eq_bind (Rew.fixitr 0 φ.fvSup)]
  simp only [Function.comp_def, Rew.fixitr_bvar, Rew.fixitr_fvar, Fin.natAdd_mk, zero_add]
  intro h
  rcases fvar?_rew h with (⟨z, hz⟩ | ⟨z, hz, hx⟩)
  · simp at hz
  · have : z < φ.fvSup := lt_fvSup_of_fvar? hz
    simp [this] at hx

@[simp] lemma subst_comp_fixitr_eq_map (φ : Proposition L) (f : ℕ → SyntacticTerm L) :
    (Rew.fixitr 0 φ.fvSup ▹ φ)⇜(fun x ↦ f x) = Rew.rewrite f ▹ φ := by
  unfold Rewriting.subst; rw [← TransitiveRewriting.comp_app]
  apply rew_eq_of_funEqOn
  · simp
  · intro x hx
    simp [Rew.comp_app, Rew.fixitr_fvar, Semiformula.lt_fvSup_of_fvar? hx]

@[simp] lemma subst_comp_fixitr (φ : Proposition L) :
    (Rew.fixitr 0 φ.fvSup ▹ φ)⇜(fun x ↦ (&x : SyntacticTerm L)) = φ := by
  unfold Rewriting.subst; rw [← TransitiveRewriting.comp_app]
  apply rew_eq_self_of
  · simp
  · intro x hx
    simp [Rew.comp_app, Rew.fixitr_fvar, Semiformula.lt_fvSup_of_fvar? hx]

def univCl' (φ : Proposition L) : Proposition L := ∀¹* (@Rew.fixitr L 0 φ.fvSup ▹ φ)

@[simp] lemma rew_univCl' (φ : Proposition L) (ω : SyntacticRew L 0 0) :
    ω ▹ φ.univCl' = φ.univCl' :=
  rew_eq_self_of (by simp) (by simp [univCl', not_fvar?_fixitr_fvSup])

lemma univCl'_eq_self_of (φ : Proposition L) (h : φ.freeVariables = ∅) : φ.univCl' = φ := by
  have : φ.fvSup = 0 := by simp [fvSup, h]
  simp only [univCl']; rw [this]; simp

@[simp] lemma senetnce_univCl'_eq_self (σ : Sentence L) :
    (σ : Proposition L).univCl' = σ := univCl'_eq_self_of _ (by simp)

@[simp] lemma fvarList_univCl' (φ : Proposition L) : φ.univCl'.freeVariables = ∅ := by
  ext x
  suffices x ∉ φ.univCl'.freeVariables by simpa
  simpa [univCl'] using not_fvar?_fixitr_fvSup φ

@[simp] lemma univCl'_univCl'_eq_univCl' (φ : Proposition L) :
    φ.univCl'.univCl' = φ.univCl' :=
  univCl'_eq_self_of φ.univCl' (by simp)

def toEmpty [DecidableEq ξ] {n : ℕ} :
    (φ : Semiformula L ξ n) → φ.freeVariables = ∅ → Semisentence L n
  |  rel R v, h => rel R fun i ↦ (v i).toEmpty <| by
    revert i; simpa [freeVariables_rel, Finset.biUnion_eq_empty] using h
  | nrel R v, h => nrel R fun i ↦ (v i).toEmpty <| by
    revert i; simpa [freeVariables_nrel, Finset.biUnion_eq_empty] using h
  |        ⊤, _ => ⊤
  |        ⊥, _ => ⊥
  |    φ ⋏ ψ, h =>
    φ.toEmpty (by simp [show φ.freeVariables = ∅ ∧ ψ.freeVariables = ∅ by
      simpa [Finset.union_eq_empty] using h]) ⋏
    ψ.toEmpty (by simp [show φ.freeVariables = ∅ ∧ ψ.freeVariables = ∅ by
      simpa [Finset.union_eq_empty] using h])
  |    φ ⋎ ψ, h =>
    φ.toEmpty (by simp [show φ.freeVariables = ∅ ∧ ψ.freeVariables = ∅ by
      simpa [Finset.union_eq_empty] using h]) ⋎
    ψ.toEmpty (by simp [show φ.freeVariables = ∅ ∧ ψ.freeVariables = ∅ by
      simpa [Finset.union_eq_empty] using h])
  |     ∀¹ φ, h => ∀¹ φ.toEmpty (by simpa using h)
  |     ∃¹ φ, h => ∃¹ φ.toEmpty (by simpa using h)

@[simp] lemma emb_toEmpty [DecidableEq ξ] (φ : Semiformula L ξ n) (hp : φ.freeVariables = ∅) :
    Rewriting.emb (φ.toEmpty hp) = φ := by
  induction φ using rec' with
  | hall φ ih => simp only [toEmpty, Rewriting.app_all, Rew.q_emb]; congr 1; exact ih hp
  | hexs φ ih => simp only [toEmpty, Rewriting.app_exs, Rew.q_emb]; congr 1; exact ih hp
  | _ => simp [toEmpty, Function.comp_def, *]

@[simp] lemma toEmpty_emb [DecidableEq ξ] (φ : Semisentence L n) :
    (Rewriting.emb φ : Semiformula L ξ n).toEmpty (by simp) = φ := by
  induction φ using rec' <;> simp [toEmpty, *]

@[simp] lemma toEmpty_verum [DecidableEq ξ] : (⊤ : Semiformula L ξ n).toEmpty (by simp) = ⊤ := rfl

@[simp] lemma toEmpty_falsum [DecidableEq ξ] : (⊥ : Semiformula L ξ n).toEmpty (by simp) = ⊥ := rfl

@[simp] lemma toEmpty_and [DecidableEq ξ] (φ ψ : Semiformula L ξ n) (h) :
    (φ ⋏ ψ).toEmpty h = φ.toEmpty (by simp [by simpa [Finset.union_eq_empty] using h]) ⋏
        ψ.toEmpty (by simp [by simpa [Finset.union_eq_empty] using h]) := rfl

@[simp] lemma toEmpty_or [DecidableEq ξ] (φ ψ : Semiformula L ξ n) (h) :
    (φ ⋎ ψ).toEmpty h = φ.toEmpty (by simp [by simpa [Finset.union_eq_empty] using h]) ⋎
        ψ.toEmpty (by simp [by simpa [Finset.union_eq_empty] using h]) := rfl

@[simp] lemma toEmpty_all [DecidableEq ξ] (φ : Semiformula L ξ (n + 1)) (h) :
    (∀¹ φ).toEmpty h = ∀¹ (φ.toEmpty (by simpa using h)) := rfl

@[simp] lemma toEmpty_ex [DecidableEq ξ] (φ : Semiformula L ξ (n + 1)) (h) :
    (∃¹ φ).toEmpty h = ∃¹ (φ.toEmpty (by simpa using h)) := rfl

/-- An universal closure of formula -/
def univCl (φ : Proposition L) : Sentence L := φ.univCl'.toEmpty (by simp)

@[simp] lemma coe_univCl_eq_univCl' (φ : Proposition L) :
    (φ.univCl : Proposition L) = φ.univCl' := by simp [univCl]

@[simp] lemma univCl_coe_sentence (σ : Sentence L) : univCl (↑σ : Proposition L) = σ := by
  unfold univCl
  refine (Semiformula.coe_inj _ _).mp ?_
  rw [emb_toEmpty]
  simp

def toEmpty' [DecidableEq ξ] {n : ℕ} (φ : Semiformula L ξ n) : Semisentence L n :=
  if h : φ.freeVariables = ∅ then φ.toEmpty h else ⊥

@[simp] lemma toEmpty'_coe [DecidableEq ξ] {n : ℕ} {φ : Semisentence L n} :
    (Rewriting.emb φ : Semiformula L ξ n).toEmpty' = φ := by
  simp [toEmpty']

end univCl

section lMap

variable {L : Language.{u}} {L₁ : Language.{u₁}} {L₂ : Language.{u₂}} {L₃ : Language.{u₃}}
    {ξ : Type*} {Φ : L₁ →ᵥ L₂}

lemma lMap_bind (b : Fin n₁ → Semiterm L₁ ξ₂ n₂) (e : ξ₁ → Semiterm L₁ ξ₂ n₂)
    (φ : Semiformula L₁ ξ₁ n₁) :
    lMap Φ (Rew.bind b e ▹ φ) =
        Rew.bind (Semiterm.lMap Φ ∘ b) (Semiterm.lMap Φ ∘ e) ▹ (lMap Φ φ) := by
  induction φ using rec' generalizing ξ₂ n₂ <;>
  simp [*, lMap_rel, lMap_nrel, Semiterm.lMap_bind, Rew.q_bind, Matrix.comp_vecCons',
      Semiterm.lMap_bShift, Function.comp_def]

lemma lMap_map (b : Fin n₁ → Fin n₂) (e : ξ₁ → ξ₂) (φ : Semiformula L₁ ξ₁ n₁) :
    lMap Φ (Rew.map (L := L₁) b e ▹ φ) = Rew.map (L := L₂) b e ▹ lMap Φ φ := lMap_bind _ _ _

lemma lMap_rewrite (f : ξ₁ → Semiterm L₁ ξ₂ n) (φ : Semiformula L₁ ξ₁ n) :
    lMap Φ (Rew.rewrite f ▹ φ) = Rew.rewrite (Semiterm.lMap Φ ∘ f) ▹ lMap Φ φ := by
  simp [Rew.rewrite, lMap_bind, Function.comp_def]

lemma lMap_subst {k : ℕ} (w : Fin k → Semiterm L₁ ξ n) (φ : Semiformula L₁ ξ k) :
    lMap Φ (φ ⇜ w) = (lMap Φ φ)⇜(Semiterm.lMap Φ ∘ w) := lMap_bind _ _ _

lemma lMap_shift (φ : Semiproposition L₁ n) :
    lMap Φ (@Rew.shift L₁ n ▹ φ) = @Rew.shift L₂ n ▹ lMap Φ φ := lMap_bind _ _ _

lemma lMap_free (φ : Semiproposition L₁ (n + 1)) :
    lMap Φ (@Rew.free L₁ n ▹ φ) = @Rew.free L₂ n ▹ lMap Φ φ := by
  simp [Rew.free, lMap_bind, Function.comp_def, Matrix.comp_vecConsLast]

lemma lMap_fix (φ : Semiproposition L₁ n) :
    lMap Φ (@Rew.fix L₁ n ▹ φ) = @Rew.fix L₂ n ▹ lMap Φ φ := by
  simp only [Rew.fix, lMap_bind, Function.comp_def, Semiterm.lMap_bvar]
  congr; { funext x; cases x <;> simp }

lemma lMap_emb {ο : Type _} [IsEmpty ο] (φ : Semiformula L₁ ο n) :
    (lMap Φ (Rewriting.emb φ : Semiformula L₁ ξ n)) = Rewriting.emb (lMap Φ φ) := lMap_bind _ _ _

lemma lMap_rewriteMap (φ : Semiformula L₁ ξ₁ n) (f : ξ₁ → ξ₂) :
    lMap Φ (Rew.rewriteMap (L := L₁) (n := n) f ▹ φ) =
        (Rew.rewriteMap (L := L₂) (n := n) f) ▹ (lMap Φ φ) := by
  simp [Rew.rewriteMap, lMap_rewrite, Function.comp_def]

end lMap

@[simp] lemma rew_open_iff {ω : Rew L ξ₁ n₁ ξ₂ n₂} {φ : Semiformula L ξ₁ n₁} :
    (ω ▹ φ).Open ↔ φ.Open := by
  induction φ using Semiformula.rec' <;> simp [*]

end Semiformula

end FFL.FirstOrder

end
end

section
/-! unit: Foundation.FirstOrder.LK.Basic (from Vendor/Foundation/FirstOrder/LK/Basic.lean) -/

/- public import Foundation.Logic.Calculus -/

/-! # One-sided sequent calculus for first-order classical logic -/

section
set_option autoImplicit true

namespace FFL

namespace FirstOrder

variable {L : Language}

abbrev LK.Sequent (L : Language) := Multiset (Proposition L)

namespace LK.Sequent

open Semiformula

def newVar (Γ : LK.Sequent L) : ℕ := (Γ.map Semiformula.fvSup).foldr max 0

lemma not_fvar?_newVar {φ : Proposition L} {Γ : LK.Sequent L} (h : φ ∈ Γ) :
    ¬FVar? φ Γ.newVar :=
  not_fvar?_of_lt_fvSup φ <| by
    simp only [newVar]
    induction Γ using Multiset.induction_on with
    | empty => simp at h
    | @cons ψ Γ ih =>
      simp only [Multiset.map_cons, Multiset.foldr_cons]
      rcases Multiset.mem_cons.mp h with (rfl | h)
      · exact Nat.le_max_left _ _
      · exact (ih h).trans (Nat.le_max_right _ _)

def IsClosed (Γ : LK.Sequent L) : Prop := ∃ φ ∈ Γ, ∼φ ∈ Γ

def embed (Γ : Multiset (Sentence L)) : LK.Sequent L := Γ.map Rewriting.emb

@[simp] lemma embed_nil : embed (0 : Multiset (Sentence L)) = 0 := rfl

@[simp] lemma embed_singleton {φ : Sentence L} :
    embed ((Multiset.atom (φ)) : Multiset (Sentence L)) = (Multiset.atom ((φ : Proposition L))) := rfl

@[simp] lemma embed_add (Γ Δ : Multiset (Sentence L)) :
    embed (Γ + Δ) = embed Γ + embed Δ := by simp [embed]

@[simp] lemma embed_shift (Γ : Multiset (Sentence L)) :
    (embed Γ)⁺ = embed Γ := by simp [embed, Rewriting.shifts]

end LK.Sequent

/-! ## Derivation for $\mathbf{LK}$ -/

/-- Derivation for $\mathbf{LK}$ -/
inductive LK.Derivation : LK.Sequent L → Type _
| identity (r : L.Rel k) (v) : LK.Derivation (Multiset.atom (.rel r v) + Multiset.atom (.nrel r v))
| cut : LK.Derivation (Γ + (Multiset.atom (φ))) → LK.Derivation (Δ + (Multiset.atom (∼φ))) → LK.Derivation (Γ + Δ)
| contraction : LK.Derivation (Γ + (Multiset.atom (φ) + Multiset.atom (φ))) → LK.Derivation (Γ + (Multiset.atom (φ)))
| weakening : LK.Derivation Γ → LK.Derivation (Γ + (Multiset.atom (φ)))
| verum : LK.Derivation (Multiset.atom (⊤))
| or : LK.Derivation (Γ + (Multiset.atom (φ) + Multiset.atom (ψ))) → LK.Derivation (Γ + (Multiset.atom (φ ⋎ ψ)))
| and : LK.Derivation (Γ + (Multiset.atom (φ))) → LK.Derivation (Γ + (Multiset.atom (ψ))) → LK.Derivation (Γ + (Multiset.atom (φ ⋏ ψ)))
| all : LK.Derivation (Γ⁺ + (Multiset.atom (φ.free))) → LK.Derivation (Γ + (Multiset.atom (∀¹ φ)))
| exs : LK.Derivation (Γ + (Multiset.atom ((φ ⇜ ![t])))) → LK.Derivation (Γ + (Multiset.atom (∃¹ φ)))


namespace LK.Derivation

open Rewriting LawfulSyntacticRewriting

variable {Γ Δ : LK.Sequent L}

def height {Δ : LK.Sequent L} : (LK.Derivation (Δ))→ ℕ
  |  identity _ _ => 0
  |     cut dp dn => max dp.height dn.height + 1
  | contraction d => d.height + 1
  |   weakening d => d.height + 1
  |         verum => 0
  |          or d => d.height + 1
  |     and dp dq => max (height dp) (height dq) + 1
  |         all d => d.height + 1
  |         exs d => d.height + 1

section height

@[simp] lemma height_id {k} {r : L.Rel k} {v} :
  height (identity r v) = 0 := rfl

@[simp] lemma height_cut {φ} (dp : (LK.Derivation (Γ + (Multiset.atom (φ))))) (dn : (LK.Derivation (Δ + (Multiset.atom (∼φ))))) :
  height (cut dp dn) = (max (height dp) (height dn)).succ := rfl

@[simp] lemma height_contraction (d : (LK.Derivation (Γ + (Multiset.atom (φ) + Multiset.atom (φ))))) :
    height (contraction d) = d.height.succ := rfl

@[simp] lemma height_weakening (d : (LK.Derivation (Γ))) :
    height (weakening (φ := φ) d) = d.height.succ := rfl

@[simp] lemma height_verum : height (verum : (LK.Derivation (((Multiset.atom (⊤)) : LK.Sequent L)))) = 0 := rfl

@[simp] lemma height_and {φ ψ} (dp : (LK.Derivation (Γ + (Multiset.atom (φ))))) (dq : (LK.Derivation (Γ + (Multiset.atom (ψ))))) :
    height (and dp dq) = (max (height dp) (height dq)).succ := rfl

@[simp] lemma height_or {φ ψ} (d : (LK.Derivation (Γ + (Multiset.atom (φ) + Multiset.atom (ψ))))) :
    height (or d) = d.height.succ := rfl

@[simp] lemma height_all {φ : Semiproposition L 1} (d : (LK.Derivation (Γ⁺ + (Multiset.atom (φ.free))))) :
    height (all d) = d.height.succ := rfl

@[simp] lemma height_exs {t} {φ} (d : (LK.Derivation (Γ + (Multiset.atom ((φ ⇜ ![t])))))) :
    height (exs d) = d.height.succ := rfl

end height

abbrev cast (d : (LK.Derivation (Δ))) (e : Δ = Γ := by abel) : (LK.Derivation (Γ)):= e ▸ d

@[simp] lemma height_cast (d : (LK.Derivation (Δ))) (e : Δ = Γ) :
    height (LK.Derivation.cast d e) = height d := by rcases e with rfl; simp [LK.Derivation.cast]

instance : Structural (LK.Derivation (L := L)) where
  weakening d := d.weakening
  contraction d := d.contraction

/-- Enumerates the end sequent by recursion on the local inference rules.
This is a routine syntactic construction. -/
def traversal [L.DecidableEq] {Γ : LK.Sequent L} : (LK.Derivation (Γ))→ Γ.Traversal
  | identity r v =>
      (Multiset.Traversal.atom (Semiformula.rel r v)).succ (Semiformula.nrel r v)
  | cut d dn => d.traversal.remove.add dn.traversal.remove
  | contraction (φ := φ) d => (d.traversal.cast (by abel)).remove (a := φ)
  | weakening (φ := φ) d => d.traversal.succ φ
  | verum => .atom ⊤
  | or (φ := φ) (ψ := ψ) d =>
      ((d.traversal.cast (by abel)).remove (a := ψ)).remove (a := φ) |>.succ (φ ⋎ ψ)
  | and (φ := φ) (ψ := ψ) d _ => d.traversal.remove.succ (φ ⋏ ψ)
  | all (Γ := Γ) (φ := φ) d =>
      ((d.traversal.remove.map (Rew.rewriteMap Nat.pred ▹ ·)).cast (by
        simp [Rewriting.shifts, Multiset.map_map, Rewriting.rewriteMap_pred_shift])).succ (∀¹ φ)
  | exs (φ := φ) d => d.traversal.remove.succ (∃¹ φ)

/-- Applies structural rules along supplied traversals (a routine derived rule). -/
def contra [L.DecidableEq] (d : (LK.Derivation (Δ))) (t : Γ.Traversal)
    (h : Δ ⊆ Γ := by simp) : (LK.Derivation (Γ)):=
  Structural.ofSubset (F := Proposition L) (𝔇 := LK.Derivation (L := L))
    (Γ := Δ) (Δ := Γ) (traversal (L := L) d) t d h

def tensor {φ ψ} (tΓ : Γ.Traversal) (tΔ : Δ.Traversal)
    (dφ : (LK.Derivation (Γ + (Multiset.atom (φ))))) (dψ : (LK.Derivation (Δ + (Multiset.atom (ψ))))) :
    (LK.Derivation (Γ + Δ + (Multiset.atom (φ ⋏ ψ)))):=
  and
    (Structural.weakenMany tΔ dφ |>.cast)
    (Structural.weakenMany tΓ dψ |>.cast)

def eta : (φ : Proposition L) → (LK.Derivation ((Multiset.atom (φ) + Multiset.atom (∼φ))))
  | .rel R v => identity R v
  | .nrel R v => (identity R v).cast (by simp [add_comm])
  | ⊤ => verum.weakening
  | ⊥ => (verum.weakening (φ := ⊥)).cast (by simp [add_comm])
  | φ ⋏ ψ =>
    (or (Γ := (Multiset.atom (φ ⋏ ψ))) (φ := ∼φ) (ψ := ∼ψ)
      (tensor (Γ := (Multiset.atom (∼φ))) (Δ := (Multiset.atom (∼ψ))) (φ := φ) (ψ := ψ)
        (Multiset.Traversal.atom _) (Multiset.Traversal.atom _)
        (eta φ).cast (eta ψ).cast).cast).cast (by simp [add_comm])
  | φ ⋎ ψ =>
    (or (Γ := (Multiset.atom (∼φ ⋏ ∼ψ))) (φ := φ) (ψ := ψ)
      (tensor (Γ := (Multiset.atom (φ))) (Δ := (Multiset.atom (ψ))) (φ := ∼φ) (ψ := ∼ψ)
        (Multiset.Traversal.atom _) (Multiset.Traversal.atom _) (eta φ) (eta ψ)).cast).cast
      (by simp [add_comm])
  | ∀¹ φ =>
    (all (Γ := (Multiset.atom (∃¹ ∼φ))) (φ := φ)
      ((exs (Γ := (Multiset.atom (φ.free))) (φ := ∼φ.shift) (t := &0)
        ((eta φ.free).cast (by simp))).cast
      (by simp [add_comm]))).cast (by simp [add_comm])
  | ∃¹ φ =>
    (all (Γ := (Multiset.atom (∃¹ φ))) (φ := ∼φ) (cast
      (exs (Γ := (Multiset.atom ((∼φ).free))) (φ := φ.shift) (t := &0)
        ((eta φ.free).cast (by simp [add_comm])))
      (by simp [add_comm]))).cast (by simp)
  termination_by φ => φ.complexity

instance : OneSidedLK (LK.Derivation (L := L)) where
  verum := verum
  and d₁ d₂ := d₁.and d₂
  or d := d.or
  weakening d := d.weakening
  contraction d := d.contraction
  identity φ := eta φ

instance : OneSidedLK.Cut (LK.Derivation (L := L)) where
  cut dp dn := cut dp dn

lemma of_isClosed {Γ : LK.Sequent L} (h : Γ.IsClosed) : Nonempty ((LK.Derivation (Γ))) := by
  classical
  rcases h with ⟨φ, hp, hn⟩;
  exact ⟨contra (L := L) (eta φ) (default : Γ.Traversal) (by
    intro ψ hψ;
    simp only [Multiset.mem_add, Multiset.mem_atom_iff] at hψ;
    rcases hψ with rfl | rfl <;> assumption)⟩;

def rewrite {Γ} (f : ℕ → SyntacticTerm L) :
    (LK.Derivation (Γ))→ (LK.Derivation (Γ.map (Rew.rewrite f ▹ ·)))
  | identity R v => identity R (Rew.rewrite f ∘ v)
  | cut (φ := φ) (Γ := Γ) (Δ := Δ) d₁ d₂ =>
    (cut (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (Δ := Δ.map (Rew.rewrite f ▹ ·)) (φ := Rew.rewrite f ▹ φ)
      ((d₁.rewrite f).cast (by simp)) ((d₂.rewrite f).cast (by simp))).cast (by simp)
  | contraction (Γ := Γ) (φ := φ) d =>
      (contraction (Γ := Γ.map (Rew.rewrite f ▹ ·)) (φ := Rew.rewrite f ▹ φ)
        ((d.rewrite f).cast (by simp))).cast (by simp)
  | weakening (Γ := Γ) (φ := φ) d =>
      (weakening (φ := Rew.rewrite f ▹ φ) (d.rewrite f)).cast (by simp)
  | verum => verum
  | or (Γ := Γ) (φ := φ) (ψ := ψ) d =>
    (or (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (φ := Rew.rewrite f ▹ φ) (ψ := Rew.rewrite f ▹ ψ)
      ((d.rewrite f).cast (by simp))).cast (by simp)
  | and (Γ := Γ) (φ := φ) (ψ := ψ) d₁ d₂ =>
    (and (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (φ := Rew.rewrite f ▹ φ) (ψ := Rew.rewrite f ▹ ψ)
      ((d₁.rewrite f).cast (by simp)) ((d₂.rewrite f).cast (by simp))).cast (by simp)
  | all (φ := φ) (Γ := Γ) d =>
    let g : ℕ → SyntacticTerm L := &0 :>ₙ fun x ↦ Rew.shift (f x)
    have : (LK.Derivation ((Γ⁺ + (Multiset.atom (φ.free))).map (Rew.rewrite g ▹ ·))):= d.rewrite g
    (all (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (φ := Rew.rewrite (Rew.bShift ∘ f) ▹ φ) (LK.Derivation.cast this (by
        simp [g, free_rewrite_eq, Rewriting.shifts, shift_rewrite_eq, Function.comp_def]))).cast
      (by simp [Rew.q_rewrite])
  | exs (φ := φ) (Γ := Γ) (t := t) d =>
    have : (LK.Derivation ((Γ + (Multiset.atom ((φ ⇜ ![t])))).map (Rew.rewrite f ▹ ·))):= d.rewrite f
    (exs (Γ := Γ.map (Rew.rewrite f ▹ ·))
      (φ := Rew.rewrite (Rew.bShift ∘ f) ▹ φ) (t := Rew.rewrite f t)
      (LK.Derivation.cast this (by simp [rewrite_subst_eq]))).cast (by simp [Rew.q_rewrite])

protected def map {Δ : LK.Sequent L} (d : (LK.Derivation (Δ))) (f : ℕ → ℕ) :
    (LK.Derivation (Δ.map (Rew.rewriteMap f ▹ ·))):= d.rewrite (fun x ↦ &(f x))

protected def shift {Δ : LK.Sequent L} (d : (LK.Derivation (Δ))) : (LK.Derivation (Δ⁺)):=
  LK.Derivation.cast (LK.Derivation.map d Nat.succ) (by rfl)

section Hom

variable {L₁ : Language} {L₂ : Language} {Δ₁ : LK.Sequent L₁}

lemma shifts_image (Φ : L₁ →ᵥ L₂) {Δ : Multiset (Proposition L₁)} :
     (Δ.map <| Semiformula.lMap Φ)⁺ = (Δ⁺.map <| Semiformula.lMap Φ) := by
  simp [Rewriting.shifts, Semiformula.lMap_shift]

def lMap (Φ : L₁ →ᵥ L₂) {Γ} : (LK.Derivation (Γ))→ (LK.Derivation (Γ.map (.lMap Φ)))
  | identity r v =>
    .cast (identity (Φ.rel r) (fun i ↦ .lMap Φ (v i)))
    (by simp [Function.comp_def])
  | cut (Γ := Γ) (Δ := Δ) (φ := φ) d dn =>
    (cut (Γ := Γ.map (.lMap Φ)) (Δ := Δ.map (.lMap Φ))
      (φ := .lMap Φ φ) (LK.Derivation.cast (lMap Φ d) (by simp))
      (LK.Derivation.cast (lMap Φ dn) (by simp))).cast (by simp)
  | contraction (Γ := Γ) (φ := φ) d =>
      (contraction (Γ := Γ.map (.lMap Φ)) (φ := .lMap Φ φ)
        ((lMap Φ d).cast (by simp))).cast (by simp)
  | weakening (φ := φ) d =>
      (weakening (φ := .lMap Φ φ) (lMap Φ d)).cast (by simp)
  | verum => by simpa using verum
  | or (Γ := Γ) (φ := φ) (ψ := ψ) d =>
    (or (Γ := Γ.map (.lMap Φ)) (φ := .lMap Φ φ) (ψ := .lMap Φ ψ)
      (LK.Derivation.cast (lMap Φ d) (by simp))).cast (by simp)
  | and (Γ := Γ) (φ := φ) (ψ := ψ) dp dq =>
    (and (Γ := Γ.map (.lMap Φ)) (φ := .lMap Φ φ) (ψ := .lMap Φ ψ)
      (LK.Derivation.cast (lMap Φ dp) (by simp))
      (LK.Derivation.cast (lMap Φ dq) (by simp))).cast (by simp)
  | all (Γ := Γ) (φ := φ) d =>
    (all (Γ := Γ.map (.lMap Φ)) (φ := .lMap Φ φ)
      (LK.Derivation.cast (lMap Φ d)
        (by simp [←Semiformula.lMap_free, shifts_image]))).cast (by simp)
  | exs (Γ := Γ) (φ := φ) (t := t) d =>
    (exs (Γ := Γ.map (.lMap Φ)) (φ := .lMap Φ φ)
      (t := Semiterm.lMap Φ t)
      (.cast (lMap Φ d) (by simp [Semiformula.lMap_subst]))).cast (by simp)

end Hom

private lemma map_subst_eq_free (φ : Semiproposition L 1) (h : ¬φ.FVar? m) :
    (@Rew.rewriteMap L ℕ ℕ 0 (fun x ↦ if x = m then 0 else x + 1)) ▹
      ((φ ⇜ ![&m]) : Proposition L) = Rewriting.free φ := by
  simp only [← TransitiveRewriting.comp_app]
  exact Semiformula.rew_eq_of_funEqOn (by simp [Rew.comp_app])
    (fun x hx => by simp [Rew.comp_app, ne_of_mem_of_not_mem hx h])

private lemma map_rewriteMap_eq_shifts (Δ : LK.Sequent L) (h : ∀ φ ∈ Δ, ¬φ.FVar? m) :
    Δ.map (fun φ ↦ @Rew.rewriteMap L ℕ ℕ 0
      (fun x ↦ if x = m then 0 else x + 1) ▹ φ) = Δ⁺ := by
  apply Multiset.map_congr rfl
  intro φ hp
  exact Semiformula.rew_eq_of_funEqOn₀
    (by intro x hx; simp [ne_of_mem_of_not_mem hx (h φ hp)])

def generalizeByNewVar {φ : Semiproposition L 1} (hp : ¬φ.FVar? m)
    (hΔ : ∀ ψ ∈ Δ, ¬ψ.FVar? m) (d : (LK.Derivation (Δ + (Multiset.atom ((φ ⇜ ![&m])))))) :
    (LK.Derivation (Δ + (Multiset.atom (∀¹ φ)))):= by
  have : (LK.Derivation (Δ⁺ + (Multiset.atom (φ.free)))):=
    LK.Derivation.cast (LK.Derivation.map d (fun x ↦ if x = m then 0 else x + 1))
    (by simp [map_subst_eq_free φ hp, map_rewriteMap_eq_shifts Δ hΔ])
  exact all this

end LK.Derivation

/-! ## Classical proof system -/

inductive LK (L : Language)
  | symbol

notation "𝐋𝐊¹" => LK.symbol

notation "𝐋𝐊¹[" L "]" => LK.symbol (L := L)

abbrev LK.Proof (φ : Proposition L) := (LK.Derivation ((Multiset.atom (φ))))

instance : Entailment (LK L) (Proposition L) where
  Entails _ φ := Nonempty (LK.Proof φ)

namespace LK.Proof

lemma provable_def (φ : Proposition L) :
    𝐋𝐊¹ ⊢ φ ↔ Nonempty ((LK.Derivation ((Multiset.atom (φ))))) := by rfl

lemma unprovable_def (φ : Proposition L) :
    𝐋𝐊¹ ⊬ φ ↔ IsEmpty ((LK.Derivation ((Multiset.atom (φ))))) := by
  unfold Entailment.Unprovable; simp [provable_def]

instance : OneSidedLK.PrincipalEntailment (LK.Derivation (L := L)) (𝐋𝐊¹ : LK L) where
  iff := Iff.rfl

instance classical : Entailment.Cl (𝐋𝐊¹ : LK L) := inferInstance

lemma all (φ : Semiproposition L 1) :
    𝐋𝐊¹ ⊢ φ.free → 𝐋𝐊¹ ⊢ ∀¹ φ := fun ⟨d⟩ ↦
  ⟨LK.Derivation.all (Γ := 0) (φ := φ) (d.cast (by simp [Rewriting.shifts]))⟩

lemma allClosure_fixitr {φ : Proposition L} (dp : 𝐋𝐊¹ ⊢ φ) :
    (m : ℕ) → 𝐋𝐊¹ ⊢ ∀¹* Rew.fixitr 0 m ▹ φ
  |     0 => by simpa
  | m + 1 => by
    simp only [LawfulSyntacticRewriting.allClosure_fixitr]
    apply all; simpa using allClosure_fixitr dp m

lemma univCl' {φ : Proposition L} (b : 𝐋𝐊¹ ⊢ φ) : 𝐋𝐊¹ ⊢ φ.univCl' :=
  allClosure_fixitr b φ.fvSup

lemma lMap (Φ : L₁ →ᵥ L₂) {φ : Proposition L₁} :
    𝐋𝐊¹ ⊢ φ → 𝐋𝐊¹ ⊢ φ.lMap Φ := by
  rintro ⟨d⟩
  have : (LK.Derivation ((Multiset.atom (φ)))):= d
  have : (LK.Derivation ((Multiset.atom (.lMap Φ φ)))):= this.lMap Φ
  exact ⟨this⟩

end LK.Proof

structure Theory.Proof (T : Theory L) (σ : Sentence L) where
  axioms : Multiset (Sentence L)
  axioms_mem : ∀ ψ ∈ axioms, ψ ∈ T
  derivation : OneSidedLK.Pullback LK.Derivation Rewriting.emb ((Multiset.atom (σ)) + ∼axioms)

namespace Theory.Proof

instance : Entailment (Theory L) (Sentence L) where
  Entails T σ := Nonempty (Theory.Proof T σ)

variable {T : Theory L}

attribute [simp] Theory.Proof.axioms_mem

/-- A singleton derivation gives a theory proof without using any axioms. -/
def ofDerivation {T : Theory L} {φ : Sentence L}
    (d : OneSidedLK.Pullback LK.Derivation Rewriting.emb (Multiset.atom (φ))) : T.Proof φ :=
  ⟨0, by simp, OneSidedLK.cast d⟩

instance : Entailment.Compact (Theory L) where
  finite_provable := fun ⟨b⟩ ↦
    ⟨{φ | φ ∈ b.axioms}, by simpa [AdjunctiveSet.subset_iff] using b.axioms_mem,
      by simp [AdjunctiveSet.Finite, AdjunctiveSet.set], ⟨b.axioms, by simp, b.derivation⟩⟩

instance (T : Theory L) : Entailment.ModusPonens T where
  mdp {φ ψ} := fun ⟨bi⟩ ⟨bp⟩ ↦ by
    refine ⟨bi.axioms + bp.axioms, ?_, ?_⟩
    · exact Multiset.forall_mem_add.mpr ⟨bi.axioms_mem, bp.axioms_mem⟩
    · exact OneSidedLK.cast (OneSidedLK.modusPonens
        (Γ := ∼bi.axioms) (Δ := ∼bp.axioms) (φ := φ) (ψ := ψ)
        (OneSidedLK.cast bi.derivation) (OneSidedLK.cast bp.derivation)) (by simp; abel)

instance : Entailment.Cl T := OneSidedLK.AxiomDerivation.cl T fun d ↦ ⟨ofDerivation d⟩

instance : Entailment.Axiomatized (Theory L) where
  prfAxm {𝓢 φ} h :=
    ⟨(Multiset.atom (φ)), by simpa using h, by
      change (LK.Derivation (((Multiset.atom (φ)) + ∼((Multiset.atom (φ)) : Multiset (Sentence L))).map Rewriting.emb))
      simpa [Multiset.tilde_def] using LK.Derivation.eta (Rewriting.emb φ)⟩
  weakening h := fun ⟨b⟩ ↦
    ⟨b.axioms, fun ψ hψ ↦ h (b.axioms_mem ψ hψ), b.derivation⟩

/-- Replaces each used axiom by its proof in another theory.
This is a routine consequence of implication introduction and modus ponens. -/
lemma cut {U : Theory L} (h : T ⊢* U) : U ⊢ φ → T ⊢ φ := fun ⟨b⟩ ↦
  let rec go (l : List (Sentence L)) (hl : ∀ ψ ∈ l, ψ ∈ U) {φ : Sentence L}
      (d : OneSidedLK.Pullback LK.Derivation Rewriting.emb ((Multiset.atom (φ)) + ∼(l : Multiset _))) :
      T ⊢ φ :=
    match l with
    | [] => ⟨ofDerivation (OneSidedLK.cast d (by simp))⟩
    | ψ :: l =>
      Entailment.mdp
        (go l (by simp_all) (φ := ψ 🡒 φ)
          (OneSidedLK.cast
            (OneSidedLK.or (Γ := ∼(l : Multiset _)) (φ := ∼ψ) (ψ := φ)
              (OneSidedLK.cast d (by
                change (Multiset.atom (φ)) + ∼(ψ ::ₘ (l : Multiset _)) = _
                simp [Multiset.tilde_def, ← Multiset.add_atom_eq_cons, add_comm, add_left_comm])))
            (by simp [Semiformula.imp_eq]; abel)))
        (h (hl ψ (by simp)))
  go b.axioms.toList (by simpa using b.axioms_mem)
    (OneSidedLK.cast b.derivation (by simp))

instance : Entailment.StrongCut (Theory L) (Theory L) := ⟨cut⟩

instance : Entailment.DeductiveExplosion (Theory L) where
  dexp := fun ⟨b⟩ φ ↦ by
    refine ⟨b.axioms, b.axioms_mem, ?_⟩
    have db : (LK.Derivation ((∼LK.Sequent.embed b.axioms) + (Multiset.atom (Rewriting.emb (⊥ : Sentence L))))):=
      LK.Derivation.cast b.derivation
        (by simp [LK.Sequent.embed, add_comm, Multiset.map_tilde_comm])
    exact ((OneSidedLK.removeBot db).weakening (φ := Rewriting.emb φ)).cast (by
      simp [LK.Sequent.embed, add_comm, Multiset.map_tilde_comm])

lemma weakerThan_of_le {T U : Theory L} (h : T ⊆ U) : T ⪯ U :=
  Entailment.Axiomatized.weakerThanOfSubset h

instance (T U : Theory L) : T ⪯ T ∪ U := weakerThan_of_le (by simp)

instance (T U : Theory L) : U ⪯ T ∪ U := weakerThan_of_le (by simp)

lemma provable_iff :
    T ⊢ φ ↔ ∃ Γ : Multiset (Sentence L), (∀ ψ ∈ Γ, ψ ∈ T) ∧
      Nonempty ((LK.Derivation ((Multiset.atom ((φ : Proposition L))) + ∼LK.Sequent.embed Γ))) := by
  constructor
  · rintro ⟨b⟩
    exact ⟨b.axioms, b.axioms_mem,
      ⟨by simpa [OneSidedLK.Pullback, LK.Sequent.embed, Multiset.map_tilde_comm] using
        b.derivation⟩⟩
  · rintro ⟨Γ, hΓ, ⟨d⟩⟩
    exact ⟨Γ, hΓ, by simpa [OneSidedLK.Pullback, LK.Sequent.embed, Multiset.map_tilde_comm] using d⟩

lemma inconsistent_iff :
    Entailment.Inconsistent T ↔ ∃ Γ : Multiset (Sentence L), (∀ ψ ∈ Γ, ψ ∈ T) ∧
      Nonempty ((LK.Derivation (∼LK.Sequent.embed Γ))) := by
  rw [Entailment.inconsistent_iff_provable_bot, provable_iff]
  constructor
  · rintro ⟨Γ, hΓ, ⟨d⟩⟩
    have db : (LK.Derivation ((∼LK.Sequent.embed Γ) + (Multiset.atom (Rewriting.emb (⊥ : Sentence L))))):=
      d.cast (by rw [add_comm])
    exact ⟨Γ, hΓ, ⟨OneSidedLK.removeBot db⟩⟩
  · rintro ⟨Γ, hΓ, ⟨d⟩⟩
    exact ⟨Γ, hΓ, ⟨(d.weakening (φ := Rewriting.emb (⊥ : Sentence L))).cast
      (by simp [add_comm])⟩⟩

open Entailment LK.Derivation

@[simp] lemma empty_provable_iff_eprovable :
    (∅ : Theory L) ⊢ φ ↔ 𝐋𝐊¹ ⊢ (φ : Proposition L) := by
  constructor
  · rintro ⟨b⟩
    have hzero : b.axioms = 0 := Multiset.eq_zero_of_forall_notMem fun ψ hψ ↦ by
      simpa using b.axioms_mem ψ hψ
    have d := b.derivation
    rw [hzero] at d
    change (LK.Derivation ((Multiset.atom (Rewriting.emb φ)))) at d
    exact ⟨d⟩
  · rintro ⟨d⟩
    change (LK.Derivation ((Multiset.atom (Rewriting.emb φ)))) at d
    exact ⟨ofDerivation d⟩

open Entailment LK.Derivation

lemma of_LK_provable {T : Theory L} {φ : Sentence L} :
    𝐋𝐊¹ ⊢ (φ : Proposition L) → T ⊢ φ := by
  rintro ⟨d⟩
  change (LK.Derivation ((Multiset.atom (Rewriting.emb φ)))) at d
  exact ⟨ofDerivation d⟩

lemma specialize {T : Theory L} (φ : Semisentence L 1) (t : ClosedTerm L) :
    T ⊢ ∀¹ φ 🡒 Semiformula.subst φ ![t] := by
  apply of_LK_provable
  refine ⟨?_⟩
  let φt : Sentence L := Semiformula.subst φ ![t]
  have d : (LK.Derivation ((Multiset.atom ((φt : Proposition L))) +
      (Multiset.atom (((∼(φ : Semiproposition L 1)) ⇜ ![Rew.emb t]))))):= by
    simpa [φt, Semiformula.coe_subst_eq_subst_coe₁] using
      LK.Derivation.eta (φt : Proposition L)
  exact (LK.Derivation.or (Γ := 0) (φ := ∃¹ ∼(φ : Semiproposition L 1))
    (ψ := (φt : Proposition L)) (LK.Derivation.cast (LK.Derivation.exs
      (Γ := (Multiset.atom ((φt : Proposition L)))) (φ := ∼(φ : Semiproposition L 1))
      (t := Rew.emb t) d) (by simp [add_comm]))).cast (by simp [Semiformula.imp_eq, φt])

open Classical in
instance : Entailment.Deduction (Theory L) where
  ofInsert {φ ψ T} := fun ⟨b⟩ ↦ by
    let Γ := b.axioms.filter (· ≠ φ)
    refine ⟨Γ, ?_, ?_⟩
    · intro χ hχ
      rcases Multiset.mem_filter.mp hχ with ⟨hχ, hnχ⟩
      simpa [hnχ] using b.axioms_mem χ hχ
    · exact LK.Derivation.cast (LK.Derivation.or (Γ := (∼Γ).map Rewriting.emb)
        (φ := Rewriting.emb (∼φ)) (ψ := Rewriting.emb ψ)
        (contra (L := L) b.derivation
          (Γ := (∼Γ).map Rewriting.emb +
            (Multiset.atom (Rewriting.emb (∼φ)) + Multiset.atom (Rewriting.emb ψ)))
          (default : ((∼Γ).map Rewriting.emb +
            (Multiset.atom (Rewriting.emb (∼φ)) + Multiset.atom (Rewriting.emb ψ))).Traversal)
          (by simpa [OneSidedLK.Pullback, Multiset.tilde_def, Γ, add_assoc] using
            Multiset.map_subset_map (f := Rewriting.emb) <|
              Multiset.add_map_subset_map_filter_add_atom
                (s := b.axioms) (t := (Multiset.atom (ψ))) (f := fun χ ↦ ∼χ) (a := φ))))
        (by simp [Multiset.tilde_def, Semiformula.imp_eq, add_comm])
  inv {φ ψ T} b :=
    Entailment.mdp (Entailment.Axiomatized.weakening (by simp) b)
      (Entailment.Axiomatized.by_axm (by simp))

end Theory.Proof

/-! ### Theory -/

namespace Theory

variable {U S : Theory L}

lemma weakerThan_union_right (h : U ⪯ S) (T : Theory L) : T ∪ U ⪯ T ∪ S :=
  Entailment.WeakerThan.ofAxm! <| by
    rintro φ (hφ | hφ);
    · exact Entailment.by_axm (Set.mem_union_left _ hφ);
    · exact Entailment.WeakerThan.pbl (h.pbl (Entailment.by_axm hφ));

lemma equiv_union_right (e : U ≊ S) (T : Theory L) : T ∪ U ≊ T ∪ S :=
  Entailment.Equiv.antisymm ⟨weakerThan_union_right e.le T, weakerThan_union_right e.symm.le T⟩

section compact

open Entailment

variable [L.DecidableEq] {T : Theory L} {φ : Sentence L}

lemma compact_add_right (h : T ∪ U ⊢ φ) :
    ∃ s : { s : Finset (Sentence L) // ↑s ⊆ U }, T ⊢ s.1.conj 🡒 φ := by
  obtain ⟨𝓕, h𝓕, hfin, hφ⟩ := Compact.finite_provable h;
  clear h;
  induction 𝓕, (Set.adjunctiveSet_finite_iff 𝓕).mp hfin using Set.Finite.induction_on
    generalizing φ with
  | empty => exact ⟨⟨∅, by simp⟩, C_of_conseq <| wk (by simp) hφ⟩;
  | @insert ψ S _ hS ih =>
    obtain ⟨⟨s, hs⟩, hsφ⟩ := ih (Set.insert_subset_iff.mp h𝓕).2 (by simpa using hS) (deduction hφ);
    rcases h𝓕 (Set.mem_insert ψ S) with hψ | hψ;
    · exact ⟨⟨s, hs⟩, C_swap hsφ ⨀ by_axm hψ⟩;
    · exact ⟨⟨insert ψ s, by simpa using Set.insert_subset hψ hs⟩,
        C_trans CinsertFConjKFConj <| CK_iff_CC.mpr <| C_swap hsφ⟩;

lemma compact_add_left (h : T ∪ U ⊢ φ) :
    ∃ s : { s : Finset (Sentence L) // ↑s ⊆ T }, U ⊢ s.1.conj 🡒 φ :=
  compact_add_right <| Set.union_comm T U ▸ h

end compact

end Theory

def Theory.theory (T : Theory L) : Theory L := {σ | T ⊢ σ}

@[simp] lemma Theory.mem_theory {T : Theory L} :
    σ ∈ T.theory ↔ T ⊢ σ := by simp [Theory.theory]

end FirstOrder

end FFL

end
end

section
/-! unit: Foundation.FirstOrder.LJ.GoedelGentzen (from Vendor/Foundation/FirstOrder/LJ/GoedelGentzen.lean) -/


section
set_option autoImplicit true
namespace FFL.FirstOrder

universe u

namespace Semiformula

def doubleNegation {n} : Semiformula L ξ n → Semiformulaᵢ L ξ n
  |  rel r v => ∼∼(.rel r v)
  | nrel r v => ∼(.rel r v)
  |        ⊤ => ⊤
  |        ⊥ => ⊥
  |    φ ⋏ ψ => φ.doubleNegation ⋏ ψ.doubleNegation
  |    φ ⋎ ψ => ∼(∼φ.doubleNegation ⋏ ∼ψ.doubleNegation)
  |     ∀¹ φ => ∀¹ φ.doubleNegation
  |     ∃¹ φ => ∼(∀¹ ∼φ.doubleNegation)

scoped[FFL.FirstOrder] postfix:max "ᴺ" => Semiformula.doubleNegation

@[simp] lemma doubleNegation_rel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    (rel r v)ᴺ = ∼∼(.rel r v) := rfl

@[simp] lemma doubleNegation_nrel {k} (r : L.Rel k) (v : Fin k → Semiterm L ξ n) :
    (nrel r v)ᴺ = ∼(.rel r v) := rfl

@[simp] lemma doubleNegation_verum : (⊤ : Semiformula L ξ n)ᴺ = ∼⊥ := rfl

@[simp] lemma doubleNegation_falsum : (⊥ : Semiformula L ξ n)ᴺ = ⊥ := rfl

@[simp] lemma doubleNegation_and (φ ψ : Semiformula L ξ n) : (φ ⋏ ψ)ᴺ = φᴺ ⋏ ψᴺ := rfl

@[simp] lemma doubleNegation_or (φ ψ : Semiformula L ξ n) : (φ ⋎ ψ)ᴺ = ∼(∼φᴺ ⋏ ∼ψᴺ) := rfl

@[simp] lemma doubleNegation_all (φ : Semiformula L ξ (n + 1)) : (∀¹ φ)ᴺ = ∀¹ φᴺ := rfl

@[simp] lemma doubleNegation_ex (φ : Semiformula L ξ (n + 1)) : (∃¹ φ)ᴺ = ∼(∀¹ ∼φᴺ) := rfl

lemma doubleNegation_imply (φ ψ : Semiformula L ξ n) : (φ 🡒 ψ)ᴺ = ∼(∼(∼φ)ᴺ ⋏ ∼ψᴺ) := by
  simp [imp_eq]

@[simp] lemma doubleNegation_isNegative (φ : Semiformula L ξ n) : φᴺ.IsNegative := by
  induction φ using rec' <;> simp [*]

@[simp] lemma doubleNegation_conj₂ (Γ : List (Semiformula L ξ n)) :
    (Γ.conj₂)ᴺ = (Γ.map Semiformula.doubleNegation).conj₂ :=
  match Γ with
  |          [] => by simp; rfl
  |         [φ] => by simp
  | φ :: ψ :: Γ => by simp [doubleNegation_conj₂ (ψ :: Γ)]

lemma doubleNegation_fconj (s : Finset (Semiformula L ξ n)) :
    (s.conj)ᴺ = (s.toList.map Semiformula.doubleNegation).conj₂ := doubleNegation_conj₂ _

lemma rew_doubleNegation (ω : Rew L ξ₁ n₁ ξ₂ n₂) (φ : Semiformula L ξ₁ n₁) : ω ▹ φᴺ = (ω ▹ φ)ᴺ := by
  induction φ using rec' generalizing n₂ <;> simp [Semiformulaᵢ.rew_rel, *, Function.comp_def]

lemma subst_doubleNegation (φ : Semiformula L ξ n₁) (v : Fin n₁ → Semiterm L ξ n₂) :
    φᴺ ⇜ v = (φ ⇜ v)ᴺ := rew_doubleNegation _ _

lemma emb_doubleNegation (φ : Semisentence L n₁) :
    Rewriting.emb (φᴺ) = (Rewriting.emb φ : Semiformula L ξ n₁)ᴺ := rew_doubleNegation _ _

end Semiformula

namespace LK.Sequent

def doubleNegation (Γ : LK.Sequent L) : LJ.Sequent L :=
  Γ.map Semiformula.doubleNegation

scoped[FFL.FirstOrder] postfix:max "ᴺ" => LK.Sequent.doubleNegation

@[simp] lemma doubleNegation_zero : (0 : LK.Sequent L)ᴺ = 0 := rfl

@[simp] lemma doubleNegation_atom (φ : Proposition L) :
    ((Multiset.atom (φ)) : LK.Sequent L)ᴺ = (Multiset.atom (φᴺ)) := by simp [doubleNegation]

@[simp] lemma doubleNegation_add (Γ Δ : LK.Sequent L) : (Γ + Δ)ᴺ = Γᴺ + Δᴺ := by
  simp [doubleNegation]

lemma shift_doubleNegation (Γ : LK.Sequent L) : (Γᴺ)⁺ = (Γ⁺)ᴺ := by
  simp [LK.Sequent.doubleNegation, Rewriting.shifts, Semiformula.rew_doubleNegation]

end LK.Sequent

def Theory.doubleNegation (T : Theory L) : Theoryᵢ L :=
  Semiformula.doubleNegation '' T

namespace LJ.Derivation

open Rewriting LawfulSyntacticRewriting

variable {L : Language} [L.DecidableEq]

def negDoubleNegation : (φ : Proposition L) →
    InterDerivation L (∼φᴺ) (∼φ)ᴺ
  | .rel R v => InterDerivation.dne (by simp)
  | .nrel R v => InterDerivation.refl _
  | ⊤ => by
      constructor
      · exact negElim (eta (∼(⊤ : Propositionᵢ L))) <|
          verum.weakening (φ := ∼∼(⊥ : Propositionᵢ L))
      · apply positiveNeg
        exact assumption ((Multiset.Traversal.atom _).succ _) (by simp)
  | ⊥ => InterDerivation.refl _
  | φ ⋏ ψ => by
      have eφ := (negDoubleNegation φ).iffnegOfNegIff (by simp)
      have eψ := (negDoubleNegation ψ).iffnegOfNegIff (by simp)
      simpa using (eφ.and eψ).neg
  | φ ⋎ ψ => by
      have e := (negDoubleNegation φ).and (negDoubleNegation ψ)
      exact (InterDerivation.dne (by simp)).trans e
  | ∀¹ φ => by
      have e := (negDoubleNegation (Rewriting.free φ)).iffnegOfNegIff (by simp)
      have e : InterDerivation L (Rewriting.free φᴺ)
          (Rewriting.free (∼(∼φ)ᴺ)) :=
        by simpa [Semiformula.rew_doubleNegation] using e
      simpa using (InterDerivation.all e).neg
  | ∃¹ φ => by
      have e := negDoubleNegation (Rewriting.free φ)
      have e : InterDerivation L (Rewriting.free (∼φᴺ))
          (Rewriting.free ((∼φ)ᴺ)) :=
        by simpa [Semiformula.rew_doubleNegation] using e
      exact (InterDerivation.dne (by simp)).trans (InterDerivation.all e)
termination_by φ => φ.complexity
decreasing_by
  all_goals first
  | exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  | exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
  | simp
def negDoubleNegation' (φ : Proposition L) :
    InterDerivation L (∼(∼φ)ᴺ) φᴺ := by
  simpa using negDoubleNegation (∼φ)

end LJ.Derivation

namespace LK.Derivation

open Rewriting LawfulSyntacticRewriting

variable {L : Language} [L.DecidableEq]

/-- Discharges a translated negated formula from an LJ contradiction derivation. -/
def deductNeg {Γ : LK.Sequent L} {φ : Proposition L}
    (d : LJ.Derivation ((∼(Γ + (Multiset.atom (φ))))ᴺ) ((⊥ : Propositionᵢ L))) :
    LJ.Derivation ((∼Γ)ᴺ) ((∼(∼φ)ᴺ : Propositionᵢ L)):=
  LJ.Derivation.positiveNeg (Γ := (∼Γ)ᴺ) (φ := (∼φ)ᴺ) <|
    d.cast (by simp)

def gödelGentzen {Γ : LK.Sequent L} : (LK.Derivation (Γ))→ LJ.Derivation ((∼Γ)ᴺ) ((⊥ : Propositionᵢ L))
  | identity R v => by
      exact ((LJ.Derivation.eta (∼(.rel R v) : Propositionᵢ L)).negativeNeg.cast
        (by simp [LK.Sequent.doubleNegation]) (by rfl)).weakeningRight
  | verum => by
      simpa [LK.Sequent.doubleNegation] using LJ.Derivation.eta (⊥ : Propositionᵢ L)
  | and (Γ := Γ) (φ := φ) (ψ := ψ) dφ dψ => by
      have dφ : LJ.Derivation ((∼Γ)ᴺ) ((∼(∼φ)ᴺ : Propositionᵢ L)):=
        deductNeg (gödelGentzen dφ)
      have dψ : LJ.Derivation ((∼Γ)ᴺ) ((∼(∼ψ)ᴺ : Propositionᵢ L)):=
        deductNeg (gödelGentzen dψ)
      have dAnd := LJ.Derivation.positiveAnd dφ dψ
      exact (dAnd.negativeNeg.cast (by simp [LK.Sequent.doubleNegation]) (by rfl)).weakeningRight
  | or (Γ := Γ) (φ := φ) (ψ := ψ) d =>
      (LJ.Derivation.negativeAnd (Γ := (∼Γ)ᴺ) (φ := (∼φ)ᴺ)
        (ψ := (∼ψ)ᴺ) (Ξ := (⊥ : Propositionᵢ L)) <|
        (gödelGentzen d).cast (by simp)).cast (by simp [LK.Sequent.doubleNegation])
  | all (Γ := Γ) (φ := φ) d => by
      have hshift : (∼Γ⁺)ᴺ = ((∼Γ)ᴺ)⁺ := by
        rw [←Rewriting.shifts_neg, LK.Sequent.shift_doubleNegation]
      have dFree : LJ.Derivation (((∼Γ)ᴺ)⁺) ((∼Rewriting.free ((∼φ)ᴺ) : Propositionᵢ L)):=
        (deductNeg (gödelGentzen d)).cast
          (by simp [hshift]) (by simp [Semiformula.rew_doubleNegation])
      have dAll := LJ.Derivation.positiveForall (Γ := (∼Γ)ᴺ)
        (φ := ∼(∼φ)ᴺ) <|
        dFree.cast (heq := by simp [Semiformula.rew_doubleNegation])
      exact (dAll.negativeNeg.cast (by simp [LK.Sequent.doubleNegation]) (by rfl)).weakeningRight
  | exs (Γ := Γ) (φ := φ) (t := t) d =>
      (LJ.Derivation.negativeForall (Γ := (∼Γ)ᴺ) (φ := (∼φ)ᴺ)
        (t := t) (Ξ := (⊥ : Propositionᵢ L)) <|
        (gödelGentzen d).cast (by simp [Semiformula.rew_doubleNegation]))
        |>.cast (by simp [LK.Sequent.doubleNegation])
  | cut (Γ := Γ) (Δ := Δ) (φ := φ) d dn => by
      have ihn := gödelGentzen dn
      have dnφ : LJ.Derivation ((∼Γ)ᴺ) ((∼(∼φ)ᴺ : Propositionᵢ L)):=
        deductNeg (gödelGentzen d)
      have dφ : LJ.Derivation ((∼Γ)ᴺ) (φᴺ):=
        LJ.Derivation.cutOne dnφ (LJ.Derivation.negDoubleNegation' φ).1
      exact (LJ.Derivation.cut (Γ := (∼Γ)ᴺ) (Δ := (∼Δ)ᴺ)
        (φ := φᴺ) (Ξ := (⊥ : Propositionᵢ L)) dφ <|
        ihn.cast (by simp)).cast (by simp [LK.Sequent.doubleNegation])
  | contraction (Γ := Γ) (φ := φ) d =>
      have e : LJ.Derivation ((∼Γ)ᴺ + (Multiset.atom ((∼φ)ᴺ) + Multiset.atom ((∼φ)ᴺ))) ((⊥ : Propositionᵢ L)):=
        (gödelGentzen d).cast (by simp [LK.Sequent.doubleNegation]) (by rfl)
      (LJ.Derivation.contraction (Γ := (∼Γ)ᴺ) (φ := (∼φ)ᴺ)
        (Ξ := (⊥ : Propositionᵢ L)) e).cast
        (by simp [LK.Sequent.doubleNegation]) (by rfl)
  | weakening (Γ := Γ) (φ := φ) d =>
      ((gödelGentzen d).weakening (φ := (∼φ)ᴺ)).cast
        (by simp [LK.Sequent.doubleNegation])

end LK.Derivation

theorem Provable.gödel_gentzen {L : Language.{u}} [L.DecidableEq] {φ : Proposition L} :
    𝐋𝐊¹ ⊢ φ → 𝐋𝐉¹ ⊢ φᴺ := by
  rintro ⟨d⟩
  have d : LJ.Derivation ((Multiset.atom ((∼φ)ᴺ))) ((⊥ : Propositionᵢ L)):= by
    simpa [LK.Sequent.doubleNegation] using LK.Derivation.gödelGentzen d
  have dn : LJ.Derivation ((0 : LJ.Sequent L)) ((∼(∼φ)ᴺ : Propositionᵢ L)):=
    LJ.Derivation.positiveNeg (φ := (∼φ)ᴺ) d
  exact ⟨LJ.Derivation.cutOne dn (LJ.Derivation.negDoubleNegation' φ).1⟩

end FFL.FirstOrder
end

section
/-! unit: Foundation.FirstOrder.LK.CutFree (from Vendor/Foundation/FirstOrder/LK/CutFree.lean) -/


section
set_option autoImplicit true
/-!
# Canonical model of classical first-order logic

Main reference: Jeremy Avigad, Algebraic proofs of cut elimination [Avi01]
 -/

namespace FFL.FirstOrder

universe u

variable {L : Language.{u}}

namespace LK.Derivation

inductive IsCutFree : {Γ : LK.Sequent L} → (LK.Derivation (Γ))→ Prop
  | identity (r : L.Rel k) (v) : IsCutFree (identity r v)
  | verum : IsCutFree verum
  | or {d : (LK.Derivation (Γ + (Multiset.atom (φ) + Multiset.atom (ψ))))} : IsCutFree d → IsCutFree d.or
  | and {dφ : (LK.Derivation (Γ + (Multiset.atom (φ))))} {dψ : (LK.Derivation (Γ + (Multiset.atom (ψ))))} :
      IsCutFree dφ → IsCutFree dψ → IsCutFree (dφ.and dψ)
  | all {d : (LK.Derivation (Γ⁺ + (Multiset.atom (Rewriting.free φ))))} : IsCutFree d → IsCutFree d.all
  | exs (t) {d : (LK.Derivation (Γ + (Multiset.atom ((φ ⇜ ![t])))))} : IsCutFree d → IsCutFree d.exs
  | contraction {d : (LK.Derivation (Γ + (Multiset.atom (φ) + Multiset.atom (φ))))} : IsCutFree d → IsCutFree d.contraction
  | weakening {d : (LK.Derivation (Γ))} : IsCutFree d → IsCutFree (d.weakening (φ := φ))

attribute [simp] IsCutFree.identity IsCutFree.verum

variable {Γ Δ : LK.Sequent L}

@[simp] lemma isCutFree_or_iff {d : (LK.Derivation (Γ + (Multiset.atom (φ) + Multiset.atom (ψ))))} :
    IsCutFree d.or ↔ IsCutFree d := by
  constructor
  · intro h
    refine h.rec
      (motive := fun {_} d _ ↦ match d with | .or d => IsCutFree d | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_all
  · exact .or

@[simp] lemma isCutFree_and_iff {dφ : (LK.Derivation (Γ + (Multiset.atom (φ))))} {dψ : (LK.Derivation (Γ + (Multiset.atom (ψ))))} :
    IsCutFree (dφ.and dψ) ↔ IsCutFree dφ ∧ IsCutFree dψ := by
  constructor
  · rintro h
    refine h.rec
      (motive := fun {_} d _ ↦
        match d with | .and dφ dψ => IsCutFree dφ ∧ IsCutFree dψ | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_all
  · rintro ⟨hφ, hψ⟩
    exact hφ.and hψ

@[simp] lemma isCutFree_all_iff {d : (LK.Derivation (Γ⁺ + (Multiset.atom (Rewriting.free φ))))} :
    IsCutFree d.all ↔ IsCutFree d := by
  constructor
  · intro h
    refine h.rec (motive := fun {_} d _ ↦ match d with | .all d => IsCutFree d | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_all
  · exact .all

@[simp] lemma isCutFree_exs_iff {d : (LK.Derivation (Γ + (Multiset.atom ((φ ⇜ ![t])))))} :
    IsCutFree d.exs ↔ IsCutFree d := by
  constructor
  · intro h
    refine h.rec (motive := fun {_} d _ ↦ match d with | .exs d => IsCutFree d | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_all
  · exact .exs t

@[simp] lemma isCutFree_contraction_iff {d : (LK.Derivation (Γ + (Multiset.atom (φ) + Multiset.atom (φ))))} :
    IsCutFree d.contraction ↔ IsCutFree d := by
  constructor
  · intro h
    refine h.rec
      (motive := fun {_} d _ ↦ match d with | .contraction d => IsCutFree d | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp_all
  · exact .contraction

@[simp] lemma isCutFree_weakening_iff {d : (LK.Derivation (Γ))} :
    IsCutFree (d.weakening (φ := φ)) ↔ IsCutFree d := by
  constructor;
  · intro h;
    refine h.rec
      (motive := fun {_} d _ ↦ match d with | .weakening d => IsCutFree d | _ => True)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;
    all_goals simp_all;
  · exact .weakening;

@[simp] lemma IsCutFree.cast {d : (LK.Derivation (Γ))} {e : Γ = Δ} :
    IsCutFree (.cast d e) ↔ IsCutFree d := by rcases e; rfl

@[simp] lemma IsCutFree.not_cut (dp : (LK.Derivation (Γ + (Multiset.atom (φ))))) (dn : (LK.Derivation (Δ + (Multiset.atom (∼φ))))) :
    ¬IsCutFree (dp.cut dn) := by
  intro h
  refine h.rec
    (motive := fun {_} d _ ↦ match d with | .cut _ _ => False | _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma isCutFree_rewrite_iff_isCutFree {f : ℕ → SyntacticTerm L} {d : (LK.Derivation (Γ))} :
    IsCutFree (rewrite f d) ↔ IsCutFree d := by
  induction d generalizing f <;> simp [rewrite, *]

@[simp] lemma isCutFree_map_iff_isCutFree {f : ℕ → ℕ} {d : (LK.Derivation (Γ))} :
    IsCutFree (LK.Derivation.map d f) ↔ IsCutFree d := isCutFree_rewrite_iff_isCutFree

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma IsCutFree.generalizeByNewVar_isCutFree {φ : Semiproposition L 1} (hp : ¬φ.FVar? m)
    (hΔ : ∀ ψ ∈ Δ, ¬ψ.FVar? m) (d : (LK.Derivation (Δ + (Multiset.atom ((φ ⇜ ![&m])))))) :
    IsCutFree (generalizeByNewVar hp hΔ d) ↔ IsCutFree d := by simp [generalizeByNewVar]

end LK.Derivation

end FFL.FirstOrder
end


