-- Prove2me | Definitions.hex_d2.hex_03.Def_definable_saturated_scotts_08
-- name    : definable_saturated_scotts_08
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:10:31.284492+00:00
-- url     : https://prove2.me/theorems/d2031e7d-960f-5b90-a4cf-bf82c60fc72e
-- title:
--   Definable saturated arithmetic: forcing and category library (part 08)
-- statement:
--   Part 08 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.ProductHomLocalization, Scotts.Arithmetic.NoCoinitialSequence, Scotts.Arithmetic.SaturatedModels, Scotts.SetTheory.RankGraphs, Scotts.FOL.PureDefinability, Scotts.FOL.Satisfaction, Scotts.SetTheory.TreeDefinitions, Scotts.Cohen.ContinuousReading.
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_80.hex_2f.Def_definable_saturated_scotts_07
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.WellFounded
import Mathlib.Order.WithBot
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Forcing_ProductHomLocalization
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Local right-factor readings of complete homomorphisms with a countable
order-dense presentation of their source. One left condition reads the entire
homomorphism, not just its countably many generating values. -/

namespace Scotts.Forcing.ProductAlgebra

open Set Flypitch Flypitch.RegularOpens

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [Nonempty X] [Nonempty Y]
variable {δ : Type} [NontrivialCompleteBooleanAlgebra δ]

omit [Nonempty Y] in
theorem cut_right_injective (d : RegularOpens X) (hd : ⊥ < d) :
    Function.Injective (fun b : RegularOpens Y => leftHom d ⊓ rightHom b) := by
  obtain ⟨x, hx⟩ := bot_lt_iff.mp hd
  intro b c he
  apply Subtype.ext
  ext y
  have hset : d.val ×ˢ b.val = d.val ×ˢ c.val := congrArg Subtype.val he
  constructor
  · intro hy
    have hxy : (x, y) ∈ d.val ×ˢ c.val := hset ▸ ⟨hx, hy⟩
    exact hxy.2
  · intro hy
    have hxy : (x, y) ∈ d.val ×ˢ b.val := hset.symm ▸ ⟨hx, hy⟩
    exact hxy.2

private theorem restricted_iInf {β : Type*} [CompleteBooleanAlgebra β]
    {ι : Sort*} (a : β) (f g : ι → β) (h : ∀ i, a ⊓ f i = a ⊓ g i) :
    a ⊓ (⨅ i, f i) = a ⊓ (⨅ i, g i) := by
  apply le_antisymm
  · apply le_inf inf_le_left
    apply le_iInf; intro i
    exact ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans_eq (h i)).trans inf_le_right
  · apply le_inf inf_le_left
    apply le_iInf; intro i
    exact ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans_eq (h i).symm).trans inf_le_right

omit [Nonempty Y] in
private theorem reading_is_complete (j : CompleteLatticeHom δ (Algebra X Y))
    (d : RegularOpens X) (hd : ⊥ < d) (r : δ → RegularOpens Y)
    (hr : ∀ b, leftHom d ⊓ j b = leftHom d ⊓ rightHom (r b)) :
    ∃ k : CompleteLatticeHom δ (RegularOpens Y), ∀ b, k b = r b := by
  let k : CompleteLatticeHom δ (RegularOpens Y) := {
    toFun := r
    map_sSup' := by
      intro S
      apply cut_right_injective d hd
      calc
        leftHom d ⊓ rightHom (r (sSup S)) = leftHom d ⊓ j (sSup S) := (hr _).symm
        _ = leftHom d ⊓ (⨆ b : S, j b.val) := by rw [map_sSup, sSup_image']
        _ = ⨆ b : S, leftHom d ⊓ j b.val := inf_iSup_eq _ _
        _ = ⨆ b : S, leftHom d ⊓ rightHom (r b.val) := iSup_congr (fun b => hr b.val)
        _ = leftHom d ⊓ rightHom (sSup (r '' S)) := by rw [sSup_image', map_iSup, inf_iSup_eq]
    map_sInf' := by
      intro S
      apply cut_right_injective d hd
      calc
        leftHom d ⊓ rightHom (r (sInf S)) = leftHom d ⊓ j (sInf S) := (hr _).symm
        _ = leftHom d ⊓ (⨅ b : S, j b.val) := by rw [map_sInf, sInf_image']
        _ = leftHom d ⊓ (⨅ b : S, rightHom (r b.val)) :=
          restricted_iInf _ _ _ (fun b => hr b.val)
        _ = leftHom d ⊓ rightHom (sInf (r '' S)) := by rw [sInf_image', map_iInf] }
  exact ⟨k, fun _ => rfl⟩

/-- An explicit countable dense presentation suffices; the source algebra
itself need not be countable. The resulting homomorphism can have a kernel. -/
theorem exists_local_hom {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (hccc : CCC (RegularOpens Y)) (e : ℕ → δ)
    (he : ∀ b : δ, b = ⨆ n : {n : ℕ // e n ≤ b}, e n.val)
    (j : CompleteLatticeHom δ (Algebra X Y)) (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ k : CompleteLatticeHom δ (RegularOpens Y),
        ∀ b, leftHom d ⊓ j b = leftHom d ⊓ rightHom (k b) := by
  obtain ⟨d, hdD, hd, hda, r, hr⟩ :=
    exists_simultaneous_localization hD hccc (fun n => j (e n)) a ha
  let k₀ : δ → RegularOpens Y := fun b => ⨆ n : {n : ℕ // e n ≤ b}, r n.val
  have hk₀ (b : δ) : leftHom d ⊓ j b = leftHom d ⊓ rightHom (k₀ b) := by
    conv_lhs => rw [he b]
    simp only [map_iSup, inf_iSup_eq, k₀]
    exact iSup_congr (fun n => hr n.val)
  obtain ⟨k, hk⟩ := reading_is_complete j d hd k₀ hk₀
  exact ⟨d, hdD, hd, hda, k, fun b => by rw [hk b]; exact hk₀ b⟩

omit [Nonempty X] [Nonempty Y] in
/-- Independence from the retained left condition excludes a kernel in the
local reading. Injectivity of `j` alone would not suffice. -/
theorem reading_injective (j : CompleteLatticeHom δ (Algebra X Y))
    (d : RegularOpens X) (k : CompleteLatticeHom δ (RegularOpens Y))
    (hr : ∀ b, leftHom d ⊓ j b = leftHom d ⊓ rightHom (k b))
    (hind : ∀ b : δ, ⊥ < b → ⊥ < leftHom d ⊓ j b) : Function.Injective k := by
  have hker (b : δ) (hb : k b = ⊥) : b = ⊥ := by
    by_contra hn
    have hp := hind b (bot_lt_iff_ne_bot.mpr hn)
    rw [hr b, hb, map_bot, inf_bot_eq] at hp
    exact lt_irrefl _ hp
  have hle (b c : δ) (hbc : k b ≤ k c) : b ≤ c := by
    have hz : k (b ⊓ cᶜ) = ⊥ := by
      rw [map_inf, map_compl']
      apply bot_unique
      calc
        k b ⊓ (k c)ᶜ ≤ k c ⊓ (k c)ᶜ := inf_le_inf_right _ hbc
        _ = ⊥ := inf_compl_eq_bot
    have he := hker (b ⊓ cᶜ) hz
    calc
      b = b ⊓ c ⊔ b ⊓ cᶜ := sup_inf_inf_compl.symm
      _ = b ⊓ c := by rw [he, sup_bot_eq]
      _ ≤ c := inf_le_right
  intro b c h
  exact le_antisymm (hle b c h.le) (hle c b h.ge)

/-- A complete homomorphism independent of every positive left condition has
an injective local right-factor reading. -/
theorem exists_local_embedding {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (hccc : CCC (RegularOpens Y)) (e : ℕ → δ)
    (he : ∀ b : δ, b = ⨆ n : {n : ℕ // e n ≤ b}, e n.val)
    (j : CompleteLatticeHom δ (Algebra X Y))
    (hind : ∀ (a : RegularOpens X) (b : δ), ⊥ < a → ⊥ < b → ⊥ < leftHom a ⊓ j b)
    (a : RegularOpens X) (ha : ⊥ < a) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧
      ∃ k : CompleteLatticeHom δ (RegularOpens Y), Function.Injective k ∧
        ∀ b, leftHom d ⊓ j b = leftHom d ⊓ rightHom (k b) := by
  obtain ⟨d, hdD, hd, hda, k, hk⟩ := exists_local_hom hD hccc e he j a ha
  exact ⟨d, hdD, hd, hda, k, reading_injective j d k hk (fun b hb => hind d b hd hb), hk⟩

end Scotts.Forcing.ProductAlgebra
end Mod_Scotts_Forcing_ProductHomLocalization

section Mod_Scotts_Arithmetic_NoCoinitialSequence
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The target-specific arithmetic obstruction: a countably saturated
elementary extension of the naturals has no countable coinitial sequence in
its nonstandard part. The order is given by an actual arithmetic formula. -/

open FirstOrder FirstOrder.Language Scotts.ModelTheory

namespace Scotts.Arithmetic.NoCoinitialSequence

noncomputable section

/-- `x < y` means `∃ z, x + z + 1 = y` in the arithmetic language. -/
def lessFormula : language.Formula (Fin 2) :=
  ((.func (.inl .add) ![.func (.inl .add)
      ![.var (.inl 0), .var (.inr 0)], .func (.inl .one) Fin.elim0] :
      language.Term (Fin 2 ⊕ Fin 1)).bdEqual
    (.var (.inl 1))).ex

def Less {M : Type*} [language.Structure M] (x y : M) : Prop :=
  lessFormula.Realize ![x, y]

@[simp] private theorem nat_add (v : Fin 2 → ℕ) :
    Structure.funMap (L := language) (.inl .add) v = v 0 + v 1 := rfl
@[simp] private theorem nat_one (v : Fin 0 → ℕ) :
    Structure.funMap (L := language) (.inl .one) v = 1 := rfl

theorem less_nat (m n : ℕ) : Less m n ↔ m < n := by
  simp only [Less, lessFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.Realize, Term.bdEqual, Term.realize, nat_add, nat_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_zero]
  constructor
  · rintro ⟨z, hz⟩
    omega
  · intro h
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    exact ⟨z, by omega⟩

theorem less_elementary {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (m n : ℕ) : Less (e m) (e n) ↔ m < n := by
  have he := e.map_formula lessFormula ![m, n]
  have hv : e ∘ ![m, n] = ![e m, e n] := by funext i; fin_cases i <;> rfl
  rw [hv] at he
  exact he.trans (less_nat m n)

/-- Universal finite-arity truths transfer at all elements of the extension. -/
theorem forall_formula_of_elementaryEmbedding {L : Language} {M N : Type*}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N)
    {n : ℕ} (φ : L.Formula (Fin n)) (h : ∀ v : Fin n → M, φ.Realize v) :
    ∀ v : Fin n → N, φ.Realize v := by
  let σ : L.Sentence := (BoundedFormula.relabel Sum.inr φ).alls
  have hσ : M ⊨ σ := by
    change (BoundedFormula.relabel Sum.inr φ).alls.Realize default
    rw [BoundedFormula.realize_alls]
    intro v
    exact (Formula.realize_relabel_sumInr φ).mpr (h v)
  have hs := (e.map_sentence σ).mp hσ
  change (BoundedFormula.relabel Sum.inr φ).alls.Realize default at hs
  rw [BoundedFormula.realize_alls] at hs
  exact fun v => (Formula.realize_relabel_sumInr φ).mp (hs v)

def asymmetryFormula : language.Formula (Fin 2) :=
  lessFormula.imp (lessFormula.relabel ![1, 0]).not

theorem asymmetryFormula_realize {M : Type*} [language.Structure M] (v : Fin 2 → M) :
    asymmetryFormula.Realize v ↔ (Less (v 0) (v 1) → ¬ Less (v 1) (v 0)) := by
  rw [asymmetryFormula, Formula.realize_imp, Formula.realize_not, Formula.realize_relabel]
  have h₁ : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  have h₂ : v ∘ ![1, 0] = ![v 1, v 0] := by funext i; fin_cases i <;> rfl
  rw [h₂]
  simp only [Less, h₁]

theorem less_asymm {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) {x y : M} (hxy : Less x y) : ¬ Less y x := by
  have h := forall_formula_of_elementaryEmbedding e asymmetryFormula (fun v =>
    (asymmetryFormula_realize v).mpr fun hv => by
      rw [less_nat] at hv ⊢
      exact Nat.not_lt.mpr hv.le)
  exact ((asymmetryFormula_realize ![x, y]).mp (h ![x, y])) hxy

theorem less_irrefl {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (x : M) : ¬ Less x x := fun h => less_asymm e h h

def InfinitelyLarge {M : Type*} [language.Structure M] (e : ℕ ↪ₑ[language] M) (x : M) : Prop :=
  ∀ n : ℕ, Less (e n) x

def parameterLess {M : Type*} (a b : M ⊕ Unit) : language.Formula (M ⊕ Unit) :=
  lessFormula.relabel ![a, b]

theorem parameterLess_realize {M : Type*} [language.Structure M]
    (a b : M ⊕ Unit) (x : M) :
    RealizesWithParameters x (parameterLess a b) ↔
      Less (Sum.elim id (fun _ => x) a) (Sum.elim id (fun _ => x) b) := by
  rw [RealizesWithParameters, parameterLess, Formula.realize_relabel]
  have hv : (Sum.elim id (fun _ : Unit => x)) ∘ ![a, b] =
      ![Sum.elim id (fun _ => x) a, Sum.elim id (fun _ => x) b] := by
    funext i; fin_cases i <;> rfl
  rw [hv]
  rfl

theorem exists_infinitelyLarge {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (hs : CountablySaturated language M) :
    ∃ x : M, InfinitelyLarge e x := by
  classical
  let φ : ℕ → language.Formula (M ⊕ Unit) := fun i =>
    parameterLess (Sum.inl (e i)) (Sum.inr ())
  have hf : ∀ s : Finset ℕ, ∃ x : M, ∀ i ∈ s, RealizesWithParameters x (φ i) := by
    intro s
    let k := s.sup id + 1
    refine ⟨e k, fun i hi => (parameterLess_realize _ _ (e k)).mpr ?_⟩
    exact (less_elementary e i k).mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  obtain ⟨x, hx⟩ := hs.realize_sequence φ hf
  exact ⟨x, fun i => (parameterLess_realize _ _ x).mp (hx i)⟩

/-- Saturation places a further nonstandard element strictly below every
member of any prescribed countable sequence of nonstandard elements. -/
theorem exists_infinitelyLarge_below_sequence {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (hs : CountablySaturated language M)
    (c : ℕ → M) (hc : ∀ i, InfinitelyLarge e (c i)) :
    ∃ x : M, InfinitelyLarge e x ∧ ∀ i, Less x (c i) := by
  classical
  let φ : ℕ → language.Formula (M ⊕ Unit) := fun i =>
    parameterLess (Sum.inl (e i)) (Sum.inr ()) ⊓
      parameterLess (Sum.inr ()) (Sum.inl (c i))
  have hφ (i : ℕ) (x : M) : RealizesWithParameters x (φ i) ↔
      Less (e i) x ∧ Less x (c i) := by
    change (φ i).Realize (Sum.elim id (fun _ : Unit => x)) ↔ _
    rw [show φ i = parameterLess (Sum.inl (e i)) (Sum.inr ()) ⊓
      parameterLess (Sum.inr ()) (Sum.inl (c i)) from rfl, Formula.realize_inf]
    exact and_congr (parameterLess_realize _ _ x) (parameterLess_realize _ _ x)
  have hf : ∀ s : Finset ℕ, ∃ x : M, ∀ i ∈ s, RealizesWithParameters x (φ i) := by
    intro s
    let k := s.sup id + 1
    refine ⟨e k, fun i hi => (hφ i (e k)).mpr ⟨?_, hc i k⟩⟩
    exact (less_elementary e i k).mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  obtain ⟨x, hx⟩ := hs.realize_sequence φ hf
  exact ⟨x, fun i => ((hφ i x).mp (hx i)).1, fun i => ((hφ i x).mp (hx i)).2⟩

theorem no_countable_coinitial_sequence {M : Type*} [language.Structure M]
    (e : ℕ ↪ₑ[language] M) (hs : CountablySaturated language M)
    (c : ℕ → M) (hc : ∀ i, InfinitelyLarge e (c i)) :
    ¬ (∀ x : M, InfinitelyLarge e x → ∃ i, c i = x ∨ Less (c i) x) := by
  intro hcoin
  obtain ⟨x, hx, hxc⟩ := exists_infinitelyLarge_below_sequence e hs c hc
  obtain ⟨i, hi | hi⟩ := hcoin x hx
  · exact less_irrefl e x (hi ▸ hxc i)
  · exact less_asymm e (hxc i) hi

end

end Scotts.Arithmetic.NoCoinitialSequence
end Mod_Scotts_Arithmetic_NoCoinitialSequence

section Mod_Scotts_Arithmetic_SaturatedModels
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Saturated elementary extensions of the natural numbers under CH

This combines the actual ultrapower existence theorem with transfinite
back-and-forth uniqueness and the explicit binary-digit standard system.
These are theorems in Lean's ambient metatheory. An internal first-order
ZFC interpretation is a separate obligation, not asserted by this file.
-/

open FirstOrder Scotts.ModelTheory

namespace Scotts.Arithmetic

/-- Under CH there is a countably saturated elementary extension of the
standard naturals of size aleph one, with full binary standard system;
every other such saturated elementary extension is isomorphic to it. -/
theorem saturated_natural_extension_exists_unique_aleph_one
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ (N : Type) (s : language.Structure N),
      letI := s
      Nonempty (ℕ ↪ₑ[language] N) ∧
      CountablySaturated language N ∧
      Cardinal.mk N = Cardinal.aleph 1 ∧
      standardSystem N arithmeticDigitFormula = Set.univ ∧
      ∀ (P : Type) (sP : language.Structure P),
        letI := sP
        Nonempty (ℕ ↪ₑ[language] P) →
        CountablySaturated language P →
        Cardinal.mk P = Cardinal.aleph 1 →
        Nonempty (N ≃[language] P) := by
  let N := CountableUltrapower ℕ
  let e : ℕ ↪ₑ[language] N := CountableUltrapower.diagonal
  have hN : CountablySaturated language N := CountableUltrapower.countablySaturated
  have hcard : Cardinal.mk N = Cardinal.aleph 1 :=
    CountableUltrapower.cardinal_eq_aleph_one (L := language) hCH
  refine ⟨N, inferInstance, ⟨e⟩, hN, hcard,
    full_arithmetic_standardSystem_of_countablySaturated e hN, ?_⟩
  intro P sP hP hpSat hpCard
  let := sP
  obtain ⟨eP⟩ := hP
  exact saturated_elementary_extensions_unique_aleph_one e eP hN hpSat hcard hpCard

end Scotts.Arithmetic
end Mod_Scotts_Arithmetic_SaturatedModels

section Mod_Scotts_SetTheory_RankGraphs
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Set-coded recursion for the von Neumann hierarchy

The recursion predicate uses only sets, membership, and ordered pairs. It is
therefore suitable for a literal first-order definition of rank segments.
Its agreement with the actual von Neumann hierarchy is proved here.
-/

namespace Scotts.SetTheory.RankGraphs

universe u

/-- A set graph for the hierarchy through the indicated ordinal. -/
def IsRankHierarchy (θ h : ZFSet.{u}) : Prop :=
  (∀ i ∈ insert θ θ, ∃ V, ZFSet.pair i V ∈ h ∧
    ∀ W, ZFSet.pair i W ∈ h → W = V) ∧
  (∀ z ∈ h, ∃ i ∈ insert θ θ, ∃ V, z = ZFSet.pair i V) ∧
  (∀ i V, ZFSet.pair i V ∈ h → ∀ x,
    x ∈ V ↔ ∃ j ∈ i, ∃ U, ZFSet.pair j U ∈ h ∧ x ⊆ U)

noncomputable def rankGraph (θ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun β : Set.Iic θ => ZFSet.pair β.val.toZFSet (ZFSet.vonNeumann β.val)

theorem pair_mem_rankGraph {θ β : Ordinal.{u}} {V : ZFSet.{u}} :
    ZFSet.pair β.toZFSet V ∈ rankGraph θ ↔ β ≤ θ ∧ V = ZFSet.vonNeumann β := by
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := ZFSet.mem_range.mp h
    obtain ⟨heq, hV⟩ := ZFSet.pair_inj.mp hγ
    have hγβ : γ.val = β := Ordinal.toZFSet_injective heq
    exact ⟨hγβ ▸ γ.property, hV.symm.trans (congrArg ZFSet.vonNeumann hγβ)⟩
  · rintro ⟨hβ, rfl⟩
    exact ZFSet.mem_range_self
      (f := fun γ : Set.Iic θ => ZFSet.pair γ.val.toZFSet (ZFSet.vonNeumann γ.val)) ⟨β, hβ⟩

theorem mem_ordinal_successor {θ : Ordinal.{u}} {i : ZFSet.{u}} :
    i ∈ insert θ.toZFSet θ.toZFSet ↔ ∃ β ≤ θ, β.toZFSet = i := by
  rw [← Ordinal.toZFSet_add_one, Ordinal.mem_toZFSet_iff]
  exact ⟨fun ⟨β, hβ, hi⟩ => ⟨β, Order.lt_succ_iff.mp hβ, hi⟩,
    fun ⟨β, hβ, hi⟩ => ⟨β, Order.lt_succ_iff.mpr hβ, hi⟩⟩

theorem rankGraph_spec (θ : Ordinal.{u}) : IsRankHierarchy θ.toZFSet (rankGraph θ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨β, hβ, rfl⟩ := mem_ordinal_successor.mp hi
    exact ⟨ZFSet.vonNeumann β, pair_mem_rankGraph.mpr ⟨hβ, rfl⟩,
      fun W hW => (pair_mem_rankGraph.mp hW).2⟩
  · intro z hz
    obtain ⟨β, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨β.val.toZFSet, mem_ordinal_successor.mpr ⟨β.val, β.property, rfl⟩, _, rfl⟩
  · intro i V hi x
    obtain ⟨β, hβ⟩ := ZFSet.mem_range.mp hi
    obtain ⟨heq, hV⟩ := ZFSet.pair_inj.mp hβ
    rw [← heq, ← hV, ZFSet.mem_vonNeumann']
    constructor
    · rintro ⟨γ, hγ, hx⟩
      exact ⟨γ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ,
        ZFSet.vonNeumann γ, pair_mem_rankGraph.mpr ⟨hγ.le.trans β.property, rfl⟩, hx⟩
    · rintro ⟨j, hj, U, hU, hx⟩
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
      exact ⟨γ, hγ, (pair_mem_rankGraph.mp hU).2 ▸ hx⟩

/-- The displayed set recursion forces every value to be the genuine rank segment. -/
theorem hierarchy_value {θ β : Ordinal.{u}} {h V : ZFSet.{u}}
    (hh : IsRankHierarchy θ.toZFSet h) (hβ : β ≤ θ)
    (hV : ZFSet.pair β.toZFSet V ∈ h) : V = ZFSet.vonNeumann β := by
  induction β using WellFoundedLT.induction generalizing V with
  | ind β ih =>
      apply ZFSet.ext
      intro x
      rw [hh.2.2 _ _ hV, ZFSet.mem_vonNeumann']
      constructor
      · rintro ⟨j, hj, U, hU, hx⟩
        obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
        exact ⟨γ, hγ, (ih γ hγ (hγ.le.trans hβ) hU) ▸ hx⟩
      · rintro ⟨γ, hγ, hx⟩
        obtain ⟨U, hU, _⟩ := hh.1 γ.toZFSet
          (mem_ordinal_successor.mpr ⟨γ, hγ.le.trans hβ, rfl⟩)
        refine ⟨γ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγ, U, hU, ?_⟩
        rw [ih γ hγ (hγ.le.trans hβ) hU]
        exact hx

theorem rank_level_iff (θ : Ordinal.{u}) (V : ZFSet.{u}) :
    (∃ h, IsRankHierarchy θ.toZFSet h ∧ ZFSet.pair θ.toZFSet V ∈ h) ↔
      V = ZFSet.vonNeumann θ := by
  constructor
  · rintro ⟨h, hh, hV⟩
    exact hierarchy_value hh le_rfl hV
  · rintro rfl
    exact ⟨rankGraph θ, rankGraph_spec θ, pair_mem_rankGraph.mpr ⟨le_rfl, rfl⟩⟩

end Scotts.SetTheory.RankGraphs
end Mod_Scotts_SetTheory_RankGraphs

section Mod_Scotts_FOL_PureDefinability
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Elimination of the expanded set-theory language

The definability notion used here is Mathlib's actual first-order `Set.Definable`: its witnesses
are formulas with proved semantics. It is unrelated to the set-sized-range typeclass named
`ZFSet.Definable`. We construct pure-membership definitions of the expanded language's functions
and use the verified logical closure operations to eliminate those function symbols.
-/

open FirstOrder FirstOrder.Language

namespace Scotts.FOL.PureDefinability

open Scotts.SetTheory Scotts.SetTheory.AssignmentGraphs Scotts.SetTheory.SatisfactionCodes

abbrev PureDefinable {α : Type*} (p : (α → ZFSet.{0}) → Prop) : Prop :=
  (∅ : Set ZFSet.{0}).Definable membershipLanguage {v | p v}

theorem PureDefinable.congr {α : Type*} {p q : (α → ZFSet.{0}) → Prop}
    (h : PureDefinable p) (heq : ∀ v, p v ↔ q v) : PureDefinable q := by
  convert h using 1
  ext v
  exact (heq v).symm

theorem eq_definable {α : Type*} (i j : α) : PureDefinable (fun v => v i = v j) :=
  (membershipLanguage.definableFun_var i).ofPred_eq (membershipLanguage.definableFun_var j)

theorem mem_definable {α : Type*} (i j : α) : PureDefinable (fun v => v i ∈ v j) := by
  rw [PureDefinable, Set.empty_definable_iff]
  refine ⟨Relations.formula₂ (L := membershipLanguage) MembershipRelation.mem (.var i) (.var j), ?_⟩
  ext v
  rfl

theorem PureDefinable.not {α : Type*} {p : (α → ZFSet.{0}) → Prop}
    (h : PureDefinable p) : PureDefinable (fun v => ¬p v) := h.compl

theorem PureDefinable.and {α : Type*} {p q : (α → ZFSet.{0}) → Prop}
    (hp : PureDefinable p) (hq : PureDefinable q) : PureDefinable (fun v => p v ∧ q v) :=
  hp.inter hq

theorem PureDefinable.or {α : Type*} {p q : (α → ZFSet.{0}) → Prop}
    (hp : PureDefinable p) (hq : PureDefinable q) : PureDefinable (fun v => p v ∨ q v) :=
  hp.union hq

theorem PureDefinable.imp {α : Type*} {p q : (α → ZFSet.{0}) → Prop}
    (hp : PureDefinable p) (hq : PureDefinable q) : PureDefinable (fun v => p v → q v) := by
  exact (hp.not.or hq).congr (fun _ => by tauto)

theorem PureDefinable.iff {α : Type*} {p q : (α → ZFSet.{0}) → Prop}
    (hp : PureDefinable p) (hq : PureDefinable q) : PureDefinable (fun v => p v ↔ q v) :=
  ((hp.imp hq).and (hq.imp hp)).congr (fun _ => iff_def.symm)

theorem PureDefinable.all {α : Type*} {p : (α → ZFSet.{0}) → ZFSet.{0} → Prop}
    (h : PureDefinable (fun w : α ⊕ Unit → ZFSet.{0} => p (w ∘ Sum.inl) (w (Sum.inr ())))) :
    PureDefinable (fun v => ∀ x, p v x) := by
  have hh := h.forall_of_finite
  apply PureDefinable.congr hh
  intro v
  change (∀ u : Unit → ZFSet.{0}, p v (u ())) ↔ ∀ x, p v x
  exact ⟨fun h x => h (fun _ => x), fun h u => h (u ())⟩

theorem PureDefinable.ex {α : Type*} {p : (α → ZFSet.{0}) → ZFSet.{0} → Prop}
    (h : PureDefinable (fun w : α ⊕ Unit → ZFSet.{0} => p (w ∘ Sum.inl) (w (Sum.inr ())))) :
    PureDefinable (fun v => ∃ x, p v x) := by
  have hh := h.exists_of_finite
  apply PureDefinable.congr hh
  intro v
  change (∃ u : Unit → ZFSet.{0}, p v (u ())) ↔ ∃ x, p v x
  exact ⟨fun ⟨u, hu⟩ => ⟨u (), hu⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

theorem empty_definable {α : Type*} (i : α) : PureDefinable (fun v => v i = ∅) := by
  have h : PureDefinable (fun v : α → ZFSet.{0} => ∀ x, ¬x ∈ v i) :=
    PureDefinable.all (mem_definable (Sum.inr ()) (Sum.inl i)).not
  exact h.congr (fun v => by simp [ZFSet.ext_iff])

theorem subset_definable {α : Type*} (i j : α) : PureDefinable (fun v => v i ⊆ v j) := by
  have h : PureDefinable (fun v : α → ZFSet.{0} => ∀ x, x ∈ v i → x ∈ v j) :=
    PureDefinable.all ((mem_definable (Sum.inr ()) (Sum.inl i)).imp
      (mem_definable (Sum.inr ()) (Sum.inl j)))
  exact h.congr (fun _ => ZFSet.subset_def.symm)

theorem succ_definable {α : Type*} (i j : α) :
    PureDefinable (fun v => v j = insert (v i) (v i)) := by
  have h : PureDefinable (fun v : α → ZFSet.{0} =>
      ∀ z, z ∈ v j ↔ z = v i ∨ z ∈ v i) :=
    PureDefinable.all ((mem_definable (Sum.inr ()) (Sum.inl j)).iff
      ((eq_definable (Sum.inr ()) (Sum.inl i)).or (mem_definable (Sum.inr ()) (Sum.inl i))))
  exact h.congr (fun _ => by simp [ZFSet.ext_iff])

theorem powerset_definable {α : Type*} (i j : α) :
    PureDefinable (fun v => v j = ZFSet.powerset (v i)) := by
  have h : PureDefinable (fun v : α → ZFSet.{0} => ∀ z, z ∈ v j ↔ z ⊆ v i) :=
    PureDefinable.all ((mem_definable (Sum.inr ()) (Sum.inl j)).iff
      (subset_definable (Sum.inr ()) (Sum.inl i)))
  exact h.congr (fun _ => by simp [ZFSet.ext_iff])

theorem union_definable {α : Type*} (i j : α) :
    PureDefinable (fun v => v j = ZFSet.sUnion (v i)) := by
  have h : PureDefinable (fun v : α → ZFSet.{0} =>
      ∀ z, z ∈ v j ↔ ∃ y, y ∈ v i ∧ z ∈ y) := by
    apply PureDefinable.all
    apply PureDefinable.iff (mem_definable (Sum.inr ()) (Sum.inl j))
    apply PureDefinable.ex
    exact (mem_definable (Sum.inr ()) (Sum.inl (Sum.inl i))).and
      (mem_definable (Sum.inl (Sum.inr ())) (Sum.inr ()))
  exact h.congr (fun _ => by simp [ZFSet.ext_iff, ZFSet.mem_sUnion])

theorem singleton_definable {α : Type*} (i j : α) :
    PureDefinable (fun v => v j = ({v i} : ZFSet.{0})) := by
  have h : PureDefinable (fun v : α → ZFSet.{0} => ∀ z, z ∈ v j ↔ z = v i) :=
    PureDefinable.all ((mem_definable (Sum.inr ()) (Sum.inl j)).iff
      (eq_definable (Sum.inr ()) (Sum.inl i)))
  exact h.congr (fun _ => by simp [ZFSet.ext_iff])

theorem unorderedPair_definable {α : Type*} (i j k : α) :
    PureDefinable (fun v => v k = ({v i, v j} : ZFSet.{0})) := by
  have h : PureDefinable (fun v : α → ZFSet.{0} =>
      ∀ z, z ∈ v k ↔ z = v i ∨ z = v j) :=
    PureDefinable.all ((mem_definable (Sum.inr ()) (Sum.inl k)).iff
      ((eq_definable (Sum.inr ()) (Sum.inl i)).or (eq_definable (Sum.inr ()) (Sum.inl j))))
  exact h.congr (fun _ => by simp [ZFSet.ext_iff])

theorem pair_definable {α : Type*} (i j k : α) :
    PureDefinable (fun v => v k = ZFSet.pair (v i) (v j)) := by
  have h : PureDefinable (fun v : α → ZFSet.{0} =>
      ∀ z, z ∈ v k ↔ z = ({v i} : ZFSet.{0}) ∨ z = ({v i, v j} : ZFSet.{0})) :=
    PureDefinable.all ((mem_definable (Sum.inr ()) (Sum.inl k)).iff
      ((singleton_definable (Sum.inl i) (Sum.inr ())).or
        (unorderedPair_definable (Sum.inl i) (Sum.inl j) (Sum.inr ()))))
  exact h.congr (fun _ => by simp [ZFSet.ext_iff, ZFSet.pair])

def IsInductive (A : ZFSet.{0}) : Prop := ∅ ∈ A ∧ ∀ x ∈ A, insert x x ∈ A

theorem inductive_definable {α : Type*} (i : α) :
    PureDefinable (fun v => IsInductive (v i)) := by
  have hz : PureDefinable (fun v : α → ZFSet.{0} => ∃ z, z = ∅ ∧ z ∈ v i) :=
    PureDefinable.ex ((empty_definable (Sum.inr ())).and
      (mem_definable (Sum.inr ()) (Sum.inl i)))
  have hs : PureDefinable (fun v : α → ZFSet.{0} =>
      ∀ z, z ∈ v i → ∃ w, w = insert z z ∧ w ∈ v i) := by
    apply PureDefinable.all
    apply PureDefinable.imp (mem_definable (Sum.inr ()) (Sum.inl i))
    apply PureDefinable.ex
    exact (succ_definable (Sum.inl (Sum.inr ())) (Sum.inr ())).and
      (mem_definable (Sum.inr ()) (Sum.inl (Sum.inl i)))
  exact (hz.and hs).congr (fun _ => by simp [IsInductive])

theorem omega_inductive : IsInductive ZFSet.omega :=
  ⟨ZFSet.omega_zero, fun _ hx => ZFSet.omega_succ hx⟩

theorem omega_subset_of_inductive {A : ZFSet.{0}} (h : IsInductive A) : ZFSet.omega ⊆ A := by
  intro x hx
  obtain ⟨n, rfl⟩ := mem_omega_iff_natSet.mp hx
  clear hx
  induction n with
  | zero => simpa using h.1
  | succ n ih => rw [natSet_succ]; exact h.2 _ ih

theorem omega_definable {α : Type*} (i : α) :
    PureDefinable (fun v => v i = ZFSet.omega) := by
  have h : PureDefinable (fun v : α → ZFSet.{0} =>
      IsInductive (v i) ∧ ∀ Y, IsInductive Y → v i ⊆ Y) :=
    (inductive_definable i).and (PureDefinable.all
      ((inductive_definable (Sum.inr ())).imp (subset_definable (Sum.inl i) (Sum.inr ()))))
  apply h.congr
  intro v
  constructor
  · rintro ⟨hi, hleast⟩
    exact ZFSet.ext fun z => ⟨fun hz => hleast ZFSet.omega omega_inductive hz,
      fun hz => omega_subset_of_inductive hi hz⟩
  · intro heq
    rw [heq]
    exact ⟨omega_inductive, fun _ hI => omega_subset_of_inductive hI⟩

/-- Every expanded-language function symbol has a parameter-free pure-membership graph. -/
theorem function_definable {n : ℕ} (f : Erdos501.FOL.Func n) :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage
      (Structure.funMap (L := Erdos501.FOL.L) f : (Fin n → ZFSet.{0}) → ZFSet.{0}) := by
  change PureDefinable (fun v : Option (Fin n) → ZFSet.{0} =>
    Structure.funMap (L := Erdos501.FOL.L) f (v ∘ some) = v none)
  cases f with
  | emptyset => exact (empty_definable none).congr (fun _ => eq_comm)
  | omega => exact (omega_definable none).congr (fun _ => eq_comm)
  | powerset => exact (powerset_definable (some 0) none).congr (fun _ => eq_comm)
  | union => exact (union_definable (some 0) none).congr (fun _ => eq_comm)
  | pair => exact (pair_definable (some 0) (some 1) none).congr (fun _ => eq_comm)

/-- Actual interpretation of any expanded term is a pure-membership definable function. -/
theorem term_definable {α : Type*} (t : Erdos501.FOL.L.Term α) :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage
      (fun v : α → ZFSet.{0} => t.realize v) := by
  induction t with
  | var i => exact membershipLanguage.definableFun_var i
  | func f ts ih => exact (function_definable f).comp (fun i => ih i)

theorem boundedTerm_definable {n : ℕ} (t : Erdos501.FOL.L.Term (Empty ⊕ Fin n)) :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage
      (fun v : Fin n → ZFSet.{0} => t.realize (Sum.elim default v)) := by
  have h := term_definable (t.relabel (Sum.elim Empty.elim id))
  have heq : (fun v : Fin n → ZFSet.{0} =>
      (t.relabel (Sum.elim Empty.elim id)).realize v) =
      (fun v => t.realize (Sum.elim default v)) := by
    funext v
    rw [Term.realize_relabel]
    apply congrArg t.realize
    funext i
    cases i with
    | inl e => exact e.elim
    | inr i => rfl
  rwa [heq] at h

theorem membership_of_definable {α : Type*} {f g : (α → ZFSet.{0}) → ZFSet.{0}}
    (hf : (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage f)
    (hg : (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage g) :
    PureDefinable (fun v => f v ∈ g v) := by
  have hm : (∅ : Set ZFSet.{0}).DefinableMap membershipLanguage
      (fun v => ![f v, g v]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact (mem_definable (0 : Fin 2) 1).preimage_map hm

theorem forall_snoc_definable {n : ℕ} {p : (Fin (n + 1) → ZFSet.{0}) → Prop}
    (h : PureDefinable p) : PureDefinable (fun v : Fin n → ZFSet.{0} =>
      ∀ x, p (Fin.snoc v x)) := by
  apply PureDefinable.all
  let f : Fin (n + 1) → Fin n ⊕ Unit := Fin.lastCases (Sum.inr ()) Sum.inl
  have hh := h.preimage_comp f
  apply PureDefinable.congr hh
  intro w
  have heq : w ∘ f = Fin.snoc (w ∘ Sum.inl) (w (Sum.inr ())) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [f]
  exact Iff.of_eq (congrArg p heq)

/-- Function elimination through actual formula syntax, including quantified formulas. -/
theorem boundedFormula_definable {n : ℕ}
    (φ : Erdos501.FOL.L.BoundedFormula Empty n) :
    PureDefinable (fun v : Fin n → ZFSet.{0} => φ.Realize default v) := by
  induction φ with
  | falsum => exact Set.definable_empty
  | equal t₁ t₂ => exact (boundedTerm_definable t₁).ofPred_eq (boundedTerm_definable t₂)
  | rel r ts =>
    cases r
    exact membership_of_definable (boundedTerm_definable (ts 0)) (boundedTerm_definable (ts 1))
  | imp φ ψ ihφ ihψ => exact ihφ.imp ihψ
  | all φ ih => exact forall_snoc_definable ih

/-- Every actual expanded formula with finite free variables has an equivalent genuine
pure-membership formula in standard `ZFSet`. -/
theorem exists_pureFormula {n : ℕ} (φ : Erdos501.FOL.L.Formula (Fin n)) :
    ∃ ψ : membershipLanguage.Formula (Fin n),
      ∀ v : Fin n → ZFSet.{0}, ψ.Realize v ↔ φ.Realize v := by
  have hd := boundedFormula_definable (BoundedFormula.relabel Sum.inr φ)
  obtain ⟨ψ, hψ⟩ := Set.empty_definable_iff.mp hd
  refine ⟨ψ, fun v => ?_⟩
  have h := Set.ext_iff.mp hψ v
  exact h.symm.trans (Formula.realize_relabel_sumInr φ)

noncomputable def pureFormula {n : ℕ} (φ : Erdos501.FOL.L.Formula (Fin n)) :
    membershipLanguage.Formula (Fin n) := Classical.choose (exists_pureFormula φ)

theorem pureFormula_realize {n : ℕ} (φ : Erdos501.FOL.L.Formula (Fin n))
    (v : Fin n → ZFSet.{0}) : (pureFormula φ).Realize v ↔ φ.Realize v :=
  Classical.choose_spec (exists_pureFormula φ) v

theorem pair_function_definable {α : Type*} {f g : (α → ZFSet.{0}) → ZFSet.{0}}
    (hf : (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage f)
    (hg : (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage g) :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage (fun v => ZFSet.pair (f v) (g v)) := by
  apply (function_definable Erdos501.FOL.Func.pair).comp (g := fun v => ![f v, g v])
  intro i
  fin_cases i
  · exact hf
  · exact hg

theorem powerset_function_definable {α : Type*} {f : (α → ZFSet.{0}) → ZFSet.{0}}
    (hf : (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage f) :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage (fun v => ZFSet.powerset (f v)) := by
  apply (function_definable Erdos501.FOL.Func.powerset).comp (g := fun v => ![f v])
  intro i
  fin_cases i
  exact hf

theorem succ_function_definable {α : Type*} {f : (α → ZFSet.{0}) → ZFSet.{0}}
    (hf : (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage f) :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage (fun v => insert (f v) (f v)) := by
  have hs : (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage
      (fun v : Fin 1 → ZFSet.{0} => insert (v 0) (v 0)) :=
    (succ_definable (some (0 : Fin 1)) none).congr (fun _ => eq_comm)
  apply hs.comp (g := fun v => ![f v])
  intro i
  fin_cases i
  exact hf

theorem constant_empty_definable {α : Type*} :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage (fun _ : α → ZFSet.{0} => ∅) := by
  exact (empty_definable (none : Option α)).congr (fun _ => eq_comm)

theorem constant_natSet_definable {α : Type*} (n : ℕ) :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage
      (fun _ : α → ZFSet.{0} => natSet n) := by
  induction n with
  | zero => simpa using (constant_empty_definable (α := α))
  | succ n ih => rw [natSet_succ]; exact succ_function_definable ih

theorem constant_tag_definable {α : Type*} (n : ℕ) :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage
      (fun _ : α → ZFSet.{0} => FormulaTrees.tag n) := by
  induction n with
  | zero => simpa [FormulaTrees.tag] using (constant_empty_definable (α := α))
  | succ n ih =>
    simpa [FormulaTrees.tag, Nat.cast_add, ZFSet.vonNeumann_add_one] using
      powerset_function_definable ih

/-- Every finite tree code is definable without set parameters in pure membership. -/
theorem constant_treeCode_definable {α : Type*} (φ : FormulaTrees.Tree) :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage
      (fun _ : α → ZFSet.{0} => φ.code) := by
  induction φ with
  | falsum => exact pair_function_definable (constant_tag_definable 0) constant_empty_definable
  | equal i j =>
      exact pair_function_definable (constant_tag_definable 1)
        (pair_function_definable (constant_natSet_definable i) (constant_natSet_definable j))
  | mem i j =>
      exact pair_function_definable (constant_tag_definable 2)
        (pair_function_definable (constant_natSet_definable i) (constant_natSet_definable j))
  | imp φ ψ ihφ ihψ =>
      exact pair_function_definable (constant_tag_definable 3)
        (pair_function_definable ihφ ihψ)
  | all φ ih => exact pair_function_definable (constant_tag_definable 4) ih

/-- Each fixed finite arity has a parameter-free formula for its actual indexed graph. -/
theorem assignmentGraph_definable (n : ℕ) :
    (∅ : Set ZFSet.{0}).DefinableFun membershipLanguage
      (assignmentGraph : (Fin n → ZFSet.{0}) → ZFSet.{0}) := by
  have hentry (i : Fin n) : PureDefinable
      (fun w : Option (Fin n) ⊕ Unit → ZFSet.{0} =>
        w (Sum.inr ()) = ZFSet.pair (natSet i.val) (w (Sum.inl (some i)))) :=
    (membershipLanguage.definableFun_var (Sum.inr ())).ofPred_eq
      (pair_function_definable (constant_natSet_definable i.val)
        (membershipLanguage.definableFun_var (Sum.inl (some i))))
  have hentries : PureDefinable
      (fun w : Option (Fin n) ⊕ Unit → ZFSet.{0} =>
        ∃ i : Fin n, w (Sum.inr ()) = ZFSet.pair (natSet i.val) (w (Sum.inl (some i)))) := by
    have h := Set.definable_iUnion_of_finite hentry
    apply PureDefinable.congr h
    intro w
    change (w ∈ ⋃ i : Fin n,
      {v | v (Sum.inr ()) = ZFSet.pair (natSet i.val) (v (Sum.inl (some i)))}) ↔ _
    simp
  have hg : PureDefinable (fun v : Option (Fin n) → ZFSet.{0} =>
      ∀ z, z ∈ v none ↔ ∃ i : Fin n, z = ZFSet.pair (natSet i.val) (v (some i))) :=
    PureDefinable.all ((mem_definable (Sum.inr ()) (Sum.inl none)).iff hentries)
  apply hg.congr
  intro v
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [assignmentGraph, ZFSet.mem_range]
    exact (exists_congr fun _ => eq_comm).trans (h z).symm
  · intro h z
    rw [← h, assignmentGraph, ZFSet.mem_range]
    exact exists_congr fun _ => eq_comm

end Scotts.FOL.PureDefinability
end Mod_Scotts_FOL_PureDefinability

section Mod_Scotts_FOL_Satisfaction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# A concrete first-order recursion predicate for set satisfaction

The formula below uses literal finite-set tree constructors, ordered pairs, natural-number
domains, and finite assignment graphs. It does not postulate definability of a parser or of an
arbitrary computable predicate. `recursionFormula` has the three variables `(A,F,S)`: the domain,
a set of tree codes closed under subformulas, and a proposed satisfaction relation.

The first faithfulness theorem compares this actual first-order formula with its explicit
set-theoretic clauses. The subsequent theorems prove certificate existence and correctness, then
give an actual first-order satisfaction predicate for every genuine Mathlib formula. The final
syntax predicate recognizes genuine finite tree codes by their membership in every set closed
under the five constructors; it does not assume a separate coding or computability theorem.
-/

open FirstOrder FirstOrder.Language
open Erdos501.FOL

namespace Scotts.FOL.Satisfaction

open Scotts.SetTheory.FormulaTrees
open Scotts.SetTheory.SatisfactionCodes
open Scotts.SetTheory.AssignmentGraphs

namespace Sem

noncomputable def bot : ZFSet.{0} := Tree.falsum.code
noncomputable def equal (i j : ZFSet.{0}) : ZFSet.{0} := ZFSet.pair (tag 1) (ZFSet.pair i j)
noncomputable def mem (i j : ZFSet.{0}) : ZFSet.{0} := ZFSet.pair (tag 2) (ZFSet.pair i j)
noncomputable def imp (φ ψ : ZFSet.{0}) : ZFSet.{0} := ZFSet.pair (tag 3) (ZFSet.pair φ ψ)
noncomputable def all (φ : ZFSet.{0}) : ZFSet.{0} := ZFSet.pair (tag 4) φ
def holds (S n φ v : ZFSet.{0}) : Prop := ZFSet.pair φ (ZFSet.pair n v) ∈ S

def assignment (n A v : ZFSet.{0}) : Prop :=
  (∀ i ∈ n, ∃ x ∈ A, ZFSet.pair i x ∈ v ∧ ∀ y, ZFSet.pair i y ∈ v → y = x) ∧
  (∀ z ∈ v, ∃ i ∈ n, ∃ x ∈ A, z = ZFSet.pair i x)

def append (n v x w : ZFSet.{0}) : Prop :=
  ∀ z, z ∈ w ↔ z ∈ v ∨ z = ZFSet.pair n x

def succ (n m : ZFSet.{0}) : Prop := ∀ z, z ∈ m ↔ z ∈ n ∨ z = n

def subformulasClosed (F : ZFSet.{0}) : Prop :=
  (∀ φ ψ, imp φ ψ ∈ F → φ ∈ F ∧ ψ ∈ F) ∧
  (∀ φ, all φ ∈ F → φ ∈ F)

/-- The explicit set-theoretic meaning of the first-order recursion formula. -/
def recursion (A F S : ZFSet.{0}) : Prop := subformulasClosed F ∧
  ∀ n ∈ ZFSet.omega, ∀ v, assignment n A v →
    (bot ∈ F → ¬holds S n bot v) ∧
    (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, equal i j ∈ F →
      (holds S n (equal i j) v ↔
        ∃ x ∈ A, ∃ y ∈ A, ZFSet.pair i x ∈ v ∧ ZFSet.pair j y ∈ v ∧ x = y)) ∧
    (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, mem i j ∈ F →
      (holds S n (mem i j) v ↔
        ∃ x ∈ A, ∃ y ∈ A, ZFSet.pair i x ∈ v ∧ ZFSet.pair j y ∈ v ∧ x ∈ y)) ∧
    (∀ φ ψ, imp φ ψ ∈ F →
      (holds S n (imp φ ψ) v ↔ (holds S n φ v → holds S n ψ v))) ∧
    (∀ φ, all φ ∈ F → (holds S n (all φ) v ↔
      ∀ x ∈ A, ∃ m w, succ n m ∧ append n v x w ∧ holds S m φ w))

end Sem

@[simp] private theorem std_empty (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.emptyset v = ∅ := rfl

@[simp] private theorem std_omega (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.omega v = ZFSet.omega := rfl

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl

@[simp] private theorem std_pow (v : Fin 1 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.powerset v = ZFSet.powerset (v 0) := rfl

@[simp] private theorem std_mem (v : Fin 2 → ZFSet.{0}) :
    Structure.RelMap (L := L) Rel.mem v ↔ v 0 ∈ v 1 := Iff.rfl

private theorem realize_tagT (k n : ℕ) (v : Empty ⊕ Fin n → ZFSet.{0}) :
    (tagT k n).realize v = tag k := by
  induction k with
  | zero => simp [tagT, empT, tag]
  | succ k ih =>
    change ZFSet.powerset ((tagT k n).realize v) = tag (k + 1)
    rw [ih]
    simp [tag, Nat.cast_add, ZFSet.vonNeumann_add_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Faithfulness of the concrete first-order recursion predicate in standard `ZFSet`. -/
theorem recursionFormula_realize_iff (A F S : ZFSet.{0}) :
    recursionFormula.Realize default ![A, F, S] ↔ Sem.recursion A F S := by
  simp [recursionFormula, recursionF, subformulasClosedF, assignmentF, appendF,
    holdsF, botT, equalT, memT, impT, allT, andsF, isFunF, appF, succF,
    allIn, exIn, allF, exF, andF, orF, impF, iffF, notF, memF, eqF,
    BoundedFormula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff,
    Relations.boundedFormula₂, Relations.boundedFormula, Term.bdEqual,
    Term.realize, varT, pairT, omT, empT,
    Sem.recursion, Sem.subformulasClosed, Sem.assignment, Sem.append, Sem.succ,
    Sem.holds, Sem.bot, Sem.equal, Sem.mem, Sem.imp, Sem.all, Tree.code,
    realize_tagT]

private theorem pair_graph_iff {n : ℕ} (v : Fin n → ZFSet.{0}) (i : ℕ) (x : ZFSet.{0}) :
    ZFSet.pair (natSet i) x ∈ assignmentGraph v ↔ ∃ hi : i < n, x = v ⟨i, hi⟩ := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := ZFSet.mem_range.mp h
    obtain ⟨hji, hx⟩ := ZFSet.pair_inj.mp hj
    have hidx : j.val = i := natSet_injective hji
    refine ⟨hidx ▸ j.isLt, ?_⟩
    have hfin : j = ⟨i, hidx ▸ j.isLt⟩ := Fin.ext hidx
    exact hx.symm.trans (congrArg v hfin)
  · rintro ⟨hi, rfl⟩
    exact ZFSet.mem_range_self (f := fun j : Fin n => ZFSet.pair (natSet j.val) (v j)) ⟨i, hi⟩

private theorem assignment_atomic_iff {A : ZFSet.{0}} {n : ℕ} (v : Fin n → A)
    (i j : ℕ) (R : ZFSet.{0} → ZFSet.{0} → Prop) :
    (∃ x ∈ A, ∃ y ∈ A,
      ZFSet.pair (natSet i) x ∈ assignmentGraph (fun k => (v k).val) ∧
      ZFSet.pair (natSet j) y ∈ assignmentGraph (fun k => (v k).val) ∧ R x y) ↔
    ∃ hi : i < n, ∃ hj : j < n, R (v ⟨i, hi⟩).val (v ⟨j, hj⟩).val := by
  simp only [pair_graph_iff]
  constructor
  · rintro ⟨x, _, y, _, ⟨hi, rfl⟩, ⟨hj, rfl⟩, hR⟩
    exact ⟨hi, hj, hR⟩
  · rintro ⟨hi, hj, hR⟩
    exact ⟨_, (v ⟨i, hi⟩).property, _, (v ⟨j, hj⟩).property,
      ⟨hi, rfl⟩, ⟨hj, rfl⟩, hR⟩

theorem append_iff (n v x w : ZFSet.{0}) :
    Sem.append n v x w ↔ w = insert (ZFSet.pair n x) v := by
  constructor
  · intro h
    exact ZFSet.ext fun z => (h z).trans (by simp [or_comm])
  · rintro rfl
    intro z
    simp [or_comm]

theorem succ_iff (n m : ZFSet.{0}) : Sem.succ n m ↔ m = insert n n := by
  constructor
  · intro h
    exact ZFSet.ext fun z => (h z).trans (by simp [or_comm])
  · rintro rfl
    intro z
    simp [or_comm]

theorem assignmentGraph_snoc_subtype {A : ZFSet.{0}} {n : ℕ}
    (v : Fin n → A) (x : A) :
    assignmentGraph (fun i => ((Fin.snoc v x : Fin (n + 1) → A) i).val) =
      insert (ZFSet.pair (natSet n) x.val) (assignmentGraph fun i => (v i).val) := by
  change assignmentGraph (Subtype.val ∘ Fin.snoc v x) = _
  rw [Fin.comp_snoc]
  exact assignmentGraph_snoc _ _

/-- Any certificate satisfying the actual first-order recursion clauses gives the right truth
value on each genuine formula tree whose code it contains. -/
theorem recursion_holds_iff {A F S : ZFSet.{0}} (h : Sem.recursion A F S) (φ : Tree) :
    ∀ {n : ℕ} (v : Fin n → A), φ.code ∈ F →
      (Sem.holds S (natSet n) φ.code (assignmentGraph fun i => (v i).val) ↔ φ.Realize A v) := by
  induction φ with
  | falsum =>
    intro n v hφ
    have hc := h.2 (natSet n) (natSet_mem_omega n) _ (assignmentGraph_total v)
    exact iff_false_intro (hc.1 hφ)
  | equal i j =>
    intro n v hφ
    have hc := h.2 (natSet n) (natSet_mem_omega n) _ (assignmentGraph_total v)
    have he := hc.2.1 (natSet i) (natSet_mem_omega i) (natSet j) (natSet_mem_omega j) hφ
    refine he.trans ?_
    simpa only [Tree.Realize, Subtype.ext_iff] using assignment_atomic_iff v i j Eq
  | mem i j =>
    intro n v hφ
    have hc := h.2 (natSet n) (natSet_mem_omega n) _ (assignmentGraph_total v)
    exact (hc.2.2.1 (natSet i) (natSet_mem_omega i) (natSet j) (natSet_mem_omega j) hφ).trans
      (assignment_atomic_iff v i j (fun x y => x ∈ y))
  | imp φ ψ ihφ ihψ =>
    intro n v hφψ
    have hm := h.1.1 φ.code ψ.code hφψ
    have hc := h.2 (natSet n) (natSet_mem_omega n) _ (assignmentGraph_total v)
    exact (hc.2.2.2.1 φ.code ψ.code hφψ).trans (imp_congr (ihφ v hm.1) (ihψ v hm.2))
  | all φ ih =>
    intro n v hφall
    have hm := h.1.2 φ.code hφall
    have hc := h.2 (natSet n) (natSet_mem_omega n) _ (assignmentGraph_total v)
    refine (hc.2.2.2.2 φ.code hφall).trans ?_
    constructor
    · intro hall x
      obtain ⟨m, w, hsucc, happend, htrue⟩ := hall x.val x.property
      have hm' : m = natSet (n + 1) := (succ_iff _ _).mp hsucc |>.trans (natSet_succ n).symm
      have hw : w = assignmentGraph (fun i => ((Fin.snoc v x : Fin (n + 1) → A) i).val) :=
        ((append_iff _ _ _ _).mp happend).trans (assignmentGraph_snoc_subtype v x).symm
      rw [hm', hw] at htrue
      exact (ih (Fin.snoc v x) hm).mp htrue
    · intro hall x hx
      let a : A := ⟨x, hx⟩
      refine ⟨natSet (n + 1), assignmentGraph (fun i => ((Fin.snoc v a : Fin (n + 1) → A) i).val), ?_, ?_, ?_⟩
      · exact (succ_iff _ _).mpr (natSet_succ n)
      · exact (append_iff _ _ _ _).mpr (assignmentGraph_snoc_subtype v a)
      · exact (ih (Fin.snoc v a) hm).mpr (hall a)

/-- Truth of Mathlib's original formula follows from a first-order recursion certificate. -/
theorem recursionFormula_truth_iff {A F S : ZFSet.{0}}
    (h : recursionFormula.Realize default ![A, F, S]) {n : ℕ}
    (φ : Scotts.SetTheory.membershipLanguage.Formula (Fin n)) (v : Fin n → A)
    (hφ : (ofFormula (BoundedFormula.relabel Sum.inr φ)).code ∈ F) :
    Sem.holds S (natSet n) (ofFormula (BoundedFormula.relabel Sum.inr φ)).code
      (assignmentGraph fun i => (v i).val) ↔ φ.Realize v :=
  (recursion_holds_iff ((recursionFormula_realize_iff A F S).mp h) _ v hφ).trans
    (formula_tree_realize_iff φ v)

/-- A set containing the codes of all actual finite formula trees. -/
noncomputable def allTreeCodes : ZFSet.{0} := ZFSet.range Tree.code

@[simp] theorem code_mem_allTreeCodes (φ : Tree) : φ.code ∈ allTreeCodes :=
  ZFSet.mem_range_self φ

private theorem imp_mem_allTreeCodes {φ ψ : ZFSet.{0}}
    (h : Sem.imp φ ψ ∈ allTreeCodes) :
    ∃ p q : Tree, p.code = φ ∧ q.code = ψ := by
  obtain ⟨t, ht⟩ := ZFSet.mem_range.mp h
  cases t with
  | imp p q =>
    have hpq := ZFSet.pair_inj.mp (ZFSet.pair_inj.mp ht).2
    exact ⟨p, q, hpq⟩
  | falsum => simp [Tree.code, Sem.imp, ZFSet.pair_inj] at ht
  | equal i j => simp [Tree.code, Sem.imp, ZFSet.pair_inj] at ht
  | mem i j => simp [Tree.code, Sem.imp, ZFSet.pair_inj] at ht
  | all p => simp [Tree.code, Sem.imp, ZFSet.pair_inj] at ht

private theorem all_mem_allTreeCodes {φ : ZFSet.{0}}
    (h : Sem.all φ ∈ allTreeCodes) : ∃ p : Tree, p.code = φ := by
  obtain ⟨t, ht⟩ := ZFSet.mem_range.mp h
  cases t with
  | all p => exact ⟨p, (ZFSet.pair_inj.mp ht).2⟩
  | falsum => simp [Tree.code, Sem.all, ZFSet.pair_inj] at ht
  | equal i j => simp [Tree.code, Sem.all, ZFSet.pair_inj] at ht
  | mem i j => simp [Tree.code, Sem.all, ZFSet.pair_inj] at ht
  | imp p q => simp [Tree.code, Sem.all, ZFSet.pair_inj] at ht

theorem allTreeCodes_closed : Sem.subformulasClosed allTreeCodes := by
  constructor
  · intro φ ψ h
    obtain ⟨p, q, rfl, rfl⟩ := imp_mem_allTreeCodes h
    exact ⟨code_mem_allTreeCodes p, code_mem_allTreeCodes q⟩
  · intro φ h
    obtain ⟨p, rfl⟩ := all_mem_allTreeCodes h
    exact code_mem_allTreeCodes p

/-- Actual trees paired with finite assignments to a fixed set domain. -/
abbrev TreeEntry (A : ZFSet.{0}) := Σ _ : Tree, Σ n : ℕ, Fin n → A

noncomputable def treeEntryCode {A : ZFSet.{0}} (e : TreeEntry A) : ZFSet.{0} :=
  ZFSet.pair e.1.code (ZFSet.pair (natSet e.2.1)
    (assignmentGraph fun i => (e.2.2 i).val))

theorem treeEntryCode_injective (A : ZFSet.{0}) :
    Function.Injective (treeEntryCode : TreeEntry A → ZFSet.{0}) := by
  rintro ⟨φ, n, v⟩ ⟨ψ, m, w⟩ h
  obtain ⟨hφ, hn, hv⟩ := (ZFSet.pair_inj.mp h).imp_right ZFSet.pair_inj.mp
  have hφψ : φ = ψ := Tree.code_injective hφ
  have hnm : n = m := natSet_injective hn
  subst ψ
  subst m
  have hvw : v = w := by
    have hvals := assignmentGraph_injective hv
    funext i
    exact Subtype.ext (congrFun hvals i)
  subst w
  rfl

/-- The semantic satisfaction set used to witness existence of recursion certificates. -/
noncomputable def treeSatisfactionSet (A : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun e : {e : TreeEntry A // e.1.Realize A e.2.2} => treeEntryCode e.val

@[simp] theorem treeEntryCode_mem_iff {A : ZFSet.{0}} (e : TreeEntry A) :
    treeEntryCode e ∈ treeSatisfactionSet A ↔ e.1.Realize A e.2.2 := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := ZFSet.mem_range.mp h
    have he : f.val = e := treeEntryCode_injective A hf
    exact he ▸ f.property
  · intro h
    exact ZFSet.mem_range_self (⟨e, h⟩ : {e : TreeEntry A // e.1.Realize A e.2.2})

theorem treeSatisfactionSet_holds_iff {A : ZFSet.{0}} {n : ℕ}
    (φ : Tree) (v : Fin n → A) :
    Sem.holds (treeSatisfactionSet A) (natSet n) φ.code
      (assignmentGraph fun i => (v i).val) ↔ φ.Realize A v :=
  treeEntryCode_mem_iff ⟨φ, n, v⟩

/-- Existence of an actual set certificate satisfying every first-order recursion clause. -/
theorem treeSatisfactionSet_recursion (A : ZFSet.{0}) :
    Sem.recursion A allTreeCodes (treeSatisfactionSet A) := by
  refine ⟨allTreeCodes_closed, ?_⟩
  intro n hn g hg
  obtain ⟨k, rfl⟩ := mem_omega_iff_natSet.mp hn
  obtain ⟨v, rfl⟩ := totalFunctionGraph_iff_exists_assignment.mp hg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact (treeSatisfactionSet_holds_iff Tree.falsum v).not.mpr id
  · intro i hi j hj _
    obtain ⟨i, rfl⟩ := mem_omega_iff_natSet.mp hi
    obtain ⟨j, rfl⟩ := mem_omega_iff_natSet.mp hj
    refine (treeSatisfactionSet_holds_iff (Tree.equal i j) v).trans ?_
    simpa only [Tree.Realize, Subtype.ext_iff] using (assignment_atomic_iff v i j Eq).symm
  · intro i hi j hj _
    obtain ⟨i, rfl⟩ := mem_omega_iff_natSet.mp hi
    obtain ⟨j, rfl⟩ := mem_omega_iff_natSet.mp hj
    exact (treeSatisfactionSet_holds_iff (Tree.mem i j) v).trans
      (assignment_atomic_iff v i j (fun x y => x ∈ y)).symm
  · intro φ ψ hφψ
    obtain ⟨p, q, rfl, rfl⟩ := imp_mem_allTreeCodes hφψ
    exact (treeSatisfactionSet_holds_iff (Tree.imp p q) v).trans
      (imp_congr (treeSatisfactionSet_holds_iff p v).symm
        (treeSatisfactionSet_holds_iff q v).symm)
  · intro φ hφ
    obtain ⟨p, rfl⟩ := all_mem_allTreeCodes hφ
    refine (treeSatisfactionSet_holds_iff (Tree.all p) v).trans ?_
    constructor
    · intro hall x hx
      let a : A := ⟨x, hx⟩
      refine ⟨natSet (k + 1),
        assignmentGraph (fun i => ((Fin.snoc v a : Fin (k + 1) → A) i).val), ?_, ?_, ?_⟩
      · exact (succ_iff _ _).mpr (natSet_succ k)
      · exact (append_iff _ _ _ _).mpr (assignmentGraph_snoc_subtype v a)
      · exact (treeSatisfactionSet_holds_iff p (Fin.snoc v a)).mpr (hall a)
    · intro hall x
      obtain ⟨m, w, hsucc, happend, htrue⟩ := hall x.val x.property
      have hm : m = natSet (k + 1) := (succ_iff _ _).mp hsucc |>.trans (natSet_succ k).symm
      have hw : w = assignmentGraph (fun i => ((Fin.snoc v x : Fin (k + 1) → A) i).val) :=
        ((append_iff _ _ _ _).mp happend).trans (assignmentGraph_snoc_subtype v x).symm
      rw [hm, hw] at htrue
      exact (treeSatisfactionSet_holds_iff p (Fin.snoc v x)).mp htrue

/-- The concrete syntactic recursion formula has a certificate for every set domain. -/
theorem exists_recursionFormula (A : ZFSet.{0}) :
    ∃ F S, recursionFormula.Realize default ![A, F, S] ∧
      ∀ φ : Tree, φ.code ∈ F :=
  ⟨allTreeCodes, treeSatisfactionSet A,
    (recursionFormula_realize_iff _ _ _).mpr (treeSatisfactionSet_recursion A),
    code_mem_allTreeCodes⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem satisfactionFormula_realize_iff (A φ n v : ZFSet.{0}) :
    satisfactionFormula.Realize default ![A, φ, n, v] ↔
      ∃ F S, Sem.recursion A F S ∧ φ ∈ F ∧ Sem.holds S n φ v := by
  simp [satisfactionFormula, satisfactionF, recursionF, subformulasClosedF, assignmentF, appendF,
    holdsF, botT, equalT, memT, impT, allT, andsF, isFunF, appF, succF,
    allIn, exIn, allF, exF, andF, orF, impF, iffF, notF, memF, eqF,
    BoundedFormula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff,
    Relations.boundedFormula₂, Relations.boundedFormula, Term.bdEqual,
    Term.realize, varT, pairT, omT, empT,
    Sem.recursion, Sem.subformulasClosed, Sem.assignment, Sem.append, Sem.succ,
    Sem.holds, Sem.bot, Sem.equal, Sem.mem, Sem.imp, Sem.all, Tree.code,
    realize_tagT, and_assoc, exists_and_left]

/-- First-order definability of satisfaction for every genuine tree and finite assignment. -/
theorem satisfactionFormula_tree_iff {A : ZFSet.{0}} {n : ℕ}
    (φ : Tree) (v : Fin n → A) :
    satisfactionFormula.Realize default
      ![A, φ.code, natSet n, assignmentGraph fun i => (v i).val] ↔ φ.Realize A v := by
  rw [satisfactionFormula_realize_iff]
  constructor
  · rintro ⟨F, S, hrec, hφ, hholds⟩
    exact (recursion_holds_iff hrec φ v hφ).mp hholds
  · intro hφ
    exact ⟨allTreeCodes, treeSatisfactionSet A, treeSatisfactionSet_recursion A,
      code_mem_allTreeCodes φ, (treeSatisfactionSet_holds_iff φ v).mpr hφ⟩

/-- A genuine first-order set-theoretic formula defines actual Mathlib formula satisfaction.

The syntax code is obtained by the verified translation to finite trees, and the assignment code
is the actual finite graph. No semantic satisfaction predicate occurs inside the defining formula.
-/
theorem satisfactionFormula_formula_iff {A : ZFSet.{0}} {n : ℕ}
    (φ : Scotts.SetTheory.membershipLanguage.Formula (Fin n)) (v : Fin n → A) :
    satisfactionFormula.Realize default
      ![A, (ofFormula (BoundedFormula.relabel Sum.inr φ)).code, natSet n,
        assignmentGraph fun i => (v i).val] ↔ φ.Realize v :=
  (satisfactionFormula_tree_iff _ v).trans (formula_tree_realize_iff φ v)

namespace Sem

def constructorClosed (D : ZFSet.{0}) : Prop :=
  bot ∈ D ∧
  (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, equal i j ∈ D) ∧
  (∀ i ∈ ZFSet.omega, ∀ j ∈ ZFSet.omega, mem i j ∈ D) ∧
  (∀ φ ∈ D, ∀ ψ ∈ D, imp φ ψ ∈ D) ∧
  (∀ φ ∈ D, all φ ∈ D)

def treeCode (φ : ZFSet.{0}) : Prop := ∀ D, constructorClosed D → φ ∈ D

end Sem

theorem allTreeCodes_constructorClosed : Sem.constructorClosed allTreeCodes := by
  refine ⟨code_mem_allTreeCodes Tree.falsum, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨i, rfl⟩ := mem_omega_iff_natSet.mp hi
    obtain ⟨j, rfl⟩ := mem_omega_iff_natSet.mp hj
    exact code_mem_allTreeCodes (Tree.equal i j)
  · intro i hi j hj
    obtain ⟨i, rfl⟩ := mem_omega_iff_natSet.mp hi
    obtain ⟨j, rfl⟩ := mem_omega_iff_natSet.mp hj
    exact code_mem_allTreeCodes (Tree.mem i j)
  · intro φ hφ ψ hψ
    obtain ⟨p, rfl⟩ := ZFSet.mem_range.mp hφ
    obtain ⟨q, rfl⟩ := ZFSet.mem_range.mp hψ
    exact code_mem_allTreeCodes (Tree.imp p q)
  · intro φ hφ
    obtain ⟨p, rfl⟩ := ZFSet.mem_range.mp hφ
    exact code_mem_allTreeCodes (Tree.all p)

theorem code_mem_of_constructorClosed {D : ZFSet.{0}}
    (h : Sem.constructorClosed D) (φ : Tree) : φ.code ∈ D := by
  induction φ with
  | falsum => exact h.1
  | equal i j => exact h.2.1 (natSet i) (natSet_mem_omega i) (natSet j) (natSet_mem_omega j)
  | mem i j => exact h.2.2.1 (natSet i) (natSet_mem_omega i) (natSet j) (natSet_mem_omega j)
  | imp φ ψ ihφ ihψ => exact h.2.2.2.1 φ.code ihφ ψ.code ihψ
  | all φ ih => exact h.2.2.2.2 φ.code ih

/-- The set-only syntax predicate recognizes exactly the genuine finite-tree codes. -/
theorem treeCode_iff (φ : ZFSet.{0}) : Sem.treeCode φ ↔ ∃ p : Tree, p.code = φ := by
  constructor
  · intro h
    exact ZFSet.mem_range.mp (h allTreeCodes allTreeCodes_constructorClosed)
  · rintro ⟨p, rfl⟩ D hD
    exact code_mem_of_constructorClosed hD p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem treeCodeFormula_realize_iff (φ : ZFSet.{0}) :
    treeCodeFormula.Realize default ![φ] ↔ Sem.treeCode φ := by
  simp [treeCodeFormula, treeCodeF, constructorClosedF, botT, equalT, memT, impT, allT,
    andsF, allIn, allF, andF, impF, memF,
    BoundedFormula.Realize, BoundedFormula.realize_inf,
    Relations.boundedFormula₂, Relations.boundedFormula,
    varT, pairT, omT, empT,
    Sem.treeCode, Sem.constructorClosed, Sem.bot, Sem.equal, Sem.mem, Sem.imp, Sem.all,
    Tree.code, realize_tagT]

/-- First-order syntax recognition, with a proved decoder-existence characterization. -/
theorem treeCodeFormula_iff (φ : ZFSet.{0}) :
    treeCodeFormula.Realize default ![φ] ↔ ∃ p : Tree, p.code = φ :=
  (treeCodeFormula_realize_iff φ).trans (treeCode_iff φ)

/-- Every accepted code has a genuine Mathlib formula giving precisely its defined truth
relation, uniformly over all assignments at the specified arity. -/
theorem recognized_code_has_formula {c : ZFSet.{0}}
    (hc : treeCodeFormula.Realize default ![c]) (A : ZFSet.{0}) (n : ℕ) :
    ∃ φ : Scotts.SetTheory.membershipLanguage.Formula (Fin n),
      ∀ v : Fin n → A,
        satisfactionFormula.Realize default
          ![A, c, natSet n, assignmentGraph fun i => (v i).val] ↔ φ.Realize v := by
  obtain ⟨p, rfl⟩ := (treeCodeFormula_iff c).mp hc
  exact ⟨p.toFreeFormula n, fun v =>
    (satisfactionFormula_tree_iff p v).trans (p.toFreeFormula_realize_iff v).symm⟩

end Scotts.FOL.Satisfaction
end Mod_Scotts_FOL_Satisfaction

section Mod_Scotts_SetTheory_TreeDefinitions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local ordinal definitions with the object in the final variable

Appending the object to an ordinal-parameter assignment has a particularly simple set-graph
description. This file proves that this convention is equivalent to the existing reflected
definition codes, whose distinguished object variable is first. All syntax and semantics are real.
-/

open FirstOrder FirstOrder.Language

namespace Scotts.SetTheory

open FormulaTrees SatisfactionCodes

universe u

/-- The two independently introduced structures give the same membership relation. -/
theorem rankSegmentStructure_eq_setStructure (θ : Ordinal.{u}) :
    rankSegmentStructure θ = setStructure (ZFSet.vonNeumann θ) := by
  apply Structure.ext
  · funext n f
    exact Empty.elim f
  · funext n r v
    cases r
    rfl

def lastToFirst (n : ℕ) : Fin (n + 1) → Fin (n + 1) :=
  Fin.lastCases 0 Fin.succ

def firstToLast (n : ℕ) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cases (Fin.last n) Fin.castSucc

theorem cons_comp_lastToFirst {α : Type*} {n : ℕ} (x : α) (p : Fin n → α) :
    Fin.cons x p ∘ lastToFirst n = Fin.snoc p x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [lastToFirst]

theorem snoc_comp_firstToLast {α : Type*} {n : ℕ} (x : α) (p : Fin n → α) :
    Fin.snoc p x ∘ firstToLast n = Fin.cons x p := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [firstToLast]

/-- A genuine finite tree defining its final variable from ordinal parameters in a rank set. -/
structure TreeDefinitionCode where
  height : Ordinal.{u}
  arity : ℕ
  tree : Tree
  parameters : Fin arity → {α : Ordinal.{u} // α < height}

namespace TreeDefinitionCode

noncomputable def parameterValues (c : TreeDefinitionCode.{u}) :
    Fin c.arity → RankSegment c.height := fun i =>
  ⟨(c.parameters i).val.toZFSet, by
    simpa only [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet] using (c.parameters i).property⟩

noncomputable def assignment (c : TreeDefinitionCode.{u}) (x : RankSegment c.height) :
    Fin (c.arity + 1) → RankSegment c.height := Fin.snoc c.parameterValues x

def Realizes (c : TreeDefinitionCode.{u}) (x : RankSegment c.height) : Prop :=
  c.tree.Realize (ZFSet.vonNeumann c.height) (c.assignment x)

def Defines (c : TreeDefinitionCode.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ hx : x ∈ ZFSet.vonNeumann c.height,
    c.Realizes ⟨x, hx⟩ ∧ ∀ y, c.Realizes y → y.val = x

def toReflected (c : TreeDefinitionCode.{u}) : ReflectedDefinitionCode.{u} where
  height := c.height
  arity := c.arity
  formula := (c.tree.toFreeFormula (c.arity + 1)).relabel (lastToFirst c.arity)
  parameters := c.parameters

theorem toReflected_realizes (c : TreeDefinitionCode.{u}) (x : RankSegment c.height) :
    c.toReflected.Realizes x ↔ c.Realizes x := by
  change ((c.tree.toFreeFormula (c.arity + 1)).relabel (lastToFirst c.arity)).Realize
    (Fin.cons x c.parameterValues) ↔ _
  rw [rankSegmentStructure_eq_setStructure]
  let : membershipLanguage.Structure (RankSegment c.height) :=
    setStructure (ZFSet.vonNeumann c.height)
  rw [Formula.realize_relabel, cons_comp_lastToFirst]
  exact c.tree.toFreeFormula_realize_iff _

theorem toReflected_defines (c : TreeDefinitionCode.{u}) (x : ZFSet.{u}) :
    c.toReflected.Defines x ↔ c.Defines x := by
  constructor
  · rintro ⟨hx, hr, hu⟩
    exact ⟨hx, (c.toReflected_realizes _).mp hr,
      fun y hy => hu y ((c.toReflected_realizes y).mpr hy)⟩
  · rintro ⟨hx, hr, hu⟩
    exact ⟨hx, (c.toReflected_realizes _).mpr hr,
      fun y hy => hu y ((c.toReflected_realizes y).mp hy)⟩

end TreeDefinitionCode

namespace ReflectedDefinitionCode

def toTree (c : ReflectedDefinitionCode.{u}) : TreeDefinitionCode.{u} where
  height := c.height
  arity := c.arity
  tree := ofFormula (BoundedFormula.relabel Sum.inr (c.formula.relabel (firstToLast c.arity)))
  parameters := c.parameters

theorem toTree_realizes (c : ReflectedDefinitionCode.{u}) (x : RankSegment c.height) :
    c.toTree.Realizes x ↔ c.Realizes x := by
  unfold Realizes assignment
  rw [rankSegmentStructure_eq_setStructure]
  let : membershipLanguage.Structure (RankSegment c.height) :=
    setStructure (ZFSet.vonNeumann c.height)
  change (ofFormula (BoundedFormula.relabel Sum.inr
    (c.formula.relabel (firstToLast c.arity)))).Realize (ZFSet.vonNeumann c.height)
    (Fin.snoc c.parameterValues x) ↔ _
  rw [formula_tree_realize_iff, Formula.realize_relabel, snoc_comp_firstToLast]

theorem toTree_defines (c : ReflectedDefinitionCode.{u}) (x : ZFSet.{u}) :
    c.toTree.Defines x ↔ c.Defines x := by
  constructor
  · rintro ⟨hx, hr, hu⟩
    exact ⟨hx, (c.toTree_realizes _).mp hr,
      fun y hy => hu y ((c.toTree_realizes y).mpr hy)⟩
  · rintro ⟨hx, hr, hu⟩
    exact ⟨hx, (c.toTree_realizes _).mpr hr,
      fun y hy => hu y ((c.toTree_realizes y).mp hy)⟩

end ReflectedDefinitionCode

/-- The two placement conventions describe exactly the same locally ordinal-definable sets. -/
theorem exists_treeCode_iff_reflectedCode (x : ZFSet.{u}) :
    (∃ c : TreeDefinitionCode.{u}, c.Defines x) ↔
      ∃ c : ReflectedDefinitionCode.{u}, c.Defines x := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.toReflected, (c.toReflected_defines x).mpr hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c.toTree, (c.toTree_defines x).mpr hc⟩

end Scotts.SetTheory
end Mod_Scotts_SetTheory_TreeDefinitions

section Mod_Scotts_Cohen_ContinuousReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Actual continuous reading of Boolean real names. A coefficient sequence is
read by membership in its regular open sets. Outside their countably many
boundaries the reading is continuous. Countable coordinate support then gives
such a reading on the actual countable factor, and the coefficient sequence is
connected to the original `bSet` name by forced equality. This alone does not
assert regularity of arbitrary ground-real-defined relations. -/

namespace Scotts.Cohen

open Set bSet Flypitch Flypitch.Regular Flypitch.RegularOpens
open scoped Flypitch

universe u
variable {I : Type u}

def readBits (b : ℕ → Algebra I) (x : Set I) : Set ℕ := {n | x ∈ (b n).val}

def decidingOpen (b : Algebra I) : Set (Set I) := b.val ∪ (bᶜ : Algebra I).val

def readingDomain (b : ℕ → Algebra I) : Set (Set I) := ⋂ n, decidingOpen (b n)

theorem decidingOpen_isOpen (b : Algebra I) : IsOpen (decidingOpen b) :=
  (isOpen_of_isRegularOpen b.property).union (isOpen_of_isRegularOpen (bᶜ).property)

theorem decidingOpen_dense (b : Algebra I) : Dense (decidingOpen b) := by
  have h : decidingOpen b = coborder b.val := by
    rw [decidingOpen, compl_val, perp_unfold, coborder_eq_union_closure_compl]
  rw [h]
  exact dense_coborder

theorem readingDomain_isGδ (b : ℕ → Algebra I) : IsGδ (readingDomain b) :=
  IsGδ.iInter fun n => (decidingOpen_isOpen (b n)).isGδ

theorem readingDomain_residual (b : ℕ → Algebra I) :
    readingDomain b ∈ residual (Set I) :=
  countable_iInter_mem.mpr fun n => residual_of_dense_open
    (decidingOpen_isOpen (b n)) (decidingOpen_dense (b n))

theorem readingDomain_dense (b : ℕ → Algebra I) : Dense (readingDomain b) := by
  let : BaireSpace (Set I) := inferInstanceAs (BaireSpace (I → Prop))
  exact dense_of_mem_residual (readingDomain_residual b)

theorem not_mem_iff_mem_compl_on_readingDomain (b : ℕ → Algebra I)
    (x : readingDomain b) (n : ℕ) :
    x.val ∉ (b n).val ↔ x.val ∈ ((b n)ᶜ : Algebra I).val := by
  constructor
  · intro hn
    exact (Set.mem_iInter.mp x.property n).resolve_left hn
  · intro hc hb
    rw [compl_val, perp_unfold] at hc
    exact hc (subset_closure hb)

/-- The actual real-valued reading map is continuous on its dense comeagre
domain, including in an arbitrary ambient number of Cohen coordinates. -/
theorem readBits_continuousOn (b : ℕ → Algebra I) :
    ContinuousOn (readBits b) (readingDomain b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_pi
  intro n
  apply continuous_discrete_rng.mpr
  intro P
  have hpos : IsOpen {x : readingDomain b | x.val ∈ (b n).val} :=
    (isOpen_of_isRegularOpen (b n).property).preimage continuous_subtype_val
  have hneg : IsOpen {x : readingDomain b | x.val ∉ (b n).val} := by
    have he : {x : readingDomain b | x.val ∉ (b n).val} =
        {x : readingDomain b | x.val ∈ ((b n)ᶜ : Algebra I).val} :=
      Set.ext fun x => not_mem_iff_mem_compl_on_readingDomain b x n
    rw [he]
    exact (isOpen_of_isRegularOpen ((b n)ᶜ).property).preimage continuous_subtype_val
  by_cases hP : P
  · convert hpos using 1
    ext x
    simp [readBits, hP]
    rfl
  · convert hneg using 1
    ext x
    simp [readBits, hP]
    rfl

/-- Each bit of the reading has exactly the original regular open truth value,
so this reading is attached to the actual `realName`, not a replacement notion. -/
theorem readBits_bit_value (b : ℕ → Algebra I) (n : ℕ) :
    {x : Set I | n ∈ readBits b x} = (nameBits (realName b) n).val := by
  rw [nameBits_realName]
  rfl

noncomputable def factorBits (s : Set I) (b : ℕ → Algebra I)
    (hb : ∀ n, Supports s (b n).val) : ℕ → Algebra s :=
  fun n => (coordinateFactorIso s).symm ⟨b n, hb n⟩

theorem factorBits_embed (s : Set I) (b : ℕ → Algebra I)
    (hb : ∀ n, Supports s (b n).val) (n : ℕ) :
    coordinateEmbed s (factorBits s b hb n) = b n :=
  coordinateEmbed_factorIso_symm s ⟨b n, hb n⟩

theorem readBits_factor (s : Set I) (b : ℕ → Algebra I)
    (hb : ∀ n, Supports s (b n).val) (x : Set I) :
    readBits b x = readBits (factorBits s b hb) (coordinateProjection s x) := by
  ext n
  change x ∈ (b n).val ↔ coordinateProjection s x ∈ (factorBits s b hb n).val
  rw [← factorBits_embed s b hb n]
  rfl

/-- Every actual Cohen real name has a countable factor with a continuous
reading on a dense Gδ comeagre domain. Its Boolean name is forced equal to
the lift of the coefficient sequence used by that reading. -/
theorem exists_countable_continuous_reading
    {x : bSet (Algebra I)} {Γ : Algebra I} (hx : Γ ≤ x ⊆ᴮ bSet.omega) :
    ∃ (s : Set I) (b : ℕ → Algebra s), s.Countable ∧
      Γ ≤ x =ᴮ realName (fun n => coordinateEmbed s (b n)) ∧
      IsGδ (readingDomain b) ∧ readingDomain b ∈ residual (Set s) ∧
      Dense (readingDomain b) ∧ ContinuousOn (readBits b) (readingDomain b) := by
  obtain ⟨s, hsc, hs⟩ := exists_countable_nameBits_support x
  refine ⟨s, factorBits s (nameBits x) hs, hsc, ?_, readingDomain_isGδ _,
    readingDomain_residual _, readingDomain_dense _, readBits_continuousOn _⟩
  have he : (fun n => coordinateEmbed s (factorBits s (nameBits x) hs n)) = nameBits x :=
    funext (factorBits_embed s (nameBits x) hs)
  rw [he]
  exact eq_realName_of_subset_omega hx

end Scotts.Cohen
end Mod_Scotts_Cohen_ContinuousReading


