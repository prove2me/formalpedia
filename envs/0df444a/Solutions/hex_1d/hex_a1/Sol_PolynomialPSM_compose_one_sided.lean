-- Prove2me | solution 1 for PolynomialPSM.compose_one_sided
-- status  : ACCEPTED   (prove)
-- author  : @Henry Yuen
-- created : 2026-12-10T20:32:41.769328+00:00
-- url     : https://prove2.me/submissions/1eee31f0-6ee3-4045-91ea-b38fb2074226

import Definitions.hex_7c.hex_e0.Def_PolynomialPSM_Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_77.hex_ad.Def_PolynomialPSM_Ingredients
import Mathlib.Tactic.Ring

namespace PolynomialPSM

private theorem fiberCount_equiv {α β γ : Type} [Fintype α] (f : α → β) (e : β ≃ γ)
    (t : γ) : fiberCount (fun x => e (f x)) t = fiberCount f (e.symm t) := by
  classical
  unfold fiberCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact e.eq_symm_apply.symm

/-- A bijection of uniform seed spaces preserving sampled values preserves their law. -/
theorem fiberCount_eq_of_equiv {α β γ : Type} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ) (e : α ≃ β) (h : ∀ a, f a = g (e a)) (c : γ) :
    fiberCount f c = fiberCount g c := by
  classical
  unfold fiberCount
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (e.subtypeEquiv (fun a => by simpa using congrArg (· = c) (h a)))

/-- Two finite samplers with the same law admit a bijection preserving their sampled values. -/
theorem exists_equiv_of_fiberCount_eq {α β γ : Type} [Fintype α] [Fintype β]
    (f : α → γ) (g : β → γ) (h : ∀ c, fiberCount f c = fiberCount g c) :
    ∃ e : α ≃ β, ∀ a, f a = g (e a) := by
  classical
  let onFiber (c : γ) : {a // f a = c} ≃ {b // g b = c} :=
    Fintype.equivOfCardEq (by
      simpa only [Fintype.card_subtype, fiberCount] using h c)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight onFiber).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, fun a => ((onFiber (f a) ⟨a, rfl⟩).property).symm⟩

theorem sum_fiberCount {α β : Type} [Fintype α] [Fintype β] (f : α → β) :
    ∑ b, fiberCount f b = Fintype.card α := by
  classical
  simp only [fiberCount]
  rw [Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset α) (Finset.univ : Finset β) f]
  simp

theorem fiberCount_eq_zero_iff {α β : Type} [Fintype α] (f : α → β) (b : β) :
    fiberCount f b = 0 ↔ ∀ a, f a ≠ b := by
  classical
  simp [fiberCount, Finset.filter_eq_empty_iff]

/-- The total variation distance scaled by the number of uniform seeds. -/
noncomputable def lawDistance {ρ τ : Type} [Fintype ρ] [Fintype τ]
    (f g : ρ → τ) : ℕ := ∑ t, (fiberCount f t - fiberCount g t)

theorem lawDistance_triangle {ρ τ : Type} [Fintype ρ] [Fintype τ]
    (f g h : ρ → τ) : lawDistance f h ≤ lawDistance f g + lawDistance g h := by
  unfold lawDistance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  omega

theorem lawDistance_eq_protocol {ι : Type} [Fintype ι] [DecidableEq ι] (p : Protocol ι)
    (x y : ι → Bool) : lawDistance (p.transcript x) (p.transcript y) = p.distanceCount x y := by
  unfold lawDistance Protocol.distanceCount
  exact congrArg (fun inst : Fintype ((i : ι) → Bits (p.messageBits i)) =>
    ∑ t ∈ @Finset.univ _ inst, (fiberCount (p.transcript x) t - fiberCount (p.transcript y) t))
    (Subsingleton.elim _ _)

private abbrev reindex {ι κ : Type} (p : Protocol ι) (e : κ ≃ ι) : Protocol κ where
  seedBits := p.seedBits
  messageBits i := p.messageBits (e i)
  encode i := p.encode (e i)
  decode t := p.decode (Equiv.piCongrLeft (fun i => Bits (p.messageBits i)) e t)

private theorem reindex_spec {ι κ : Type} [Fintype ι] [Fintype κ] (p : Protocol ι)
    (e : κ ≃ ι) (f : (ι → Bool) → Bool) (hc : p.Correct f) (hp : p.Private f) :
    (reindex p e).Correct (fun x => f (x ∘ e.symm)) ∧
      (reindex p e).Private (fun x => f (x ∘ e.symm)) ∧
      (reindex p e).communication = p.communication := by
  let transport := Equiv.piCongrLeft (fun i => Bits (p.messageBits i)) e
  have htrans (x : κ → Bool) (r : Bits p.seedBits) :
      (reindex p e).transcript x r = transport.symm (p.transcript (x ∘ e.symm) r) := by
    funext i
    simp [Protocol.transcript, reindex, transport, Function.comp_def]
  refine ⟨?_, ?_, e.sum_comp p.messageBits⟩
  · intro x r
    change p.decode (transport ((reindex p e).transcript x r)) = f (x ∘ e.symm)
    rw [htrans x r, Equiv.apply_symm_apply]
    exact hc _ _
  · intro x y heq t
    rw [show (reindex p e).transcript x = _ from funext (htrans x),
      show (reindex p e).transcript y = _ from funext (htrans y)]
    simp only [fiberCount_equiv]
    exact hp _ _ heq _

noncomputable def pack {ι : Type} [Fintype ι] (m : ι → ℕ) :
    ((i : ι) → Bits (m i)) ≃ Bits (∑ i, m i) := by
  let e : (Σ i, Fin (m i)) ≃ Fin (∑ i, m i) := Fintype.equivFinOfCardEq (by simp)
  exact {
    toFun := fun x j => x (e.symm j).1 (e.symm j).2
    invFun := fun y i j => y (e ⟨i, j⟩)
    left_inv := by
      intro x
      funext i j
      exact congrArg (fun t : Σ i, Fin (m i) => x t.1 t.2) (e.symm_apply_apply ⟨i, j⟩)
    right_inv := by
      intro y
      funext j
      simp }

/-- Grouping the secret and Alice's input into one message gives perfect one-bit CDS. -/
theorem polynomialCDS_of_polynomialPSM : HasPolynomialPSM → HasPolynomialCDS := by
  rintro ⟨C, degree, h⟩
  refine ⟨C, degree, ?_⟩
  intro a b g
  let e : Fin (a + 1) ⊕ Fin b ≃ Fin (a + 1 + b) := finSumFinEquiv
  let g' (v : Fin (a + 1) ⊕ Fin b → Bool) : Bool :=
    v (.inl (Fin.last a)) && g (fun i => v (.inl i.castSucc)) (fun j => v (.inr j))
  let f (z : Bits (a + 1 + b)) := g' (z ∘ e)
  obtain ⟨base, hc, hp, hcomm, hseed⟩ := h (a + 1 + b) f
  let p := reindex base e
  have hf (v : Fin (a + 1) ⊕ Fin b → Bool) : f (v ∘ e.symm) = g' v := by
    unfold f
    congr 1
    funext i
    simp [Function.comp_def]
  obtain ⟨pc, pp, pcomm⟩ := reindex_spec base e f hc hp
  have correct : p.Correct g' := by simpa only [hf] using pc
  have privateView : p.Private g' := by simpa only [hf] using pp
  let m := p.messageBits
  let split := Equiv.sumPiEquivProdPi (fun i => Bits (m i))
  let packed := split.trans (Equiv.prodCongr (pack (m ∘ Sum.inl)) (pack (m ∘ Sum.inr)))
  let q : CDSProtocol a b := {
    seedBits := p.seedBits
    aliceBits := ∑ i : Fin (a + 1), m (.inl i)
    bobBits := ∑ j : Fin b, m (.inr j)
    alice := fun x s r => pack (m ∘ Sum.inl)
      (fun i => p.encode (.inl i) (Fin.snoc (α := fun _ => Bool) x s i) r)
    bob := fun y r => pack (m ∘ Sum.inr) (fun j => p.encode (.inr j) (y j) r)
    decode := fun _ _ l r => p.decode (packed.symm (l, r)) }
  let input (x : Bits a) (y : Bits b) (s : Bool) := Sum.elim (Fin.snoc (α := fun _ => Bool) x s) y
  have hinput (x : Bits a) (y : Bits b) (s : Bool) : g' (input x y s) = (s && g x y) := by
    simp [g', input]
  have hview (x : Bits a) (y : Bits b) (s : Bool) (r : Bits p.seedBits) :
      (q.alice x s r, q.bob y r) = packed (p.transcript (input x y s) r) := rfl
  have hsize : a + 1 + b + 1 = a + b + 2 := by omega
  refine ⟨q, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y s r hg
    change p.decode (packed.symm (q.alice x s r, q.bob y r)) = s
    rw [hview, Equiv.symm_apply_apply, correct, hinput, hg, Bool.and_true]
  · intro x y hg t
    simp_rw [hview, fiberCount_equiv]
    apply privateView
    simp [hinput, hg]
  · have hs : q.aliceBits + q.bobBits = p.communication := by
      simp [q, Protocol.communication, m, Fintype.sum_sum_type]
    rw [hs, pcomm, ← hsize]
    exact hcomm
  · rw [← hsize]
    exact hseed

/-- The description labels and one label per input bit are a reordering of one PSM transcript. -/
theorem polynomialGarbling_of_polynomialPSM : HasPolynomialPSM → HasPolynomialGarbling := by
  rintro ⟨C, degree, h⟩
  refine ⟨2 * C, degree, ?_⟩
  intro s n eval
  let e : Fin s ⊕ Fin n ≃ Fin (s + n) := finSumFinEquiv
  let f (z : Bits (s + n)) := eval (fun i => z (e (.inl i))) (fun i => z (e (.inr i)))
  obtain ⟨base, hc, hp, hcomm, hseed⟩ := h (s + n) f
  let p := reindex base e
  obtain ⟨correct, privateView, pcomm⟩ := reindex_spec base e f hc hp
  let split := Equiv.sumPiEquivProdPi (fun i => Bits (p.messageBits i))
  let q : Garbling s n := {
    seedBits := p.seedBits
    programLabelBits i := p.messageBits (.inl i)
    inputLabelBits i := p.messageBits (.inr i)
    program c r i := p.encode (.inl i) (c i) r
    label i := p.encode (.inr i)
    evaluate a b := p.decode (split.symm (a, b)) }
  have hinput (c : Bits s) (x : Bits n) : f (Sum.elim c x ∘ e.symm) = eval c x := by
    simp [f, Function.comp_def]
  have hview (c : Bits s) (x : Bits n) (r : Bits p.seedBits) :
      q.view c x r = split (p.transcript (Sum.elim c x) r) := rfl
  refine ⟨q, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro c x r
    change p.decode (split.symm (q.view c x r)) = eval c x
    rw [hview, Equiv.symm_apply_apply, correct]
    exact hinput c x
  · intro c x c' x' heq t
    rw [show q.view c x = _ from funext (hview c x),
      show q.view c' x' = _ from funext (hview c' x')]
    simp only [fiberCount_equiv]
    apply privateView
    simpa only [hinput] using heq
  · have hs : (∑ i : Fin s, p.messageBits (.inl i)) + (∑ i : Fin n, p.messageBits (.inr i)) =
        p.communication := by
      simp [Protocol.communication, Fintype.sum_sum_type]
    change (∑ i : Fin s, p.messageBits (.inl i)) + 2 * (∑ i : Fin n, p.messageBits (.inr i)) ≤ _
    rw [mul_assoc]
    calc
      _ ≤ 2 * p.communication := by rw [← hs]; omega
      _ ≤ _ := by rw [show p.communication = base.communication from pcomm]; exact Nat.mul_le_mul_left 2 hcomm
  · change base.seedBits ≤ _
    rw [mul_assoc]
    omega

/-- A union bound gives one tape that succeeds on every input. Replacing the bad tapes
by that tape makes the decoder correct for every seed and bounds how many seeds change. -/
theorem replaceBadSeeds {α ρ : Type} [Fintype α] [Fintype ρ]
    (passes : α → ρ → Bool) (maxBad : ℕ)
    (herror : ∀ x, fiberCount (passes x) false ≤ maxBad)
    (hbudget : Fintype.card α * maxBad < Fintype.card ρ) :
    ∃ bad : Finset ρ, ∃ repair : ρ → ρ,
      bad.card ≤ Fintype.card α * maxBad ∧
      (∀ x r, passes x (repair r) = true) ∧
      (∀ r, r ∉ bad → repair r = r) := by
  classical
  let fails (x : α) : Finset ρ := Finset.univ.filter fun r => passes x r = false
  let bad : Finset ρ := Finset.univ.biUnion fails
  have hbad : bad.card ≤ Fintype.card α * maxBad := by
    calc
      bad.card ≤ ∑ x, (fails x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x : α, maxBad := by
        apply Finset.sum_le_sum
        intro x _
        have hsame : (fails x).card = fiberCount (passes x) false := by
          unfold fails fiberCount
          congr 1
          ext r
          simp
        rw [hsame]
        exact herror x
      _ = _ := by simp
  have hstrict : bad.card < (Finset.univ : Finset ρ).card := by
    simpa using hbad.trans_lt hbudget
  obtain ⟨good, _, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
  have passes_of_not_mem (r : ρ) (hr : r ∉ bad) (x : α) : passes x r = true := by
    cases heq : passes x r with
    | true => rfl
    | false =>
      exfalso
      exact hr (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩⟩)
  let repair (r : ρ) := if r ∈ bad then good else r
  refine ⟨bad, repair, hbad, ?_, ?_⟩
  · intro x r
    by_cases hr : r ∈ bad
    · simpa [repair, hr] using passes_of_not_mem good hgood x
    · simpa [repair, hr] using passes_of_not_mem r hr x
  · intro r hr
    simp [repair, hr]

/-- If two samplers agree outside a set of seeds, the total variation count of their laws
is bounded by the cardinality of that set. -/
theorem distanceCount_le_of_agree_off {ρ β : Type} [Fintype ρ] [Fintype β]
    (f g : ρ → β) (bad : Finset ρ) (agree : ∀ r, r ∉ bad → f r = g r) :
    (∑ t, (fiberCount f t - fiberCount g t)) ≤ bad.card := by
  classical
  have bound (t : β) : fiberCount f t - fiberCount g t ≤
      (bad.filter fun r => f r = t).card := by
    have hsub : (Finset.univ.filter fun r => f r = t) ⊆
        (Finset.univ.filter fun r => g r = t) ∪ (bad.filter fun r => f r = t) := by
      intro r hr
      have hfr := (Finset.mem_filter.mp hr).2
      by_cases hbad : r ∈ bad
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hbad, hfr⟩))
      · have hgr := (agree r hbad).symm.trans hfr
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hgr⟩))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [fiberCount]
    omega
  calc
    _ ≤ ∑ t : β, (bad.filter fun r => f r = t).card := Finset.sum_le_sum fun t _ => bound t
    _ = bad.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter bad (Finset.univ : Finset β) f]
      simp

/-- Integer-mass version of the exact correction. When the original distribution has
dyadic probabilities, the correction has the same denominator. -/
theorem exactCorrection {α β : Type} [Fintype β] (count : α → β → ℕ) (envelope : β → ℕ)
    (copies seeds : ℕ) (allowed : β → Prop) (fallback : β) (hf : allowed fallback)
    (hcount : ∀ x, ∑ t, count x t = seeds) (hdom : ∀ x t, count x t ≤ envelope t)
    (hsupp : ∀ t, ¬ allowed t → envelope t = 0)
    (hbudget : ∑ t, copies * envelope t ≤ (copies + 1) * seeds) :
    ∃ common : β → ℕ, ∃ correction : α → β → ℕ,
      (∑ t, common t) = (copies + 1) * seeds ∧
      (∀ x, ∑ t, correction x t = seeds) ∧
      (∀ x t, copies * count x t + correction x t = common t) ∧
      (∀ t, ¬ allowed t → common t = 0) := by
  classical
  let extra := (copies + 1) * seeds - ∑ t, copies * envelope t
  let common (t : β) := copies * envelope t + if t = fallback then extra else 0
  let correction (x : α) (t : β) := common t - copies * count x t
  have mass : ∑ t, common t = (copies + 1) * seeds := by
    unfold common
    rw [Finset.sum_add_distrib]
    simp [extra, Nat.add_sub_of_le hbudget]
  have mixture (x : α) (t : β) : copies * count x t + correction x t = common t := by
    exact Nat.add_sub_of_le (le_trans (Nat.mul_le_mul_left copies (hdom x t)) (Nat.le_add_right ..))
  refine ⟨common, correction, mass, ?_, mixture, ?_⟩
  · intro x
    have hsum : (∑ t, copies * count x t) + (∑ t, correction x t) = (copies + 1) * seeds := by
      rw [← Finset.sum_add_distrib]
      simpa only [mixture] using mass
    rw [← Finset.mul_sum, hcount, Nat.add_mul, Nat.one_mul] at hsum
    exact Nat.add_left_cancel hsum
  · intro t ht
    have hne : t ≠ fallback := fun h => ht (h ▸ hf)
    simp [common, hsupp t ht, hne]

/-- Build a dominating mass for one output class from a representative transcript law. -/
theorem exactCorrection_of_distance {α β : Type} [Fintype α] [Fintype β]
    (count : α → β → ℕ) (anchor : α) (copies seeds distance : ℕ)
    (allowed : β → Prop) (fallback : β) (hf : allowed fallback)
    (hcount : ∀ x, ∑ t, count x t = seeds)
    (hdistance : ∀ x, ∑ t, (count x t - count anchor t) ≤ distance)
    (hsupport : ∀ x t, ¬ allowed t → count x t = 0)
    (hbudget : copies * (seeds + Fintype.card α * distance) ≤ (copies + 1) * seeds) :
    ∃ common : β → ℕ, ∃ correction : α → β → ℕ,
      (∑ t, common t) = (copies + 1) * seeds ∧
      (∀ x, ∑ t, correction x t = seeds) ∧
      (∀ x t, copies * count x t + correction x t = common t) ∧
      (∀ t, ¬ allowed t → common t = 0) := by
  let envelope (t : β) : ℕ := count anchor t + ∑ x, (count x t - count anchor t)
  have hdom (x : α) (t : β) : count x t ≤ envelope t := by
    have hx : count x t - count anchor t ≤ ∑ y, (count y t - count anchor t) :=
      Finset.single_le_sum (f := fun y => count y t - count anchor t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    dsimp [envelope]
    omega
  have hsupp (t : β) (ht : ¬ allowed t) : envelope t = 0 := by
    simp [envelope, fun x => hsupport x t ht]
  have hmass : ∑ t, envelope t ≤ seeds + Fintype.card α * distance := by
    change (∑ t, (count anchor t + ∑ x, (count x t - count anchor t))) ≤ _
    rw [Finset.sum_add_distrib, hcount anchor, Finset.sum_comm (f := fun t x => count x t - count anchor t)]
    apply Nat.add_le_add_left
    calc
      (∑ x, ∑ t, (count x t - count anchor t)) ≤ ∑ _x : α, distance :=
        Finset.sum_le_sum (fun x _ => hdistance x)
      _ = _ := by simp
  apply exactCorrection count envelope copies seeds allowed fallback hf hcount hdom hsupp
  rw [← Finset.mul_sum]
  exact (Nat.mul_le_mul_left copies hmass).trans hbudget

/-- Every probability law on a finite type with denominator `2^k` can be sampled using
exactly `k` fair bits. The proof counts the seeds assigned to each outcome. -/
theorem exists_fairSampler {β : Type} [Fintype β] (count : β → ℕ) (k : ℕ)
    (htotal : ∑ t, count t = 2 ^ k) :
    ∃ sample : Bits k → β, ∀ t, fiberCount sample t = count t := by
  classical
  let e : Bits k ≃ (Σ t, Fin (count t)) := Fintype.equivOfCardEq (by simp [Bits, htotal])
  refine ⟨fun r => (e r).1, ?_⟩
  intro t
  let toSigma := e.subtypeEquivOfSubtype (p := fun z => z.1 = t)
  let split (i : {i : β // i = t}) := Fin (count i.val)
  let toFin : {r : Bits k // (e r).1 = t} ≃ Fin (count t) :=
    toSigma.trans ((Equiv.subtypeSigmaEquiv (fun i => Fin (count i)) (· = t)).trans
      (Equiv.uniqueSigma split))
  unfold fiberCount
  rw [← Fintype.card_subtype (fun r : Bits k => (e r).1 = t)]
  simpa using Fintype.card_congr toFin

end PolynomialPSM

open scoped BigOperators

namespace PolynomialPSM
namespace Composition

private theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by simp [Bits]

private theorem fiberCount_le_card {α β : Type} [Fintype α] (sample : α → β) (t : β) :
    fiberCount sample t ≤ Fintype.card α := by
  classical
  simpa only [fiberCount, Finset.card_univ] using
    Finset.card_filter_le (Finset.univ : Finset α) (fun r => sample r = t)

private theorem fiberCount_kernel {α ρ τ : Type} [Fintype α] [Fintype ρ]
    (sample : α → ρ → τ) (t : τ) :
    fiberCount (fun r : α × ρ => sample r.1 r.2) t = ∑ a, fiberCount (sample a) t := by
  classical
  simp only [fiberCount, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.univ_product_univ,
    Finset.sum_product]

private theorem fiberCount_map {ρ τ υ : Type} [Fintype ρ] [Fintype τ]
    (sample : ρ → τ) (map : τ → υ) (z : υ) : by
    classical
    exact fiberCount (map ∘ sample) z = ∑ t ∈ Finset.univ.filter (fun t => map t = z), fiberCount sample t := by
  classical
  simp only [fiberCount]
  rw [Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset ρ) _ sample]
  simp

private theorem sum_sub_le {α : Type} (s : Finset α) (f g : α → ℕ) :
    (∑ a ∈ s, f a) - (∑ a ∈ s, g a) ≤ ∑ a ∈ s, (f a - g a) := by
  apply Nat.sub_le_iff_le_add.mpr
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun a _ => by omega)

private theorem lawDistance_map_le {ρ τ υ : Type} [Fintype ρ] [Fintype τ] [Fintype υ]
    (f g : ρ → τ) (map : τ → υ) : lawDistance (map ∘ f) (map ∘ g) ≤ lawDistance f g := by
  classical
  unfold lawDistance
  simp_rw [fiberCount_map]
  calc
    _ ≤ ∑ z, ∑ t ∈ Finset.univ.filter (fun t => map t = z),
          (fiberCount f t - fiberCount g t) := Finset.sum_le_sum fun _ _ => sum_sub_le _ _ _
    _ = _ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      simp

private theorem lawDistance_kernel_le {α ρ τ : Type} [Fintype α] [Fintype ρ] [Fintype τ]
    (f g : α → ρ → τ) : lawDistance (fun r : α × ρ => f r.1 r.2) (fun r => g r.1 r.2) ≤
      ∑ a, lawDistance (f a) (g a) := by
  unfold lawDistance
  simp_rw [fiberCount_kernel]
  refine (Finset.sum_le_sum ?_).trans_eq Finset.sum_comm
  exact fun _ _ => sum_sub_le _ _ _

private theorem lawDistance_le_card {ρ τ : Type} [Fintype ρ] [Fintype τ] (f g : ρ → τ) :
    lawDistance f g ≤ Fintype.card ρ := by
  unfold lawDistance
  rw [← sum_fiberCount f]
  exact Finset.sum_le_sum fun _ _ => Nat.sub_le ..

private theorem lawDistance_comm {ρ τ : Type} [Fintype ρ] [Fintype τ] (f g : ρ → τ) :
    lawDistance f g = lawDistance g f := by
  have h (t : τ) : (fiberCount f t - fiberCount g t) + fiberCount g t =
      (fiberCount g t - fiberCount f t) + fiberCount f t := by omega
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => h t)
  simpa only [Finset.sum_add_distrib, sum_fiberCount, Nat.add_right_cancel_iff, lawDistance] using hs

private theorem lawDistance_addSeed {α ρ τ : Type} [Fintype α] [Fintype ρ] [Fintype τ] (f g : α → τ) :
    lawDistance (fun r : α × ρ => (f r.1, r.2)) (fun r => (g r.1, r.2)) =
      Fintype.card ρ * lawDistance f g := by
  classical
  have h (h : α → τ) (t : τ) (r : ρ) :
      fiberCount (fun a : α × ρ => (h a.1, a.2)) (t, r) = fiberCount h t := by
    rw [fiberCount_kernel (fun a (s : ρ) => (h a, s))]
    have hrow (a : α) : fiberCount (fun s : ρ => (h a, s)) (t, r) = if h a = t then 1 else 0 := by
      by_cases he : h a = t <;> simp [fiberCount, Prod.mk.injEq, he]
      have hs : (Finset.univ.filter fun s : ρ => s = r) = {r} := by ext; simp
      simp [hs]
    simp_rw [hrow, fiberCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [lawDistance, Fintype.sum_prod_type, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.mul_sum, Nat.cast_id]

private theorem sum_bound_on_good {α : Type} [Fintype α] (ok : α → Bool)
    (cost : α → ℕ) (good cap : ℕ) (hgood : ∀ a, ok a = true → cost a ≤ good)
    (hcap : ∀ a, cost a ≤ cap) :
    (∑ a, cost a) ≤ Fintype.card α * good + cap * fiberCount ok false := by
  classical
  have h (a : α) : cost a ≤ good + (if ok a = false then cap else 0) := by
    cases ha : ok a with
    | false => simpa using (hcap a).trans (Nat.le_add_left cap good)
    | true => simpa [ha] using hgood a ha
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  simp [Finset.sum_add_distrib, Finset.sum_ite, fiberCount, Nat.mul_comm]
  left
  congr 1
  ext a
  simp

private theorem lawDistance_kernel_bound {α ρ τ : Type} [Fintype α] [Fintype ρ] [Fintype τ]
    (sample : α → ρ → τ) (anchor : ρ → τ) (ok : α → Bool) (distance : ℕ)
    (h : ∀ a, ok a = true → lawDistance (sample a) anchor ≤ distance) :
    lawDistance (fun r : α × ρ => sample r.1 r.2) (fun r => anchor r.2) ≤
      Fintype.card α * distance + Fintype.card ρ * fiberCount ok false :=
  (lawDistance_kernel_le sample (fun _ => anchor)).trans
    (sum_bound_on_good ok _ distance _ h (fun a => lawDistance_le_card (sample a) anchor))

private noncomputable def wires {n : ℕ} (p : Protocol (Fin n)) :
    (Σ i, Fin (p.messageBits i)) ≃ Fin p.communication := Fintype.equivFinOfCardEq (by
  simp [Protocol.communication])

private noncomputable def virtual {n : ℕ} (p : Protocol (Fin n)) :
    ((i : Fin n) → Bits (p.messageBits i)) ≃ Bits p.communication :=
  (Equiv.piCurry (fun _ _ => Bool)).symm.trans (Equiv.piCongrLeft (fun _ => Bool) (wires p))

private noncomputable def secondTarget {n : ℕ} (p : Protocol (Fin n)) (v : Bits p.communication) : Bool :=
  !(p.decode ((virtual p).symm v))

/-- Compose on the first messages as virtual inputs. Each real sender can compute all
its virtual senders' bits and messages from its own input bit and the joint seed. -/
private theorem approximateComposition {n : ℕ} (p : Protocol (Fin n))
    (q : Protocol (Fin p.communication)) (f : Bits n → Bool) (e₁ d₁ e₂ d₂ : ℕ)
    (he₁ : ∀ x, p.errorCount f x ≤ e₁)
    (hd₁ : ∀ x y, f x = false → f y = false → p.distanceCount x y ≤ d₁)
    (he₂ : ∀ x, q.errorCount (secondTarget p) x ≤ e₂)
    (hd₂ : ∀ x y, secondTarget p x = false → secondTarget p y = false → q.distanceCount x y ≤ d₂)
    (hsmall : e₁ < 2 ^ p.seedBits) :
    ∃ w : Protocol (Fin n),
      w.seedBits = p.seedBits + q.seedBits ∧ w.communication = q.communication ∧
      (∀ x, w.errorCount f x ≤ 2 ^ p.seedBits * e₂ + 2 ^ q.seedBits * e₁) ∧
      (∀ x y, f x = false → f y = false → w.distanceCount x y ≤ 2 ^ q.seedBits * d₁) ∧
      (∀ x y, f x = true → f y = true →
        w.distanceCount x y ≤ 2 * (2 ^ p.seedBits * d₂ + 2 ^ q.seedBits * e₁)) := by
  classical
  let wire := wires p
  let m (i : Fin n) (j : Fin (p.messageBits i)) := q.messageBits (wire ⟨i, j⟩)
  let curry := Equiv.piCurry (fun i j => Bits (m i j))
  let reorder := Equiv.piCongrLeft (fun j => Bits (q.messageBits j)) wire
  let group := (reorder.symm.trans curry).trans (Equiv.piCongrRight fun i => pack (m i))
  let seed : Bits (p.seedBits + q.seedBits) ≃ Bits p.seedBits × Bits q.seedBits :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, pow_add])
  let w : Protocol (Fin n) := {
    seedBits := p.seedBits + q.seedBits
    messageBits := fun i => ∑ j, m i j
    encode := fun i xi r => pack (m i) (fun j => q.encode (wire ⟨i, j⟩)
      (p.encode i xi (seed r).1 j) (seed r).2)
    decode := fun t => !(q.decode (group.symm t)) }
  let middle (x : Bits n) (r : Bits p.seedBits) := p.transcript x r
  let runSecond (t : (i : Fin n) → Bits (p.messageBits i)) := q.transcript (virtual p t)
  let raw (x : Bits n) (r : Bits p.seedBits × Bits q.seedBits) := runSecond (middle x r.1) r.2
  have htrans (x : Bits n) (r : Bits w.seedBits) : w.transcript x r = group (raw x (seed r)) := by
    funext i
    change pack (m i) (fun j => q.encode (wire ⟨i, j⟩)
      (p.encode i (x i) (seed r).1 j) (seed r).2) =
      pack (m i) (curry (reorder.symm (raw x (seed r))) i)
    apply congrArg (pack (m i))
    funext j
    simp only [curry, Equiv.trans_apply, Equiv.piCurry_apply, Sigma.curry,
      reorder, Equiv.piCongrLeft_symm_apply, raw, runSecond, Protocol.transcript, middle, virtual,
      Equiv.piCongrLeft_apply_apply, Equiv.piCurry_symm_apply, Sigma.uncurry, wire]
  have hComm : w.communication = q.communication := by
    change (∑ i, ∑ j, m i j) = ∑ j, q.messageBits j
    rw [← Fintype.sum_sigma (f := fun a => q.messageBits (wire a))]
    exact wire.sum_comp q.messageBits
  have hdist (x y : Bits n) : w.distanceCount x y ≤ lawDistance (raw x) (raw y) := by
    have hcount (x : Bits n) (t : (i : Fin n) → Bits (w.messageBits i)) :
        fiberCount (w.transcript x) t = fiberCount (group ∘ raw x) t :=
      fiberCount_eq_of_equiv _ _ seed (htrans x) t
    rw [← lawDistance_eq_protocol]
    unfold lawDistance
    simp_rw [hcount]
    exact lawDistance_map_le (raw x) (raw y) group
  let ok (x : Bits n) (r : Bits p.seedBits) := decide (p.decode (middle x r) = f x)
  have hbadCount (x : Bits n) : fiberCount (ok x) false = p.errorCount f x := by
    simp [ok, middle, Protocol.errorCount, fiberCount]
  have hinner (t : (i : Fin n) → Bits (p.messageBits i)) :
      fiberCount (fun s => decide (Bool.not (q.decode (runSecond t s)) ≠ p.decode t)) true ≤ e₂ := by
    have hsame : (fun s => decide (Bool.not (q.decode (runSecond t s)) ≠ p.decode t)) =
        fun s => decide (q.decode (q.transcript (virtual p t) s) ≠ secondTarget p (virtual p t)) := by
      funext s
      simp only [secondTarget, Equiv.symm_apply_apply, runSecond]
      cases p.decode t <;> cases q.decode (q.transcript (virtual p t) s) <;> rfl
    rw [hsame]
    exact he₂ _
  refine ⟨w, rfl, hComm, ?_, ?_, ?_⟩
  · intro x
    have he : w.errorCount f x = fiberCount
        (fun r : Bits p.seedBits × Bits q.seedBits => decide (Bool.not (q.decode (raw x r)) ≠ f x)) true := by
      apply fiberCount_eq_of_equiv _ _ seed
      intro r
      simp only [htrans, w, Equiv.symm_apply_apply]
    let sample (r : Bits p.seedBits) (s : Bits q.seedBits) := decide (Bool.not (q.decode (raw x (r, s))) ≠ f x)
    rw [he, fiberCount_kernel sample]
    have hg (r : Bits p.seedBits) (hr : ok x r = true) : fiberCount (sample r) true ≤ e₂ := by
      have hr' : p.decode (middle x r) = f x := of_decide_eq_true hr
      simpa [sample, raw, hr'] using hinner (middle x r)
    calc
      _ ≤ Fintype.card (Bits p.seedBits) * e₂ + Fintype.card (Bits q.seedBits) * fiberCount (ok x) false :=
        sum_bound_on_good (ok x) _ e₂ _ hg (fun r => fiberCount_le_card (sample r) true)
      _ ≤ _ := by
        rw [card_bits, card_bits, hbadCount]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (he₁ x)) _
  · intro x y hx hy
    let joint (v : Bits n) (r : Bits p.seedBits × Bits q.seedBits) := (middle v r.1, r.2)
    have h := lawDistance_map_le (joint x) (joint y) (fun z => runSecond z.1 z.2)
    change lawDistance (raw x) (raw y) ≤ lawDistance (joint x) (joint y) at h
    change lawDistance (raw x) (raw y) ≤
      lawDistance (fun r : Bits p.seedBits × Bits q.seedBits => (p.transcript x r.1, r.2))
        (fun r => (p.transcript y r.1, r.2)) at h
    rw [lawDistance_addSeed, lawDistance_eq_protocol, card_bits] at h
    exact (hdist x y).trans (h.trans (Nat.mul_le_mul_left _ (hd₁ x y hx hy)))
  · intro x y hx hy
    have hex : ∃ r, ok x r = true := by
      by_contra h
      have hall (r : Bits p.seedBits) : ok x r = false := by
        cases hr : ok x r with
        | true => exact (h ⟨r, hr⟩).elim
        | false => rfl
      have hz : fiberCount (ok x) false = 2 ^ p.seedBits := by simp [fiberCount, hall]
      have hb := he₁ x
      rw [← hbadCount, hz] at hb
      omega
    obtain ⟨r₀, hr₀⟩ := hex
    let t₀ := middle x r₀
    have ht₀ : p.decode t₀ = true := (of_decide_eq_true hr₀ : p.decode t₀ = f x).trans hx
    let anchor (r : Bits p.seedBits × Bits q.seedBits) := runSecond t₀ r.2
    have hb (z : Bits n) (hz : f z = true) : lawDistance (raw z) anchor ≤
        2 ^ p.seedBits * d₂ + 2 ^ q.seedBits * e₁ := by
      have hg (r : Bits p.seedBits) (hr : ok z r = true) : lawDistance (runSecond (middle z r))
          (runSecond t₀) ≤ d₂ := by
        have hr' := (of_decide_eq_true hr : p.decode (middle z r) = f z).trans hz
        change lawDistance (q.transcript (virtual p (middle z r))) (q.transcript (virtual p t₀)) ≤ _
        rw [lawDistance_eq_protocol]
        apply hd₂ <;> simp [secondTarget, hr', ht₀]
      calc
        _ ≤ Fintype.card (Bits p.seedBits) * d₂ + Fintype.card (Bits q.seedBits) * fiberCount (ok z) false :=
          lawDistance_kernel_bound (fun r => runSecond (middle z r)) (runSecond t₀) (ok z) d₂ hg
        _ ≤ _ := by
          rw [card_bits, card_bits, hbadCount]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (he₁ z)) _
    refine (hdist x y).trans ((lawDistance_triangle _ anchor _).trans ?_)
    rw [lawDistance_comm anchor (raw y), two_mul]
    exact Nat.add_le_add (hb x hx) (hb y hy)

end Composition

open Composition in
/-- One-sided approximate PSM at arbitrary precision and the exact compiler imply the
uniform polynomial bound. The two protocol calls use independent fair tapes. -/
theorem composeOneSided : HasOneSidedPSM → HasPerfectCompiler → HasPolynomialPSM := by
  rintro ⟨C, degree, h⟩ compile
  let firstCoefficient := C * 9 ^ degree
  let secondDegree := (degree + 1) * degree
  let secondCoefficient := C * (firstCoefficient + 9) ^ degree
  let combinedDegree := degree + secondDegree + 1
  let combinedCoefficient := firstCoefficient + 2 * secondCoefficient + 1
  refine ⟨4 * combinedCoefficient, combinedDegree + 4, fun n f => ?_⟩
  let precision := 4 * n + 8
  let A : ℕ := 2 ^ precision
  let P : ℕ := 2 ^ (4 * n + 6)
  have hA : A = P * 4 := by
    dsimp [A, P, precision]
    rw [show 4 * n + 8 = (4 * n + 6) + 2 by omega, pow_add]
    rfl
  have hApos : 0 < A := Nat.pow_pos (by decide)
  have hAgt : 1 < A := by
    have hP : 0 < P := Nat.pow_pos (by decide)
    omega
  obtain ⟨p, hpError, hpPrivacy, hpComm, hpSeed⟩ := h n precision f
  obtain ⟨q, hqError, hqPrivacy, hqComm, hqSeed⟩ := h p.communication precision (secondTarget p)
  let S₁ : ℕ := 2 ^ p.seedBits
  let S₂ : ℕ := 2 ^ q.seedBits
  let B₁ := S₁ / A
  let B₂ := S₂ / A
  have hdiv (k s : ℕ) (hk : A * k ≤ s) : k ≤ s / A :=
    (Nat.le_div_iff_mul_le hApos).mpr (by rwa [Nat.mul_comm])
  have hsmall : B₁ < S₁ := Nat.div_lt_self (Nat.pow_pos (by decide)) hAgt
  obtain ⟨w, hwSeed, hwComm, hwError, hwZeros, hwOnes⟩ := approximateComposition p q f B₁ B₁ B₂ B₂
    (fun x => hdiv _ _ (hpError x)) (fun x y hx hy => hdiv _ _ (hpPrivacy x y hx hy))
    (fun x => hdiv _ _ (hqError x)) (fun x y hx hy => hdiv _ _ (hqPrivacy x y hx hy)) hsmall
  have hPair : A * (S₁ * B₂ + S₂ * B₁) ≤ 2 * (S₁ * S₂) := by
    calc
      _ = S₁ * (A * B₂) + S₂ * (A * B₁) := by ring
      _ ≤ S₁ * S₂ + S₂ * S₁ := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_div_le ..)) (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))
      _ = _ := by ring
  have hLarger : A * (2 * (S₁ * B₂ + S₂ * B₁)) ≤ 4 * (S₁ * S₂) := by
    calc
      _ = 2 * (A * (S₁ * B₂ + S₂ * B₁)) := by ring
      _ ≤ 2 * (2 * (S₁ * S₂)) := Nat.mul_le_mul_left _ hPair
      _ = _ := by ring
  have hScaled (k : ℕ) (hk : k ≤ 2 * (S₁ * B₂ + S₂ * B₁)) : P * k ≤ 2 ^ w.seedBits := by
    have hk' := (Nat.mul_le_mul_left A hk).trans hLarger
    rw [hA, show P * 4 * k = 4 * (P * k) by ring] at hk'
    rw [hwSeed, pow_add]
    change P * k ≤ S₁ * S₂
    omega
  have he (x : Bits n) : P * w.errorCount f x ≤ 2 ^ w.seedBits := by
    apply hScaled
    exact (hwError x).trans (by change S₁ * B₂ + S₂ * B₁ ≤ _; omega)
  have hd (x y : Bits n) (hxy : f x = f y) : P * w.distanceCount x y ≤ 2 ^ w.seedBits := by
    apply hScaled
    cases hx : f x with
    | false =>
      exact (hwZeros x y hx (hxy.symm.trans hx)).trans (by change S₂ * B₁ ≤ _; omega)
    | true => exact hwOnes x y hx (hxy.symm.trans hx)
  obtain ⟨perfect, hCorrect, hPrivate, hComm, hSeed⟩ := compile n f w he hd
  let base := n + 1
  have hbase : 0 < base := by dsimp [base]; omega
  have hFirst (r : ℕ) (hr : r ≤ C * (n + precision + 1) ^ degree) :
      r ≤ firstCoefficient * base ^ degree := by
    have harg : n + precision + 1 ≤ 9 * base := by dsimp [base, precision]; omega
    calc
      _ ≤ C * (n + precision + 1) ^ degree := hr
      _ ≤ C * (9 * base) ^ degree := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = _ := by simp [firstCoefficient, mul_pow, Nat.mul_assoc]
  have hSecond (r : ℕ) (hr : r ≤ C * (p.communication + precision + 1) ^ degree) :
      r ≤ secondCoefficient * base ^ secondDegree := by
    have hp := hFirst _ hpComm
    have hPrecision : precision + 1 ≤ 9 * base := by dsimp [base, precision]; omega
    have hpow₁ : base ≤ base ^ (degree + 1) := by
      simpa using Nat.pow_le_pow_right hbase (show 1 ≤ degree + 1 by omega)
    have hpow₂ : base ^ degree ≤ base ^ (degree + 1) := Nat.pow_le_pow_right hbase (by omega)
    have harg : p.communication + precision + 1 ≤ (firstCoefficient + 9) * base ^ (degree + 1) := by
      rw [Nat.add_mul, Nat.add_assoc]
      exact Nat.add_le_add (hp.trans (Nat.mul_le_mul_left _ hpow₂))
        (hPrecision.trans (Nat.mul_le_mul_left _ hpow₁))
    calc
      _ ≤ C * (p.communication + precision + 1) ^ degree := hr
      _ ≤ C * ((firstCoefficient + 9) * base ^ (degree + 1)) ^ degree :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = _ := by simp [secondCoefficient, secondDegree, mul_pow, pow_mul, Nat.mul_assoc]
  have hsum : w.communication + w.seedBits + 1 ≤ combinedCoefficient * base ^ combinedDegree := by
    have hpow₁ : base ^ degree ≤ base ^ combinedDegree :=
      Nat.pow_le_pow_right hbase (by dsimp [combinedDegree]; omega)
    have hpow₂ : base ^ secondDegree ≤ base ^ combinedDegree :=
      Nat.pow_le_pow_right hbase (by dsimp [combinedDegree]; omega)
    have hcm := (hSecond _ hqComm).trans (Nat.mul_le_mul_left _ hpow₂)
    have hs₁ := (hFirst _ hpSeed).trans (Nat.mul_le_mul_left _ hpow₁)
    have hs₂ := (hSecond _ hqSeed).trans (Nat.mul_le_mul_left _ hpow₂)
    have hp : 1 ≤ base ^ combinedDegree := Nat.pow_pos hbase
    rw [hwComm, hwSeed]
    calc
      _ ≤ secondCoefficient * base ^ combinedDegree +
          (firstCoefficient * base ^ combinedDegree + secondCoefficient * base ^ combinedDegree) +
          base ^ combinedDegree := Nat.add_le_add (Nat.add_le_add hcm (Nat.add_le_add hs₁ hs₂)) hp
      _ = _ := by dsimp [combinedCoefficient]; ring
  have hfinal : 4 * (n + 1) ^ 4 * (w.communication + w.seedBits + 1) ≤
      4 * combinedCoefficient * (n + 1) ^ (combinedDegree + 4) := by
    calc
      _ ≤ 4 * base ^ 4 * (combinedCoefficient * base ^ combinedDegree) := Nat.mul_le_mul_left _ hsum
      _ = _ := by
        conv => rhs; rw [pow_add]
        change _ = 4 * combinedCoefficient * (base ^ combinedDegree * base ^ 4)
        ring
  exact ⟨perfect, hCorrect, hPrivate, hComm.trans hfinal, hSeed.trans hfinal⟩

end PolynomialPSM

theorem solution : PolynomialPSM.HasOneSidedPSM → PolynomialPSM.HasPerfectCompiler → PolynomialPSM.HasPolynomialPSM :=
  PolynomialPSM.composeOneSided
