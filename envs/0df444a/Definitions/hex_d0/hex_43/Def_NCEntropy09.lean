-- Prove2me | Definitions.hex_d0.hex_43.Def_NCEntropy09
-- name    : NCEntropy09
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:28:57.018608+00:00
-- url     : https://prove2.me/theorems/d043667f-3e64-5acc-a300-84c903aeab70
-- title:
--   Finite searches for expanding maps and small kernels
-- statement:
--   Binary matrices, flags and Pauli labels have bounded descriptions. A count of nested subspaces controls the probability that four invertible maps together with the identity fail the required dimension expansion. Summing the sizes of the commutation kernels over all block unions gives a finite criterion for selecting the helper maps.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.CycleEntropy, Noncomputability.CycleOutput, Noncomputability.LayoutWords, Noncomputability.FlagRank.

import Definitions.hex_3c.hex_a7.Def_NCEntropy08
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum

/- Noncomputability.CycleEntropy -/
section
/-! # The conditional deficit retained after cycling all three variants -/
namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    {b m : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Fin 3 → Flag d)
    (e : Label (portWidths d n) ≃+ Survival.Label b m)
    (A : Dual (portWidths d n) → unitary (Register b m))
    (act : ActsBySigns (portWidths d n) e A)
    (hc : Fintype.card Ω = 60) (small : ∀ S, nullity (portWidths d n) e S ≤ 240*n)

include hp hp1 act hc small

/-- Average over the same ordinary masks on the unswitched ports. -/
theorem cycle_entropy (ρ : QIT.State (Survival.Rows b m)) :
    let D := ((b*m : ℕ) : ℝ)
    joinedEntropy d n p R A ρ + 2*((1-p)*(D - 180*n) + p*ρ.vonNeumann) ≤
      3*switchEntropy d n p R A ρ := by
  let τ := ρ.reindex (Equiv.uniqueProd _ Unit).symm
  have count : Fintype.card (Fin n × Ω) = 60*n := by
    rw [Fintype.card_prod,Fintype.card_fin,hc,Nat.mul_comm]
  obtain ⟨mono,sub,_⟩ := reference_laws (portWidths d n) e A act τ
  have h := cycle_mean d n p hp hp1 R (fun H => (twirlState A H τ).vonNeumann) mono sub
  dsimp only at h
  rw [(reference_ends (portWidths d n) e A act τ).1, QIT.State.vonNeumann_reindex] at h
  have low := reference_ordinary (portWidths d n) e A act τ n count small
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr hp1)) le_rfl) (by norm_num))) h

/-- The conditioning variable may specify any ensemble of joint inputs.
Its entropy appears once for each use of the chord to identity. -/
theorem cycle_information {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : QIT.Ensemble ι (Survival.Rows b m)) :
    let F := switchEntropy d n p R A
    let D := ((b*m : ℕ) : ℝ)
    let Δ := D - E.averageState.vonNeumann
    let I := F E.averageState - ∑ x, (E.probs x : ℝ) * F (E.states x)
    let H := -(∑ x, QIT.xlog2 (E.probs x : ℝ))
    3*I - 2*p*(Δ+H) - 2*(1-p)*(180*n) ≤
      D - ∑ x, (E.probs x : ℝ) * joinedEntropy d n p R A (E.states x) := by
  exact conditional_cycle E (switchEntropy d n p R A) (joinedEntropy d n p R A)
    ((b*m : ℕ) : ℝ) p (180*n) hp (switch_entropy_upper d n p hp hp1 R A E.averageState)
    (cycle_entropy d n p hp hp1 R e A act hc small)

end Noncomputability.Mask
end

/- Noncomputability.CycleOutput -/
section
/-! # Entropy of the switched channel conditional on the public flags -/
namespace Noncomputability.Mask
open Nonadditivity Channels FlagEntropy RealPauli ReferencePurity Finset
open scoped Classical

set_option synthInstance.maxSize 8192

private theorem unit_twirl_entropy {B G K : Type} [Fintype B] [DecidableEq B]
    [AddGroup G] [Fintype G] [Fintype K]
    (U : G → unitary (Matrix B B ℂ)) (H : AddSubgroup G) (T : KrausChannel B B K)
    (hT : ∀ X, T.map X = (KrausChannel.uniformUnitary (fun a : H => U a.val)).map X)
    (ρ : QIT.State B) :
    (twirlState U H (ρ.reindex (Equiv.uniqueProd B Unit).symm)).vonNeumann =
      (T.output (Purity.density ρ)).vonNeumann / Real.log 2 := by
  let e := (Equiv.uniqueProd B Unit).symm
  have eq : twirlState U H (ρ.reindex e) =
      (toState (T.output (Purity.density ρ))).reindex e := by
    apply QIT.State.ext
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    change block (twirlState U H (ρ.reindex e)).matrix i j x y = T.map ρ.matrix x y
    have single : block (ρ.reindex e).matrix i j = ρ.matrix := rfl
    rw [twirl_block, single, hT, KrausChannel.uniformUnitary,
      KrausChannel.randomUnitary_map, smul_sum]
    simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [eq, QIT.State.vonNeumann_reindex, eq_div_iff (Real.log_pos one_lt_two).ne']
  exact toState_entropy _

/-- Each public branch agrees with its displacement twirl, independently
of the selected Kraus representation. Entropies on both sides are in bits. -/
theorem switch_output_entropy {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    {b m : ℕ} (p : ℝ) (R : Fin 3 → Flag d)
    (A : Dual (portWidths d n) → unitary (Register b m))
    {K : Type} [Fintype K] [DecidableEq K]
    (T : (Fin n → SwitchFlag d) → KrausChannel (Survival.Rows b m) (Survival.Rows b m) K)
    (impl : ∀ u X, (T u).map X = (KrausChannel.uniformUnitary
      (fun a : erase (portWidths d n) (flagEquiv d n (choice d R ∘ u)) => A a.val)).map X)
    (ρ : QIT.State (Survival.Rows b m)) :
    switchEntropy d n p R A ρ =
      ∑ u, (∏ j, switchWeight d p (u j)) * (((T u).output (Purity.density ρ)).vonNeumann /
        Real.log 2) := by
  unfold switchEntropy switchMean
  exact sum_congr rfl fun u _ => congrArg (fun s => (∏ j, switchWeight d p (u j)) * s)
    (unit_twirl_entropy A _ (T u) (impl u) ρ)

end Noncomputability.Mask
end

/- Noncomputability.LayoutWords -/
section
/-! # Effective quantification over variable finite alphabets

A word is given by its integer index. A function on words is given by
the integer whose rows are the values of its table. The two generic
counting lemmas allow the alphabet itself to depend on the input.
-/
noncomputable section
namespace Noncomputability.Layout
open Sharing Primrec

def lookup (r t : ℕ) (x : Word r) : Word r :=
  (Binary.wordEquiv r).symm (Fin.ofNat _ (Binary.row r t (Binary.wordEquiv r x)))

variable {α β : Type} [Primcodable α] [Primcodable β]
  {r : α → ℕ} {x y : ∀ a, Word (r a)}

def WRec (x : ∀ a : α, Word (r a)) : Prop :=
  Primrec fun a => (Binary.wordEquiv (r a) (x a)).val

def MapRec (g : ∀ a : α, Word (r a) → Word (r a)) : Prop :=
  ∀ (β : Type) [Primcodable β] (f : β → α), Primrec f →
    ∀ x : (z : β) → Word (r (f z)), WRec x → WRec (fun z => g (f z) (x z))

theorem WRec.comp (hx : WRec x) {f : β → α} (hf : Primrec f) :
    WRec (fun z => x (f z)) := by
  unfold WRec at hx ⊢
  exact hx.comp hf

theorem MapRec.comp {g : ∀ a, Word (r a) → Word (r a)} (hg : MapRec g)
    {f : β → α} (hf : Primrec f) : MapRec (fun z => g (f z)) :=
  fun γ _ u hu => hg γ (f ∘ u) (hf.comp hu)

theorem MapRec.apply {g : ∀ a, Word (r a) → Word (r a)} (hg : MapRec g) (hx : WRec x) :
    WRec (fun a => g a (x a)) := hg α id .id x hx

theorem lookup_rec {t : α → ℕ} (hr : Primrec r) (ht : Primrec t) :
    MapRec (fun a => lookup (r a) (t a)) := by
  intro γ _ f hf z hz
  unfold WRec
  refine (nat_mod.comp (Binary.row_rec (hr.comp hf) (ht.comp hf) hz)
    (Binary.pow_rec.comp (const 2) (hr.comp hf))).of_eq fun a => ?_
  simp only [lookup,Equiv.apply_symm_apply,Fin.val_ofNat]

theorem WRec.eq (hx : WRec x) (hy : WRec y) : PrimrecPred fun a => x a = y a :=
  (Primrec.eq.comp hx hy).of_eq fun a => by rw [Fin.val_inj, Equiv.apply_eq_iff_eq]

theorem WRec.add (hx : WRec x) (hy : WRec y) (hr : Primrec r) :
    WRec (fun a => x a + y a) :=
  (Binary.wordAdd_rec hr hx hy).of_eq fun _ => Binary.wordAdd_eq _ _

theorem WRec.dot (hx : WRec x) (hy : WRec y) (hr : Primrec r) :
    Primrec fun a => (Survival.dot (x a) (y a)).val := by
  refine (nat_mod.comp (Binary.overlap_rec hr hx hy) (const 2)).of_eq fun _ => ?_
  rw [← ZMod.val_natCast, Binary.overlap_eq]

theorem wzero : WRec (r := r) (fun _ => 0) :=
  (const 0).of_eq fun _ => (Binary.wordEquiv_zero _).symm

theorem imp_rec {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a → q a :=
  (hp.not.or hq).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

theorem finite_all {ι : Type} [Fintype ι] {p : α → ι → Prop}
    (hp : ∀ i, PrimrecPred fun a => p a i) :
    PrimrecPred fun a => ∀ i, p a i := by
  classical
  suffices h : ∀ s : Finset ι, PrimrecPred fun a => ∀ i ∈ s, p a i from
    (h Finset.univ).of_eq fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (Primrec.eq.comp (const 0) (const 0)).of_eq fun a => by simp
  | @insert i s _ ih => exact ((hp i).and ih).of_eq fun a => by simp

section Count
variable {n : α → ℕ} (hn : Primrec n) (pos : ∀ a, 0 < n a)
  {X : α → Type} (e : ∀ a, X a ≃ Fin (n a)) {p : ∀ a, X a → Prop}
  (hp : PrimrecPred fun z : α × ℕ =>
    p z.1 ((e z.1).symm ⟨z.2 % n z.1, Nat.mod_lt _ (pos z.1)⟩))

include hn hp in
theorem index_all_rec : PrimrecPred fun a => ∀ x, p a x := by
  refine (GramCode.bounded (p := fun a i =>
    p a ((e a).symm ⟨i % n a, Nat.mod_lt _ (pos a)⟩)) hn hp).of_eq fun a => ?_
  refine ⟨fun h x => ?_,fun h i _ => h _⟩
  have he : (⟨(e a x).val % n a, Nat.mod_lt _ (pos a)⟩ : Fin (n a)) = e a x :=
    Fin.ext (Nat.mod_eq_of_lt (e a x).isLt)
  simpa only [he, Equiv.symm_apply_apply] using h _ (e a x).isLt

include hn hp in
theorem index_count_rec : Primrec fun a => Nat.card {x : X a // p a x} := by
  classical
  let q (a : α) (i : ℕ) := p a ((e a).symm ⟨i % n a, Nat.mod_lt _ (pos a)⟩)
  refine (Binary.sum_rec (f := fun a i => if q a i then 1 else 0) hn
    (Primrec.ite hp (const 1) (const 0)).to₂).of_eq fun a => ?_
  letI := Fintype.ofEquiv (Fin (n a)) (e a).symm
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [← (e a).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : (⟨(e a x).val % n a, Nat.mod_lt _ (pos a)⟩ : Fin (n a)) = e a x :=
    Fin.ext (Nat.mod_eq_of_lt (e a x).isLt)
  simp only [q,he,Equiv.symm_apply_apply]

end Count

section Words
variable (hr : Primrec r) {p : ∀ a, Word (r a) → Prop}
  (hp : ∀ (β : Type) [Primcodable β] (f : β → α), Primrec f →
    ∀ x : (z : β) → Word (r (f z)), WRec x → PrimrecPred fun z => p (f z) (x z))

include hr hp in
private theorem word_test :
    PrimrecPred fun z : α × ℕ => p z.1 ((Binary.wordEquiv (r z.1)).symm
      ⟨z.2 % 2^(r z.1), Nat.mod_lt _ (by positivity)⟩) := by
  refine hp _ _ fst _ ?_
  unfold WRec
  refine (nat_mod.comp snd (Binary.pow_rec.comp (const 2) (hr.comp fst))).of_eq fun a => ?_
  rw [Equiv.apply_symm_apply]

include hr hp in
theorem word_all_rec : PrimrecPred fun a => ∀ x, p a x :=
  index_all_rec (Binary.pow_rec.comp (const 2) hr) (fun _ => by positivity)
    (fun a => Binary.wordEquiv (r a)) (p := p) (word_test hr hp)

include hr hp in
theorem word_count_rec : Primrec fun a => Nat.card {x : Word (r a) // p a x} :=
  index_count_rec (Binary.pow_rec.comp (const 2) hr) (fun _ => by positivity)
    (fun a => Binary.wordEquiv (r a)) (p := p) (word_test hr hp)

end Words
end Noncomputability.Layout
end
end

/- Noncomputability.FlagRank -/
section
/-! # Effective numbering of flags given by bounded certificates

Filter the full range of candidate codes in order. The resulting list has
no repetitions, so its length is the flag count and lookup is unranking.
-/
noncomputable section
namespace Noncomputability.Layout
open Primrec
open scoped Classical

private def accepted (n : ℕ) (p : ℕ → Prop) : List ℕ :=
  (List.range n).filter fun i => decide (p i)

private theorem mem_accepted (n : ℕ) (p : ℕ → Prop) (i : ℕ) :
    i ∈ accepted n p ↔ i < n ∧ p i := by
  simp [accepted]

private def pick (n : ℕ) (p : ℕ → Prop) (j : Fin (accepted n p).length) :
    {i : Fin n // p i.val} :=
  let h := (mem_accepted n p _).mp ((accepted n p).get_mem j)
  ⟨⟨(accepted n p).get j, h.1⟩, h.2⟩

private def pickEquiv (n : ℕ) (p : ℕ → Prop) :
    Fin (accepted n p).length ≃ {i : Fin n // p i.val} := by
  refine Equiv.ofBijective (pick n p) ⟨?_,?_⟩
  · have nd : (accepted n p).Nodup := List.nodup_range.filter _
    intro i j h
    exact nd.injective_get (congrArg (fun z => z.val.val) h)
  · intro i
    have mem := (mem_accepted n p i.val.val).mpr ⟨i.val.isLt,i.property⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp mem
    exact ⟨j, Subtype.ext (Fin.ext hj)⟩

variable {α : Type} [Primcodable α]

private theorem accepted_rec {n : α → ℕ} (hn : Primrec n) (p : α → ℕ → Prop)
    (hp : PrimrecPred fun a : α × ℕ => p a.1 a.2) :
    Primrec fun t => accepted (n t) (p t) := by
  simp only [accepted, ← List.filterMap_eq_filter]
  apply listFilterMap (list_range.comp hn)
  simp only [Primrec₂, Option.guard, decide_eq_true_eq]
  exact Primrec.ite hp (option_some_iff.mpr snd) (const none)

/-- Only the predicate on candidate codes must be effective. No pre-existing
numbering of the abstract flag type is required. -/
theorem rank_equiv {F : α → Type} [∀ t, Fintype (F t)] {n : α → ℕ}
    (hn : Primrec n) (p : α → ℕ → Prop)
    (hp : PrimrecPred fun a : α × ℕ => p a.1 a.2)
    (e : ∀ t, {i : Fin (n t) // p t i.val} ≃ F t) :
    Primrec (fun t => Fintype.card (F t)) ∧
      ∃ (E : ∀ t, F t ≃ Fin (Fintype.card (F t))) (u : α × ℕ → ℕ),
        Primrec u ∧ ∀ t (j : Fin (Fintype.card (F t))),
          u (t,j.val) = ((e t).symm ((E t).symm j)).val.val := by
  let g (t : α) := (pickEquiv (n t) (p t)).trans (e t)
  have card (t : α) : (accepted (n t) (p t)).length = Fintype.card (F t) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (g t)
  have h := accepted_rec hn p hp
  refine ⟨(list_length.comp h).of_eq card, fun t => (g t).symm.trans (finCongr (card t)),
    _, (list_getD 0).comp (h.comp fst) snd, ?_⟩
  intro t j
  let k := (finCongr (card t)).symm j
  change (accepted (n t) (p t)).getD k.val 0 = ((e t).symm (e t (pick (n t) (p t) k))).val.val
  rw [Equiv.symm_apply_apply]
  change (accepted (n t) (p t)).getD k.val 0 = (accepted (n t) (p t)).get k
  simp [List.getD_eq_getElem?_getD, k.isLt]

end Noncomputability.Layout
end
end

/- Noncomputability.FlagArray -/
section
/-! # Uniform indexing of a product of finite alphabets

Each factor is a decidable subset of a bounded interval. Use a common
binary row width to store a tuple. Only valid tuples are assigned indices,
so the public register contains exactly the original flags.
-/

namespace Noncomputability.Layout
open Primrec Binary
open scoped Classical

variable {ι : Type} [Fintype ι]

theorem array_equiv {F : ι → Type} {m : ι → ℕ} {r : ℕ} (bound : ∀ i, m i ≤ 2^r)
    (p : ι → ℕ → Prop) (e : ∀ i, {j : Fin (m i) // p i j.val} ≃ F i) :
    ∃ E : {t : Fin (2^(r * Fintype.card ι)) //
        ∀ i, row r t.val (Fintype.equivFin ι i) < m i ∧
          p i (row r t.val (Fintype.equivFin ι i))} ≃ (∀ i, F i),
      ∀ t i, ((e i).symm (E t i)).val.val = row r t.val.val (Fintype.equivFin ι i) := by
  let c := Fintype.equivFin ι
  let D := {t : Fin (2^(r * Fintype.card ι)) //
    ∀ i, row r t.val (c i) < m i ∧ p i (row r t.val (c i))}
  let f (t : D) (i : ι) := e i ⟨⟨_,(t.property i).1⟩,(t.property i).2⟩
  have read (t : D) (i : ι) : ((e i).symm (f t i)).val.val = row r t.val.val (c i) := by
    simp only [f, Equiv.symm_apply_apply]
  have inj : Function.Injective f := by
    intro t u h
    apply Subtype.ext
    apply (rowsEquiv r _).symm.injective
    funext j
    obtain ⟨i,rfl⟩ := c.surjective j
    apply (wordEquiv r).injective
    apply Fin.ext
    rw [row_symm, row_symm, ← read t, ← read u, h]
  have surj : Function.Surjective f := by
    intro x
    let a (i : ι) : Fin (2^r) :=
      ⟨((e i).symm (x i)).val.val,lt_of_lt_of_le ((e i).symm (x i)).val.isLt (bound i)⟩
    let t := rowsEquiv r _ (fun j => (wordEquiv r).symm (a (c.symm j)))
    have digit (i) : row r t.val (c i) = ((e i).symm (x i)).val.val := by
      simp only [t, row_eq, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      rfl
    have ok (i) : row r t.val (c i) < m i ∧ p i (row r t.val (c i)) := by
      rw [digit]
      exact ⟨((e i).symm (x i)).val.isLt,((e i).symm (x i)).property⟩
    refine ⟨⟨t,ok⟩,funext fun i => (e i).symm.injective (Subtype.ext (Fin.ext ?_))⟩
    exact (read ⟨t,ok⟩ i).trans (digit i)
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,read⟩

theorem rank_array [DecidableEq ι] {α : Type} [Primcodable α] {F : α → ι → Type}
    [∀ t i, Fintype (F t i)] {m : α → ι → ℕ} {r : α → ℕ}
    (hr : Primrec r) (hm : ∀ i, Primrec fun t => m t i) (bound : ∀ t i, m t i ≤ 2^(r t))
    (p : α → ι → ℕ → Prop) (hp : ∀ i, PrimrecPred fun a : α × ℕ => p a.1 i a.2)
    (e : ∀ t i, {j : Fin (m t i) // p t i j.val} ≃ F t i) :
    Primrec (fun t => Fintype.card (∀ i, F t i)) ∧
    ∃ (E : ∀ t, (∀ i, F t i) ≃ Fin (Fintype.card (∀ i, F t i))) (u : ι → α × ℕ → ℕ),
      (∀ i, Primrec (u i)) ∧ ∀ t (j : Fin (Fintype.card (∀ i, F t i))) i,
        u i (t,j.val) = ((e t i).symm ((E t).symm j i)).val.val := by
  choose E he using fun t => array_equiv (bound t) (p t) (e t)
  let c := Fintype.equivFin ι
  let P (t : α) (n : ℕ) := ∀ i, row (r t) n (c i) < m t i ∧ p t i (row (r t) n (c i))
  have hP : PrimrecPred fun a : α × ℕ => P a.1 a.2 := by
    apply finite_all
    intro i
    have h := row_rec (hr.comp (fst (β := ℕ))) snd (const (c i).val)
    exact (nat_lt.comp h ((hm i).comp fst)).and ((hp i).comp (fst.pair h))
  obtain ⟨hc,A,u,hu,eq⟩ := rank_equiv (pow_rec.comp (const 2)
    (nat_mul.comp hr (const (Fintype.card ι)))) P hP E
  refine ⟨hc,A,fun i z => row (r z.1) (u z) (c i),
    fun i => row_rec (hr.comp fst) hu (const _),fun t j i => ?_⟩
  dsimp only
  rw [eq]
  simpa only [Equiv.apply_symm_apply] using (he t ((E t).symm ((A t).symm j)) i).symm

end Noncomputability.Layout
end

/- Noncomputability.LayoutMaps -/
section
/-! # Finite tests for binary linear permutations and their transposes -/
namespace Noncomputability.Layout
open Sharing Primrec

/-- Read the values of f in binary index order and store all 2^r rows in a
single integer, in radix 2^r. -/
theorem table_exists {r : ℕ} (f : Word r → Word r) :
    ∃ t : Fin (2 ^ (r * 2^r)), lookup r t.val = f := by
  let rows : Survival.Rows r (2^r) := fun i => f ((Binary.wordEquiv r).symm i)
  refine ⟨Binary.rowsEquiv r _ rows, ?_⟩
  funext x
  rw [lookup, Binary.row_eq]
  simp [rows, Fin.ofNat_eq_cast]

/-- On a finite binary space, additivity and injectivity suffice. -/
def Permutes {r : ℕ} (f : Word r → Word r) : Prop :=
  Function.Injective f ∧ ∀ x y, f (x+y) = f x + f y

theorem permutes_iff {r : ℕ} (f : Word r → Word r) :
    Permutes f ↔ ∃ A : RandomPair.Change (Word r), ∀ x, f x = A x := by
  constructor
  · rintro ⟨inj, add⟩
    let F : Word r →ₗ[ZMod 2] Word r := (AddMonoidHom.mk' f add).toZModLinearMap 2
    have bij : Function.Bijective F :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, rfl⟩
    exact ⟨LinearEquiv.ofBijective F bij, fun _ => rfl⟩
  · rintro ⟨A,hA⟩
    rw [funext hA]
    exact ⟨A.injective, map_add A⟩

def Adjoints {r : ℕ} (f g : Word r → Word r) : Prop :=
  ∀ x y, Survival.dot (g x) y = Survival.dot x (f y)

theorem transpose_iff {b : ℕ} (A : RandomPair.Change (Graph.V b))
    (g : Graph.V b → Graph.V b) :
    Adjoints (fun x => A x) g ↔ ∀ x, g x = Graph.transposeChange A x := by
  constructor
  · intro h x
    exact Graph.dot_ext fun y => (h x y).trans (Graph.transpose_dot A x y).symm
  · intro h x y
    rw [h, Graph.transpose_dot]

variable {α : Type} [Primcodable α] {r : α → ℕ}
  {f g : ∀ a, Word (r a) → Word (r a)}

private theorem pair_all_rec (hr : Primrec r) {p : ∀ a, Word (r a) → Word (r a) → Prop}
    (hp : ∀ (β : Type) [Primcodable β] (s : β → α), Primrec s →
      ∀ x y : (z : β) → Word (r (s z)), WRec x → WRec y →
        PrimrecPred fun z => p (s z) (x z) (y z)) :
    PrimrecPred fun a => ∀ x y, p a x y := by
  apply word_all_rec hr
  intro β _ s hs x hx
  apply word_all_rec (hr.comp hs)
  intro γ _ t ht y hy
  exact hp γ (s ∘ t) (hs.comp ht) (fun z => x (t z)) y (hx.comp ht) hy

theorem permutes_rec (hr : Primrec r) (hf : MapRec (r := r) f) :
    PrimrecPred fun a => Permutes (f a) := by
  have h : PrimrecPred fun a => ∀ x y,
      (f a x = f a y → x = y) ∧ f a (x+y) = f a x + f a y := by
    apply pair_all_rec hr
    intro β _ s hs x y hx hy
    have fx := hf β s hs x hx
    have fy := hf β s hs y hy
    have sum := hf β s hs _ (hx.add hy (hr.comp hs))
    exact (imp_rec (fx.eq fy) (hx.eq hy)).and (sum.eq (fx.add fy (hr.comp hs)))
  exact h.of_eq fun _ =>
    ⟨fun H => ⟨fun x y => (H x y).1, fun x y => (H x y).2⟩,
      fun H x y => ⟨fun e => H.1 e, H.2 x y⟩⟩

theorem adjoints_rec (hr : Primrec r) (hf : MapRec (r := r) f) (hg : MapRec (r := r) g) :
    PrimrecPred fun a => Adjoints (f a) (g a) := by
  unfold Adjoints
  apply pair_all_rec hr
  intro β _ s hs x y hx hy
  exact (Primrec.eq.comp ((hg β s hs x hx).dot hy (hr.comp hs))
    (hx.dot (hf β s hs y hy) (hr.comp hs))).of_eq fun _ => (ZMod.val_injective 2).eq_iff

end Noncomputability.Layout
end

/- Noncomputability.LayoutDecode -/
section
/-! # The 61 linear maps in a single bounded table

Decode an invalid row by the identity so the operation is total on all
integers. Validity is checked separately. In an accepted table every
map agrees with the stored entries.
-/
noncomputable section
namespace Noncomputability.Layout
open Graph RandomPair Primrec
open scoped Classical

def raw (b t i : ℕ) : V b → V b := lookup (b+b) (Binary.row (tableBits b) t i)

def change (b t i : ℕ) : Change (V b) :=
  if h : Permutes (raw b t i) then ((permutes_iff _).mp h).choose else LinearEquiv.refl _ _

def controls (b t : ℕ) (i : Fin 5) := change b t i.val
def helpers (b t : ℕ) (j : Fin 56) := change b t (5+j.val)

def Valid (b t : ℕ) : Prop := ∀ i : Fin 61, Permutes (raw b t i.val)

theorem change_apply {b t i : ℕ} (h : Permutes (raw b t i)) (x : V b) :
    change b t i x = raw b t i x := by
  rw [change, dif_pos h]
  exact (((permutes_iff _).mp h).choose_spec x).symm

private theorem raw_val (b t i : ℕ) (x : V b) :
    value b t i (Binary.wordEquiv (b+b) x) =
      (Binary.wordEquiv (b+b) (raw b t i x)).val := by
  unfold raw lookup
  rw [Equiv.apply_symm_apply, Fin.val_ofNat, Nat.mod_eq_of_lt]
  · rfl
  · exact Nat.mod_lt _ (by positivity)

theorem encodes {b t : ℕ} (lt : t < bound b) (h : Valid b t) :
    Encodes b t (controls b t) (helpers b t) := by
  refine ⟨lt, fun i x => ?_, fun j x => ?_⟩
  · rw [controls, change_apply (h ⟨i.val, by omega⟩), raw_val]
  · rw [helpers, change_apply (h ⟨5+j.val, by omega⟩), raw_val]

private theorem store (b : ℕ) (A : Fin 61 → Change (V b)) :
    ∃ t, t < bound b ∧ Valid b t ∧ ∀ i : Fin 61, change b t i.val = A i := by
  choose z hz using fun i => table_exists (fun x => A i x)
  let rows : Survival.Rows (tableBits b) 61 :=
    fun i => (Binary.wordEquiv (tableBits b)).symm (z i)
  let t := Binary.rowsEquiv _ _ rows
  have read (i : Fin 61) : raw b t.val i.val = fun x => A i x := by
    unfold raw t
    rw [Binary.row_eq]
    dsimp only [rows]
    erw [(Binary.wordEquiv (tableBits b)).apply_symm_apply (z i)]
    exact hz i
  have hv : Valid b t.val := fun i => (permutes_iff _).mpr ⟨A i,congrFun (read i)⟩
  refine ⟨t.val,t.isLt,hv,fun i => LinearEquiv.ext fun x => ?_⟩
  exact (change_apply (hv i) x).trans (congrFun (read i) x)

theorem store_layout {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b)) :
    ∃ t, t < bound b ∧ Valid b t ∧ controls b t = L ∧ helpers b t = w := by
  obtain ⟨t,lt,hv,h⟩ := store b (Fin.append L w)
  refine ⟨t,lt,hv,funext fun i => ?_,funext fun j => ?_⟩
  · exact (h (i.castAdd 56)).trans (Fin.append_left L w i)
  · exact (h (Fin.natAdd 5 j)).trans (Fin.append_right L w j)

section Rec
variable {α : Type} [Primcodable α] {b t i : α → ℕ}

theorem bits_rec (hb : Primrec b) : Primrec fun a => tableBits (b a) :=
  nat_mul.comp (nat_add.comp hb hb) (Binary.pow_rec.comp (const 2) (nat_add.comp hb hb))

theorem bound_rec (hb : Primrec b) : Primrec fun a => bound (b a) :=
  Binary.pow_rec.comp (const 2) (nat_mul.comp (bits_rec hb) (const 61))

theorem raw_rec (hb : Primrec b) (ht : Primrec t) (hi : Primrec i) :
    MapRec (fun a => raw (b a) (t a) (i a)) :=
  lookup_rec (nat_add.comp hb hb) (Binary.row_rec (bits_rec hb) ht hi)

theorem valid_rec (hb : Primrec b) (ht : Primrec t) :
    PrimrecPred fun a => Valid (b a) (t a) := by
  unfold Valid
  exact finite_all fun i => permutes_rec (nat_add.comp hb hb) (raw_rec hb ht (const i.val))

theorem change_rec (hb : Primrec b) (ht : Primrec t) (hi : Primrec i) :
    MapRec (fun a x => change (b a) (t a) (i a) x) := by
  intro β _ f hf x hx
  have g := raw_rec hb ht hi
  have hp := (permutes_rec (nat_add.comp hb hb) g).comp hf
  unfold WRec
  refine (Primrec.ite hp (g β f hf x hx) hx).of_eq fun z => ?_
  dsimp only
  by_cases h : Permutes (raw (b (f z)) (t (f z)) (i (f z)))
  · rw [if_pos h, change_apply h]
  · rw [if_neg h, change, dif_neg h]
    rfl

end Rec
end Noncomputability.Layout
end
end

/- Noncomputability.LayoutConcat -/
section
/-! # Binary arithmetic for the payload coordinates -/
namespace Noncomputability.Layout
open Sharing Primrec

/-- The first word occupies the low bits. -/
theorem concat_val {r s : ℕ} (x : Word r) (y : Word s) :
    (Binary.wordEquiv (r+s) (Graph.concat r s (x,y))).val =
      (Binary.wordEquiv r x).val + 2^r * (Binary.wordEquiv s y).val := by
  change (∑ i, (Fin.append x y i).val * 2^i.val) = _
  rw [Fin.sum_univ_add, Binary.wordEquiv_val, Binary.wordEquiv_val, Finset.mul_sum]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, pow_add,
    mul_left_comm]

private theorem split_val {r s : ℕ} (z : Word (r+s)) :
    (Binary.wordEquiv (r+s) z).val =
      (Binary.wordEquiv r ((Graph.concat r s).symm z).1).val +
        2^r * (Binary.wordEquiv s ((Graph.concat r s).symm z).2).val := by
  simpa only [Prod.mk.eta, AddEquiv.apply_symm_apply] using
    concat_val ((Graph.concat r s).symm z).1 ((Graph.concat r s).symm z).2

variable {α : Type} [Primcodable α] {r s : α → ℕ}

theorem WRec.concat {x : ∀ a, Word (r a)} {y : ∀ a, Word (s a)}
    (hx : WRec x) (hy : WRec y) (hr : Primrec r) :
    WRec (fun a => Graph.concat (r a) (s a) (x a, y a)) :=
  (nat_add.comp hx (nat_mul.comp (Binary.pow_rec.comp (const 2) hr) hy)).of_eq
    fun a => (concat_val (x a) (y a)).symm

theorem WRec.left {x : ∀ a, Word (r a + s a)} (hx : WRec x) (hr : Primrec r) :
    WRec (fun a => ((Graph.concat (r a) (s a)).symm (x a)).1) := by
  refine (nat_mod.comp hx (Binary.pow_rec.comp (const 2) hr)).of_eq fun a => ?_
  rw [split_val (x a), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)]

theorem WRec.right {x : ∀ a, Word (r a + s a)} (hx : WRec x) (hr : Primrec r) :
    WRec (fun a => ((Graph.concat (r a) (s a)).symm (x a)).2) := by
  refine (nat_div.comp hx (Binary.pow_rec.comp (const 2) hr)).of_eq fun a => ?_
  rw [split_val (x a), Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 2) _),
    Nat.div_eq_of_lt (Fin.isLt _), zero_add]

/-- Exchanging the payload halves is effective uniformly in the block width. -/
theorem swap_rec {b : α → ℕ} (hb : Primrec b) : MapRec (fun a x => Graph.swap (b a) x) := by
  intro β _ f hf x hx
  have h := hb.comp hf
  exact (hx.right (s := b ∘ f) h).concat (hx.left (s := b ∘ f) h) h

end Noncomputability.Layout
end

/- Noncomputability.FlagBlock -/
section
/-! # Numbering one block of the public mask flag

All words in the table have length 2b. A valid table describes a linear
permutation of the concatenated shift and phase coordinates. Each such
permutation occurs exactly once within the table bound.
-/

noncomputable section
namespace Noncomputability.Layout
open Primrec
open scoped Classical

def validBlock (b t : ℕ) : Prop := Permutes (lookup (b+b) t)

private def joined (b : ℕ) : Mask.Block b ≃ₗ[ZMod 2] Graph.V b :=
  { Graph.join b with map_smul' := ZMod.map_smul (Graph.join b) }

/-- Read the first table and separate the two coordinates again. -/
def readBlock (b t : ℕ) : Mask.Change b :=
  ((joined b).trans (change b t 0)).trans (joined b).symm

private theorem block_lookup (b : ℕ)
    (i : {t : Fin (2^(tableBits b)) // validBlock b t.val}) (x : Mask.Block b) :
    joined b (readBlock b i.val.val x) = lookup (b+b) i.val.val (joined b x) := by
  have first : raw b i.val.val 0 = lookup (b+b) i.val.val := by
    rw [raw, Binary.row, Binary.digit, pow_zero, Nat.div_one, Nat.mod_eq_of_lt i.val.isLt]
  have ok : Permutes (raw b i.val.val 0) := first.symm ▸ i.property
  rw [readBlock, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, change_apply ok, first]

private theorem table_row {r : ℕ} (t : Fin (2^(r * 2^r))) (i : Fin (2^r)) :
    lookup r t.val ((Binary.wordEquiv r).symm i) =
      (Binary.rowsEquiv r (2^r)).symm t i := by
  obtain ⟨x,rfl⟩ := (Binary.rowsEquiv r (2^r)).surjective t
  simp [lookup, Fin.ofNat_eq_cast]

def blockEquiv (b : ℕ) :
    {t : Fin (2^(tableBits b)) // validBlock b t.val} ≃ Mask.Change b := by
  refine Equiv.ofBijective (fun i => readBlock b i.val.val) ⟨?_, ?_⟩
  · intro i j h
    have eq (x : Graph.V b) : lookup (b+b) i.val.val x = lookup (b+b) j.val.val x := by
      obtain ⟨x,rfl⟩ := (joined b).surjective x
      rw [← block_lookup b i, ← block_lookup b j]
      exact congrArg (fun A : Mask.Change b => joined b (A x)) h
    apply Subtype.ext
    apply (Binary.rowsEquiv (b+b) (2^(b+b))).symm.injective
    funext u
    erw [← table_row (r := b+b) i.val u, ← table_row (r := b+b) j.val u, eq]
  · intro A
    let B := ((joined b).symm.trans A).trans (joined b)
    obtain ⟨t, ht⟩ := table_exists (fun x => B x)
    have ok : validBlock b t.val := (permutes_iff _).mpr ⟨B, congrFun ht⟩
    refine ⟨⟨t,ok⟩, LinearEquiv.ext fun x => (joined b).injective ?_⟩
    rw [block_lookup b ⟨t,ok⟩ x]
    simpa only [B, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using
      congrFun ht (joined b x)

theorem blockEquiv_apply (b : ℕ) (i : {t : Fin (2^(tableBits b)) // validBlock b t.val}) :
    blockEquiv b i = readBlock b i.val.val := rfl

theorem table_spec (b : ℕ) (g : Mask.Change b) (x : Mask.Block b) :
    let c := ((blockEquiv b).symm g).val.val
    lookup (b+b) c (Graph.join b x) = Graph.join b (g x) := by
  have h := block_lookup b ((blockEquiv b).symm g) x
  rw [← blockEquiv_apply, Equiv.apply_symm_apply] at h
  exact h.symm

variable {α : Type} [Primcodable α] {b t : α → ℕ}

theorem validBlock_rec (hb : Primrec b) (ht : Primrec t) :
    PrimrecPred fun a => validBlock (b a) (t a) :=
  permutes_rec (nat_add.comp hb hb) (lookup_rec (nat_add.comp hb hb) ht)

theorem readBlock_rec (hb : Primrec b) (ht : Primrec t) {x : ∀ a, Mask.Block (b a)}
    (hp : WRec fun a => (x a).1) (hq : WRec fun a => (x a).2) :
    WRec fun a => (readBlock (b a) (t a) (x a)).2 :=
  ((change_rec hb ht (const 0)).apply (hp.concat hq hb)).right (s := b) hb

end Noncomputability.Layout
end
end

/- Noncomputability.LayoutExpansion -/
section
/-! # Testing binary dimension expansion by counting words

A word of length 2^r is the membership table of a subset of the r-bit
words. Over the binary field it suffices to test zero and addition for
this table to represent a subspace. Both dimensions in the expansion
inequality are then recovered from counts of words.
-/

noncomputable section
namespace Noncomputability.Layout
open Sharing Primrec Finset

private def marked {r : ℕ} (m : Word (2^r)) (x : Word r) : Prop :=
  m (Binary.wordEquiv r x) = 1

/-- The matching exponent is unique on powers of two. -/
private def exponent (s : ℕ) : ℕ :=
  ∑ i : Fin s, if 2^i.val = s then i.val else 0

private theorem exponent_pow (k : ℕ) : exponent (2^k) = k := by
  let i : Fin (2^k) := ⟨k, k.lt_two_pow_self⟩
  rw [exponent, sum_eq_single_of_mem i (mem_univ _)]
  · exact if_pos rfl
  · intro j _ hj
    refine if_neg fun h => hj (Fin.ext ?_)
    exact (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective h

private def dim {r : ℕ} (p : Word r → Prop) : ℕ :=
  exponent (Nat.card {x : Word r // p x})

private theorem dim_eq {r : ℕ} {p : Word r → Prop} (U : Submodule (ZMod 2) (Word r))
    (hp : ∀ x, p x ↔ x ∈ U) : dim p = Module.finrank (ZMod 2) U := by
  let e : {x : Word r // p x} ≃ U := Equiv.subtypeEquivRight hp
  rw [dim, Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_zmod, exponent_pow]

private def test {r : ℕ} (L : Fin 5 → Word r → Word r) (m : Word (2^r)) : Prop :=
  let i := dim (marked m)
  let j := dim (fun x => ∀ k, marked m (L k x))
  3 * min i (r-i) ≤ 10 * (i-j)

/-- Test the dimension inequality on all binary membership tables. -/
def Growth {r : ℕ} (L : Fin 5 → Word r → Word r) : Prop :=
  ∀ m : Word (2^r), marked m 0 →
    (∀ x y, marked m x → marked m y → marked m (x+y)) → test L m

private theorem test_iff {r : ℕ} (L : Fin 5 → RandomPair.Change (Word r))
    (m : Word (2^r)) (U : Submodule (ZMod 2) (Word r)) (hm : ∀ x, marked m x ↔ x ∈ U) :
    test (fun k x => L k x) m ↔
      let i := Module.finrank (ZMod 2) U
      let V := ⨅ k, U.comap (L k).toLinearMap
      3 * min i (Module.finrank (ZMod 2) (Word r) - i) ≤ 10 * (i - Module.finrank (ZMod 2) V) := by
  let V := ⨅ k, U.comap (L k).toLinearMap
  have hv (x) : (∀ k, marked m (L k x)) ↔ x ∈ V := by
    simp only [V, Submodule.mem_iInf, Submodule.mem_comap, hm]
    rfl
  have hr : Module.finrank (ZMod 2) (Word r) = r := by simp [Word]
  dsimp only [test]
  rw [dim_eq U hm, dim_eq V hv, hr]

theorem growth_iff {r : ℕ} (L : Fin 5 → RandomPair.Change (Word r)) :
    Growth (fun i x => L i x) ↔ Expander.Expands L := by
  classical
  constructor
  · intro h U
    let m : Word (2^r) := fun i => if (Binary.wordEquiv r).symm i ∈ U then 1 else 0
    have hm (x) : marked m x ↔ x ∈ U := by simp [marked, m]
    apply (test_iff L m U hm).mp
    exact h m ((hm 0).mpr U.zero_mem) (fun x y hx hy =>
      (hm _).mpr (U.add_mem ((hm _).mp hx) ((hm _).mp hy)))
  · intro h m zero add
    let U : Submodule (ZMod 2) (Word r) :=
      { carrier := {x | marked m x}
        zero_mem' := zero
        add_mem' := fun {x y} => add x y
        smul_mem' := by
          intro c x hx
          rcases (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) c with rfl | rfl
          · rw [zero_smul]
            exact zero
          · rw [one_smul]
            exact hx }
    exact (test_iff L m U fun _ => Iff.rfl).mpr (h U)

variable {α : Type} [Primcodable α] {r : α → ℕ}
    {L : ∀ a, Fin 5 → Word (r a) → Word (r a)} {m : ∀ a, Word (2 ^ r a)}

private theorem marked_rec {x : ∀ a, Word (r a)} (hm : WRec m) (hx : WRec x) :
    PrimrecPred fun a => marked (m a) (x a) := by
  refine (Primrec.eq.comp (Binary.bit_rec.comp hm hx) (const 1)).of_eq fun a => ?_
  rw [Binary.bit_eq]
  exact ZMod.val_eq_one (by decide : 1 < 2) _

private theorem exponent_rec {s : α → ℕ} (hs : Primrec s) :
    Primrec fun a => exponent (s a) :=
  Binary.sum_rec (f := fun a i => if 2^i = s a then i else 0) hs
    (Primrec.ite (Primrec.eq.comp (Binary.pow_rec.comp (const 2) snd) (hs.comp fst))
      snd (const 0)).to₂

private theorem closed_rec (hr : Primrec r) (hm : WRec m) :
    PrimrecPred fun a => ∀ x y, marked (m a) x → marked (m a) y → marked (m a) (x+y) := by
  apply word_all_rec hr
  intro β _ f hf x hx
  apply word_all_rec (hr.comp hf)
  intro γ _ g hg y hy
  have ht := hm.comp (hf.comp hg)
  have hu := hx.comp hg
  exact imp_rec (marked_rec ht hu) (imp_rec (marked_rec ht hy)
    (marked_rec ht (hu.add hy (hr.comp (hf.comp hg)))))

private theorem test_rec (hr : Primrec r) (hL : ∀ i, MapRec (r := r) (fun a => L a i))
    (hm : WRec m) : PrimrecPred fun a => test (L a) (m a) := by
  have hi : Primrec fun a => dim (marked (m a)) := by
    apply exponent_rec
    apply word_count_rec hr
    intro β _ f hf x hx
    exact marked_rec (hm.comp hf) hx
  have hj : Primrec fun a => dim (fun x => ∀ k, marked (m a) (L a k x)) := by
    apply exponent_rec
    apply word_count_rec hr
    intro β _ f hf x hx
    apply finite_all
    intro k
    exact marked_rec (hm.comp hf) (hL k β f hf x hx)
  exact nat_le.comp (nat_mul.comp (const 3) (nat_min.comp hi (nat_sub.comp hr hi)))
    (nat_mul.comp (const 10) (nat_sub.comp hi hj))

theorem growth_rec (hr : Primrec r) (hL : ∀ i, MapRec (r := r) (fun a => L a i)) :
    PrimrecPred fun a => Growth (L a) := by
  unfold Growth
  apply word_all_rec (Binary.pow_rec.comp (const 2) hr)
  intro β _ f hf t ht
  refine imp_rec (marked_rec ht (wzero (r := r ∘ f))) (imp_rec (closed_rec (hr.comp hf) ht) ?_)
  exact test_rec (L := fun z => L (f z)) (hr.comp hf) (fun i => (hL i).comp hf) ht

end Noncomputability.Layout
end
end

/- Noncomputability.LayoutData -/
section
/-! # Effective enumeration of graph labels

Each of the 119 fixed slots holds a word of length 2b. Numbering the slots
once allows each projection from a data code to be read as a radix digit.
-/
namespace Noncomputability.Layout
open Graph Primrec

variable {α : Type} [Primcodable α] {b : α → ℕ}

/-- The code of every individual word is primitive recursive in the input. -/
def DRec (x : ∀ a, Graph.Data (b a)) : Prop :=
  (∀ i, WRec (fun a => ((x a).1.1 i).1) ∧ WRec (fun a => ((x a).1.1 i).2)) ∧
    WRec (fun a => (x a).1.2) ∧
    (∀ j, WRec (fun a => ((x a).2 j).1) ∧ WRec (fun a => ((x a).2 j).2))

theorem DRec.comp {β : Type} [Primcodable β] {f : β → α} {x : ∀ a, Graph.Data (b a)}
    (hx : DRec x) (hf : Primrec f) : DRec (fun z => x (f z)) :=
  ⟨fun i => ⟨(hx.1 i).1.comp hf, (hx.1 i).2.comp hf⟩, hx.2.1.comp hf,
    fun j => ⟨(hx.2.2 j).1.comp hf, (hx.2.2 j).2.comp hf⟩⟩

private abbrev Slot := ((Fin 3 × Bool) ⊕ Unit) ⊕ (Fin 56 × Bool)

private def dataSlots (b : ℕ) : Graph.Data b ≃ (Slot → V b) where
  toFun x
    | .inl (.inl (i,false)) => (x.1.1 i).1
    | .inl (.inl (i,true)) => (x.1.1 i).2
    | .inl (.inr ()) => x.1.2
    | .inr (j,false) => (x.2 j).1
    | .inr (j,true) => (x.2 j).2
  invFun y :=
    ((fun i => (y (.inl (.inl (i,false))), y (.inl (.inl (i,true)))), y (.inl (.inr ()))),
      fun j => (y (.inr (j,false)), y (.inr (j,true))))
  left_inv _ := rfl
  right_inv y := by
    funext s
    rcases s with ((⟨i,_|_⟩|⟨⟩)|⟨j,_|_⟩) <;> rfl

private def dataSize (b : ℕ) := 2 ^ ((b+b) * Fintype.card Slot)

private noncomputable def dataCode (b : ℕ) : Graph.Data b ≃ Fin (dataSize b) :=
  (dataSlots b).trans (((Fintype.equivFin Slot).arrowCongr (Equiv.refl (V b))).trans
    (Binary.rowsEquiv (b+b) (Fintype.card Slot)))

private theorem size_rec (hb : Primrec b) : Primrec fun a => dataSize (b a) :=
  Binary.pow_rec.comp (const 2) (nat_mul.comp (nat_add.comp hb hb) (const (Fintype.card Slot)))

private theorem size_pos (b : ℕ) : 0 < dataSize b := pow_pos (by decide) _

private theorem decode_rec (hb : Primrec b) (u : ∀ a, Fin (dataSize (b a)))
    (hu : Primrec fun a => (u a).val) :
    DRec (fun a => (dataCode (b a)).symm (u a)) := by
  have read (s : Slot) :
      WRec (fun a => (Binary.rowsEquiv (b a+b a) (Fintype.card Slot)).symm (u a)
        (Fintype.equivFin Slot s)) := by
    refine (Binary.row_rec (nat_add.comp hb hb) hu (const (Fintype.equivFin Slot s).val)).of_eq ?_
    exact fun a => (Binary.row_symm (b := b a+b a) (m := Fintype.card Slot)
      (u a) (Fintype.equivFin Slot s)).symm
  exact ⟨fun i => ⟨read (.inl (.inl (i,false))), read (.inl (.inl (i,true)))⟩,
    read (.inl (.inr ())), fun j => ⟨read (.inr (j,false)), read (.inr (j,true))⟩⟩

variable (hb : Primrec b) {p : ∀ a, Graph.Data (b a) → Prop}
  (hp : ∀ (β : Type) [Primcodable β] (f : β → α), Primrec f →
    ∀ x : (z : β) → Graph.Data (b (f z)), DRec x → PrimrecPred fun z => p (f z) (x z))

include hb hp

private theorem data_test :
    PrimrecPred fun z : α × ℕ => p z.1 ((dataCode (b z.1)).symm
      ⟨z.2 % dataSize (b z.1), Nat.mod_lt _ (size_pos _)⟩) := by
  refine hp _ _ fst _ ?_
  exact decode_rec (hb.comp fst) _ (nat_mod.comp snd ((size_rec hb).comp fst))

/-- Count the labels passing a uniformly primitive recursive test. -/
theorem data_count_rec : Primrec fun a => Nat.card {x : Graph.Data (b a) // p a x} :=
  index_count_rec (size_rec hb) (fun a => size_pos (b a)) (fun a => dataCode (b a))
    (p := p) (data_test hb hp)

/-- Test a uniformly primitive recursive property on every graph label. -/
theorem data_all_rec : PrimrecPred fun a => ∀ x, p a x :=
  index_all_rec (size_rec hb) (fun a => size_pos (b a)) (fun a => dataCode (b a))
    (p := p) (data_test hb hp)

end Noncomputability.Layout
end

/- Noncomputability.LayoutSigns -/
section
/-! # Effective evaluation of the graph signs

At each helper, the basis and route are fixed. The only operations on
the input words are coordinate selection, application of a transpose,
and addition of the helper contributions.
-/

namespace Noncomputability.Layout
open Primrec Graph

variable {α : Type} [Primcodable α] {b : α → ℕ}

/-- Both coordinates of each of the three control labels are effective. -/
def CRec (x : ∀ a, Ctrl (b a)) : Prop :=
  ∀ i, WRec (fun a => (x a i).1) ∧ WRec (fun a => (x a i).2)

theorem CRec.add {x y : ∀ a, Ctrl (b a)} (hx : CRec x) (hy : CRec y) (hb : Primrec b) :
    CRec (fun a => x a + y a) :=
  fun i => ⟨(hx i).1.add (hy i).1 (nat_add.comp hb hb),
    (hx i).2.add (hy i).2 (nat_add.comp hb hb)⟩

variable (L : ∀ a, Fin 5 → RandomPair.Change (V (b a)))
    (ht : ∀ i, MapRec (fun a x => transposeChange (L a i) x))
    {x : ∀ a, Data (b a)} (hx : DRec x)

include ht hx

private theorem coefficients_rec (i : Fin 56) (r : Route) (j : Fin 3) :
    WRec (fun a => coefficients (L a) r ((x a).2 i) j) := by
  obtain ⟨u,v⟩ := hx.2.2 i
  rcases r with k|k
  · by_cases h : k = 0 <;> fin_cases j <;> simp [coefficients, h] <;> assumption
  · fin_cases j
    · exact v
    · exact (ht k).apply v
    · exact u

private theorem helper_rec (i : Fin 56) :
    CRec (fun a => helperLabel (L a) i ((x a).2 i)) := by
  intro j
  have h := coefficients_rec L ht hx i (helperIndex i).2 j
  cases hj : (helperIndex i).1 j
  · simpa [helperLabel, hj] using And.intro h (wzero (r := fun a => b a + b a))
  · simpa [helperLabel, hj] using And.intro (wzero (r := fun a => b a + b a)) h

omit ht hx in
theorem signs_rec (hb : Primrec b) (L : ∀ a, Fin 5 → RandomPair.Change (V (b a)))
    (ht : ∀ i, MapRec (fun a x => transposeChange (L a i) x))
    {x : ∀ a, Data (b a)} (hx : DRec x) :
    CRec (fun a => signs (L a) (x a).2) := by
  suffices h : ∀ s : Finset (Fin 56),
      CRec (fun a => ∑ i ∈ s, helperLabel (L a) i ((x a).2 i)) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ => ⟨wzero, wzero⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (helper_rec L ht hx i).add ih hb

end Noncomputability.Layout
end

/- Noncomputability.LayoutKernel -/
section
/-! # Counting the kernel of a graph block union

For each fixed choice of blocks, test support and evaluate the coupled
binary form on every supported label. Counting the labels annihilating
all these tests computes the kernel size without Gaussian elimination.
-/

namespace Noncomputability.Layout
open Graph Primrec RandomPair

variable {α : Type} [Primcodable α] {b : α → ℕ}

private theorem fixed_rec (P : Prop) [Decidable P] : PrimrecPred fun _ : α => P :=
  ⟨fun _ => inferInstance, const (decide P)⟩

private theorem zero_pair_rec {x : ∀ a, V (b a) × V (b a)}
    (hx : WRec (fun a => (x a).1) ∧ WRec (fun a => (x a).2)) :
    PrimrecPred fun a => x a = 0 :=
  ((hx.1.eq wzero).and (hx.2.eq wzero)).of_eq fun _ => by simp [Prod.ext_iff]

private theorem supported_rec (u : BlockChoice) {x : ∀ a, Data (b a)} (hx : DRec x) :
    PrimrecPred fun a => Supported u (x a) := by
  unfold Supported
  refine PrimrecPred.and (finite_all ?_) (PrimrecPred.and ?_ (finite_all ?_))
  · intro i
    exact imp_rec (fixed_rec (i.castSucc ∉ u.2)) (zero_pair_rec (hx.1 i))
  · exact imp_rec (fixed_rec (3 ∉ u.2)) (hx.2.1.eq wzero)
  · intro i
    exact imp_rec (fixed_rec (i ∉ u.1)) (zero_pair_rec (hx.2.2 i))

private theorem add_bit {x y : α → ZMod 2} (hx : Primrec fun a => (x a).val)
    (hy : Primrec fun a => (y a).val) : Primrec fun a => (x a + y a).val :=
  (nat_mod.comp (nat_add.comp hx hy) (const 2)).of_eq fun _ => (ZMod.val_add _ _).symm

private theorem sum_bits {ι : Type} [Fintype ι] {x : α → ι → ZMod 2}
    (hx : ∀ i, Primrec fun a => (x a i).val) :
    Primrec fun a => (∑ i, x a i).val := by
  classical
  suffices h : ∀ s : Finset ι, Primrec fun a => (∑ i ∈ s, x a i).val from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const (0 : ZMod 2).val
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_bit (hx i) ih

private theorem ctrl_rec {x y : ∀ a, Ctrl (b a)} (hb : Primrec b)
    (hx : CRec x) (hy : CRec y) : Primrec fun a => (ctrlForm (x a) (y a)).val := by
  have hr := nat_add.comp hb hb
  unfold ctrlForm
  exact sum_bits fun i =>
    add_bit ((hx i).2.dot (hy i).1 hr) ((hy i).2.dot (hx i).1 hr)

private theorem coupled_rec (hb : Primrec b)
    (L : ∀ a, Fin 5 → Change (V (b a))) (w : ∀ a, Fin 56 → Change (V (b a)))
    (ht : ∀ i, MapRec (fun a x => transposeChange (L a i) x))
    (hw : ∀ i, MapRec (fun a x => w a i x))
    {x y : ∀ a, Data (b a)} (hx : DRec x) (hy : DRec y) :
    Primrec fun a =>
      (coupled (signs (L a)) (Graph.swap (b a)) (w a) (x a) (y a)).val := by
  have hr := nat_add.comp hb hb
  have cx : CRec (fun a => (x a).1.1) := hx.1
  have cy : CRec (fun a => (y a).1.1) := hy.1
  unfold coupled
  refine add_bit (add_bit (add_bit (add_bit ?_ ?_) ?_) ?_) (sum_bits ?_)
  · exact ctrl_rec hb (cx.add (signs_rec hb L ht hx) hb) (cy.add (signs_rec hb L ht hy) hb)
  · exact hx.2.1.dot (cy 0).2 hr
  · exact hy.2.1.dot (cx 0).2 hr
  · exact ((swap_rec hb).apply hx.2.1).dot hy.2.1 hr
  · intro i
    obtain ⟨x₁,x₂⟩ := hx.2.2 i
    obtain ⟨y₁,y₂⟩ := hy.2.2 i
    exact add_bit (x₂.dot ((hw i).apply y₁) hr) (y₂.dot ((hw i).apply x₁) hr)

theorem kernel_count_rec (hb : Primrec b)
    (L : ∀ a, Fin 5 → Change (V (b a))) (w : ∀ a, Fin 56 → Change (V (b a)))
    (ht : ∀ i, MapRec (fun a x => transposeChange (L a i) x))
    (hw : ∀ i, MapRec (fun a x => w a i x)) (u : BlockChoice) :
    Primrec fun a =>
      Nat.card {x : Data (b a) // Kernel (signs (L a)) (Graph.swap (b a)) (w a) u x} := by
  apply data_count_rec hb
  intro β _ f hf x hx
  unfold Kernel
  refine (supported_rec u hx).and (data_all_rec (hb.comp hf) ?_)
  intro γ _ g hg y hy
  have h := hf.comp hg
  have hc := coupled_rec (hb.comp h) (fun a => L (f (g a))) (fun a => w (f (g a)))
    (fun i => (ht i).comp h) (fun i => (hw i).comp h) (hx.comp hg) hy
  refine imp_rec (supported_rec u hy) ?_
  exact (Primrec.eq.comp hc (const 0)).of_eq fun _ => ZMod.val_eq_zero _

end Noncomputability.Layout
end

/- Noncomputability.LayoutDual -/
section
/-! # Effective transpose and inverse in the binary dot product -/

namespace Noncomputability.Layout
open Graph Primrec Sharing

variable {α : Type} [Primcodable α]

/-- A primitive recursive equality test identifies the output word by
bounded search. The range condition excludes indices that wrap around. -/
theorem wrec_of_graph {r : α → ℕ} (hr : Primrec r) (x : ∀ a, Word (r a))
    (graph : ∀ (β : Type) [Primcodable β] (s : β → α), Primrec s →
      ∀ y : (z : β) → Word (r (s z)), WRec y → PrimrecPred fun z => x (s z) = y z) :
    WRec x := by
  have hn := Binary.pow_rec.comp (const 2) hr
  unfold WRec
  refine Primrec.of_graph ⟨_, hn, fun a => (Binary.wordEquiv _ (x a)).isLt.le⟩ ?_
  change PrimrecPred fun z : α × ℕ => (Binary.wordEquiv (r z.1) (x z.1)).val = z.2
  let y (z : α × ℕ) := (Binary.wordEquiv (r z.1)).symm (Fin.ofNat _ z.2)
  have hy : WRec y := by
    unfold WRec
    refine (nat_mod.comp snd (hn.comp fst)).of_eq fun _ => ?_
    simp only [y, Equiv.apply_symm_apply, Fin.val_ofNat]
  refine ((nat_lt.comp snd (hn.comp fst)).and (graph _ _ fst y hy)).of_eq fun z => ?_
  have eq : x z.1 = y z ↔ (Binary.wordEquiv _ (x z.1)).val = z.2 % 2^(r z.1) := by
    unfold y
    rw [← (Binary.wordEquiv _).injective.eq_iff, Equiv.apply_symm_apply,
      ← Fin.val_inj, Fin.val_ofNat]
  rw [eq]
  constructor
  · rintro ⟨h,e⟩
    exact e.trans (Nat.mod_eq_of_lt h)
  · intro e
    have h := e ▸ (Binary.wordEquiv _ (x z.1)).isLt
    exact ⟨h, e.trans (Nat.mod_eq_of_lt h).symm⟩

variable {b : α → ℕ}

/-- Pairing with all binary words determines the transpose image. -/
theorem transpose_rec (hb : Primrec b) (A : ∀ a, RandomPair.Change (V (b a)))
    (hA : MapRec (fun a x => A a x)) :
    MapRec (fun a x => transposeChange (A a) x) := by
  have hr := nat_add.comp hb hb
  intro β _ s hs u hu
  apply wrec_of_graph (hr.comp hs)
  intro γ _ t ht x hx
  have test : PrimrecPred fun z => ∀ y,
      Survival.dot (x z) y = Survival.dot (u (t z)) (A (s (t z)) y) := by
    apply word_all_rec (hr.comp (hs.comp ht))
    intro δ _ f hf y hy
    have hs' := hs.comp (ht.comp hf)
    have hr' := hr.comp hs'
    have ha := hA δ _ hs' y hy
    exact (Primrec.eq.comp ((hx.comp hf).dot hy hr')
      ((hu.comp (ht.comp hf)).dot ha hr')).of_eq fun _ => (ZMod.val_injective 2).eq_iff
  refine test.of_eq fun z => ⟨fun h => ?_, fun h y => ?_⟩
  · exact Graph.dot_ext fun y => (transpose_dot _ _ y).trans (h y).symm
  · rw [← h, transpose_dot]

theorem inverse_rec (hb : Primrec b) (A : ∀ a, RandomPair.Change (V (b a)))
    (hA : MapRec (fun a x => A a x)) :
    MapRec (fun a x => (A a).symm x) := by
  intro β _ s hs u hu
  apply wrec_of_graph ((nat_add.comp hb hb).comp hs)
  intro γ _ t ht x hx
  exact ((hu.comp ht).eq (hA γ _ (hs.comp ht) x hx)).of_eq fun z =>
    (A (s (t z))).symm_apply_eq.symm

theorem inverseTranspose_rec (hb : Primrec b) (A : ∀ a, RandomPair.Change (V (b a)))
    (hA : MapRec (fun a x => A a x)) :
    MapRec (fun a x => inverseTranspose (A a) x) :=
  transpose_rec hb (fun a => (A a).symm) (inverse_rec hb A hA)

end Noncomputability.Layout
end

/- Noncomputability.ExpansionArithmetic -/
section
/-! # Exponent available for the union over all pairs of dimensions -/
namespace Noncomputability.Expander

def margin (r : ℕ) : ℕ := 3*(r-1)/2

theorem room {r i j : ℕ} (h : Gap r i j) :
    margin r + (i*(r-i) + j*(i-j)) ≤ 4*(j*(r-i)) := by
  obtain ⟨hi,hir,hj,hij⟩ := h
  have hu : 7*i ≤ 10*j := by omega
  have hv : 10*(i-j) ≤ 3*(r-i) := by omega
  have hprod : r-1 ≤ i*(r-i) := by
    have hc : 1 ≤ r-i := by omega
    have eq : r = i+(r-i) := by omega
    nlinarith [Nat.sub_add_cancel (show 1 ≤ r by omega)]
  have hm : 2*margin r ≤ 3*(r-1) := by unfold margin; omega
  nlinarith only [hm, hprod, Nat.mul_le_mul_right (r-i) hu,
    Nat.mul_le_mul_left i hv, Nat.mul_le_mul_right (i-j) hj]

theorem budget (r : ℕ) (hr : 16 ≤ r) :
    (r+1)*(r+1)*16*4^4 < 2^margin r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hm : margin r + 1 ≤ margin (r+1) := by unfold margin; omega
    calc
      _ ≤ (r+1)*(r+1)*16*4^4 * 2 := by nlinarith
      _ < 2^margin r * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hm

end Noncomputability.Expander
end

/- Noncomputability.Frames -/
section
/-!
# Counting complete binary frames

For d ≥ 1, at least (1 + 2/2^d)/4 of all d-tuples are bases. Keeping the
extra term makes the bound inductive. All counts are natural numbers.
-/

namespace Noncomputability.Expander
open Finset

private def count (d : ℕ) := ∏ i : Fin d, (2^d - 2^i.val : ℕ)

private theorem count_succ (d : ℕ) : count (d+1) = (2*2^d - 1) * 2^d * count d := by
  unfold count
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', ← Nat.mul_sub, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, mul_assoc]

private theorem factor (a : ℕ) (ha : 2 ≤ a) :
    (2*a + 2)*a ≤ (2*a - 1)*(a + 2) := by
  rw [Nat.sub_mul, one_mul]
  apply Nat.le_sub_of_add_le
  nlinarith

private theorem count_bound (d : ℕ) (hd : 1 ≤ d) :
    (2^d + 2) * 2^(d*d) ≤ 2^d * (4 * count d) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [count, Fin.prod_univ_one]
  | succ d hd ih =>
    have ha : 2 ≤ (2:ℕ)^d := by
      simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) hd
    have step : (2:ℕ)^((d+1)*(d+1)) = 2^(d*d) * 2^d * 2^d * 2 := by
      rw [show (d+1)*(d+1) = d*d+d+d+1 by ring, pow_succ, pow_add, pow_add]
    rw [step, pow_succ', count_succ]
    calc
      _ = (2*2^d) * (((2*2^d + 2)*2^d) * 2^(d*d)) := by ring
      _ ≤ (2*2^d) * (((2*2^d - 1)*(2^d+2)) * 2^(d*d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (factor _ ha))
      _ = (2*2^d) * (2*2^d - 1) * ((2^d+2) * 2^(d*d)) := by ring
      _ ≤ (2*2^d) * (2*2^d - 1) * (2^d * (4 * count d)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- A uniform lower bound on the number of ordered binary bases. -/
theorem frames_lower (d : ℕ) :
    2^(d*d) ≤ 4 * Nat.card {s : Fin d → Fin d → ZMod 2 // LinearIndependent (ZMod 2) s} := by
  have hd : d ≤ Module.finrank (ZMod 2) (Fin d → ZMod 2) := by simp
  have eq : Nat.card {s : Fin d → Fin d → ZMod 2 // LinearIndependent (ZMod 2) s} = count d := by
    rw [card_linearIndependent hd]
    simp [count, ZMod.card]
  rw [eq]
  rcases d with _ | d
  · simp [count]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^(d+1) by positivity)
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ 2)).trans (count_bound _ (by omega))

/-- A binary automorphism is determined by the frame of its columns. -/
theorem invertibles_lower (d : ℕ) :
    2^(d*d) ≤ 4 * Nat.card ((Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) := by
  let e : Matrix.GeneralLinearGroup (Fin d) (ZMod 2) ≃*
      ((Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  rw [← Nat.card_congr e.toEquiv, Nat.card_congr (Matrix.equiv_GL_linearindependent d)]
  exact frames_lower d

end Noncomputability.Expander
end

/- Noncomputability.SubspaceCount -/
section
/-!
# Upper bounds on subspaces and nested pairs over the binary field

Sending a frame through fixed coordinates on a subspace remembers both
the frame and its ambient subspace. A second subspace contained in the
first can be counted in the same coordinates.
-/
noncomputable section
namespace Noncomputability.Expander

local notation "𝔽₂" => ZMod 2
open Module

private abbrev Planes (S : Type) [AddCommGroup S] [Module 𝔽₂ S] (i : ℕ) :=
  {U : Submodule 𝔽₂ S // finrank 𝔽₂ U = i}

private abbrev Frames (i : ℕ) :=
  {s : Fin i → Fin i → 𝔽₂ // LinearIndependent 𝔽₂ s}

section Coordinates
variable {S : Type} [AddCommGroup S] [Module 𝔽₂ S] [Finite S] {i : ℕ}

private def chart (U : Planes S i) : (Fin i → 𝔽₂) ≃ₗ[𝔽₂] U.val :=
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fintype_fun_eq_card, Fintype.card_fin, U.property])

private def incl (U : Planes S i) : (Fin i → 𝔽₂) →ₗ[𝔽₂] S :=
  U.val.subtype.comp (chart U).toLinearMap

private theorem incl_range (U : Planes S i) : LinearMap.range (incl U) = U.val := by
  rw [incl, LinearMap.range_comp, LinearEquiv.range, Submodule.map_subtype_top]

private theorem incl_rank (U : Planes S i) (P : Submodule 𝔽₂ (Fin i → 𝔽₂)) :
    finrank 𝔽₂ (P.map (incl U)) = finrank 𝔽₂ P := by
  rw [incl, Submodule.map_comp, Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq]

private def encode (q : Planes S i × Frames i) : Fin i → S :=
  (incl q.1) ∘ q.2.val

private theorem span_encode (q : Planes S i × Frames i) :
    Submodule.span 𝔽₂ (Set.range (encode q)) = q.1.val := by
  have full := q.2.property.span_eq_top_of_card_eq_finrank'
    (finrank_fintype_fun_eq_card 𝔽₂).symm
  rw [encode, Set.range_comp, ← Submodule.map_span, full, Submodule.map_top, incl_range]

private theorem encode_injective : Function.Injective (encode (S := S) (i := i)) := by
  rintro ⟨U,s⟩ ⟨V,t⟩ h
  have eq : U = V := Subtype.ext ((span_encode (U,s)).symm.trans
    ((congrArg (fun x => Submodule.span 𝔽₂ (Set.range x)) h).trans (span_encode (V,t))))
  subst V
  have inj : Function.Injective (incl U) := U.val.injective_subtype.comp (chart U).injective
  exact Prod.ext rfl (Subtype.ext (funext fun k => inj (congrFun h k)))

private theorem frame_count (S : Type) [AddCommGroup S] [Module 𝔽₂ S] [Finite S] (i : ℕ) :
    Nat.card (Planes S i) * Nat.card (Frames i) ≤ 2^(finrank 𝔽₂ S * i) := by
  have h := Nat.card_le_card_of_injective _ (encode_injective (S := S) (i := i))
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := 𝔽₂) (V := S),
    show Nat.card 𝔽₂ = 2 by rw [Nat.card_eq_fintype_card, ZMod.card], ← pow_mul] at h
  exact h

end Coordinates

/-- The number of i-dimensional binary subspaces is at most four
times the leading power of two in the Gaussian binomial coefficient. -/
theorem subspace_bound (S : Type) [AddCommGroup S] [Module 𝔽₂ S] [Finite S]
    (i : ℕ) (hi : i ≤ finrank 𝔽₂ S) :
    Nat.card {U : Submodule 𝔽₂ S // finrank 𝔽₂ U = i} ≤ 4 * 2^(i*(finrank 𝔽₂ S-i)) := by
  have hf := frames_lower i
  apply le_of_mul_le_mul_right _ (show 0 < (2 : ℕ)^(i*i) by exact Nat.pow_pos (by decide))
  calc
    _ ≤ Nat.card (Planes S i) * (4 * Nat.card (Frames i)) := Nat.mul_le_mul_left _ hf
    _ = 4 * (Nat.card (Planes S i) * Nat.card (Frames i)) := mul_left_comm _ _ _
    _ ≤ 4 * 2^(finrank 𝔽₂ S * i) := Nat.mul_le_mul_left _ (frame_count S i)
    _ = _ := by rw [mul_assoc, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hi, Nat.mul_comm i]

private abbrev Nested (S : Type) [AddCommGroup S] [Module 𝔽₂ S] (i j : ℕ) :=
  {p : Submodule 𝔽₂ S × Submodule 𝔽₂ S //
    finrank 𝔽₂ p.1 = i ∧ finrank 𝔽₂ p.2 = j ∧ p.2 ≤ p.1}

theorem subspaces_finite (S : Type) [AddCommGroup S] [Module 𝔽₂ S] [Finite S] :
    Finite (Submodule 𝔽₂ S) :=
  Finite.of_injective (fun P : Submodule 𝔽₂ S => (P : Set S)) SetLike.coe_injective

private theorem nested_count (S : Type) [AddCommGroup S] [Module 𝔽₂ S] [Finite S] (i j : ℕ) :
    Nat.card (Nested S i j) ≤ Nat.card (Planes S i) * Nat.card (Planes (Fin i → 𝔽₂) j) := by
  let F (x : Planes S i × Planes (Fin i → 𝔽₂) j) : Nested S i j :=
    ⟨(x.1.val, x.2.val.map (incl x.1)), x.1.property,
      (incl_rank x.1 _).trans x.2.property, LinearMap.map_le_range.trans_eq (incl_range x.1)⟩
  have onto : Function.Surjective F := by
    rintro ⟨⟨U,V⟩,hi,hj,h⟩
    let p : Planes S i := ⟨U,hi⟩
    have eq : (V.comap (incl p)).map (incl p) = V :=
      Submodule.map_comap_eq_of_le (h.trans_eq (incl_range p).symm)
    have rank : finrank 𝔽₂ (V.comap (incl p)) = j := by
      rw [← incl_rank p, eq]
      exact hj
    exact ⟨(p,⟨_,rank⟩), Subtype.ext (Prod.ext rfl eq)⟩
  letI := subspaces_finite S
  letI := subspaces_finite (Fin i → 𝔽₂)
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_surjective F onto

/-- Joint bound for a subspace of dimension i and a j-dimensional
subspace contained in it. Both dimensions may be zero. -/
theorem nested_bound (S : Type) [AddCommGroup S] [Module 𝔽₂ S] [Finite S] (i j : ℕ)
    (hi : i ≤ finrank 𝔽₂ S) (hj : j ≤ i) :
    Nat.card {p : Submodule 𝔽₂ S × Submodule 𝔽₂ S //
      finrank 𝔽₂ p.1 = i ∧ finrank 𝔽₂ p.2 = j ∧ p.2 ≤ p.1} ≤
      16 * 2^(i*(finrank 𝔽₂ S-i) + j*(i-j)) := by
  have dim : finrank 𝔽₂ (Fin i → 𝔽₂) = i := by simp
  have right := subspace_bound (Fin i → 𝔽₂) j (hj.trans_eq dim.symm)
  rw [dim] at right
  refine (nested_count S i j).trans ((Nat.mul_le_mul (subspace_bound S i hi) right).trans_eq ?_)
  rw [pow_add]
  ring

end Noncomputability.Expander
end
end

/- Noncomputability.MapCount -/
section
/-! # Counting binary linear maps sending one subspace into another

Restriction to V followed by projection modulo U is a surjective linear
map on the endomorphism space. Its kernel imposes exactly dim V · codim U
independent binary constraints, including when U and V are not nested.
-/
noncomputable section
namespace Noncomputability.Expander

open Module

section Constraint

variable {S : Type} [AddCommGroup S] [Module (ZMod 2) S]
  (U V : Submodule (ZMod 2) S)

private def constraint :
    (S →ₗ[ZMod 2] S) →ₗ[ZMod 2] (V →ₗ[ZMod 2] S ⧸ U) where
  toFun A := U.mkQ.comp (A.comp V.subtype)
  map_add' A B := by ext x; simp
  map_smul' c A := by ext x; simp

private theorem constraint_surjective : Function.Surjective (constraint U V) := by
  obtain ⟨lift,hl⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  obtain ⟨retract,hr⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  intro B
  refine ⟨lift.comp (B.comp retract), ?_⟩
  apply LinearMap.ext
  intro x
  have h : retract (V.subtype x) = x := LinearMap.congr_fun hr x
  change U.mkQ (lift (B (retract (V.subtype x)))) = B x
  rw [h]
  exact LinearMap.congr_fun hl (B x)

private theorem mem_constraint (A : S →ₗ[ZMod 2] S) :
    A ∈ (constraint U V).ker ↔ ∀ x ∈ V, A x ∈ U := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x hx
    exact (Submodule.Quotient.mk_eq_zero U (x := A x)).mp (LinearMap.congr_fun h ⟨x,hx⟩)
  · intro h
    exact LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero U (x := A x)).mpr (h x x.property)

end Constraint

theorem all_count (S : Type) [AddCommGroup S] [Module (ZMod 2) S] [Finite S] :
    Nat.card (S →ₗ[ZMod 2] S) = 2 ^ (finrank (ZMod 2) S * finrank (ZMod 2) S) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Module.finrank_linearMap]

/-- Exact count over all linear maps, before restricting to invertibles. -/
theorem map_count (S : Type) [AddCommGroup S] [Module (ZMod 2) S] [Finite S]
    (U V : Submodule (ZMod 2) S) :
    Nat.card {A : S →ₗ[ZMod 2] S // ∀ x ∈ V, A x ∈ U} *
        2 ^ (finrank (ZMod 2) V * (finrank (ZMod 2) S - finrank (ZMod 2) U)) =
      2 ^ (finrank (ZMod 2) S * finrank (ZMod 2) S) := by
  have e : {A : S →ₗ[ZMod 2] S // ∀ x ∈ V, A x ∈ U} ≃ (constraint U V).ker :=
    Equiv.subtypeEquivRight fun A => (mem_constraint U V A).symm
  have dim := (constraint U V).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (constraint_surjective U V), finrank_top,
    Module.finrank_linearMap, Module.finrank_linearMap] at dim
  have codim : finrank (ZMod 2) S - finrank (ZMod 2) U = finrank (ZMod 2) (S ⧸ U) := by
    rw [← U.finrank_quotient_add_finrank, Nat.add_sub_cancel]
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    ← pow_add, add_comm, codim, dim]

end Noncomputability.Expander
end
end

/- Noncomputability.BadCount -/
section
/-! # Counting failures of expansion at a fixed pair of dimensions

Record one witnessing pair of nested subspaces for each bad tuple. For a
fixed witness we upper-bound the four invertible choices by all linear maps
satisfying the same containment. No independence of the witnesses is needed.
-/
noncomputable section
namespace Noncomputability.Expander

open Module Finset
local notation "K" => ZMod 2

theorem bad_count (S : Type) [AddCommGroup S] [Module K S] [Finite S] (i j : ℕ) :
    Nat.card {w : Fin 4 → RandomPair.Change S // Bad i j w} *
        2 ^ (4 * (j * (finrank K S - i))) ≤
      Nat.card {p : Submodule K S × Submodule K S //
        finrank K p.1 = i ∧ finrank K p.2 = j ∧ p.2 ≤ p.1} *
        2 ^ (4 * (finrank K S * finrank K S)) := by
  classical
  let P := {p : Submodule K S × Submodule K S //
    finrank K p.1 = i ∧ finrank K p.2 = j ∧ p.2 ≤ p.1}
  let C (p : P) := {A : S →ₗ[K] S // ∀ x ∈ p.val.2, A x ∈ p.val.1}
  let W := {w : Fin 4 → RandomPair.Change S // Bad i j w}
  have witness (w : W) : ∃ p : P, ∀ k, ∀ x ∈ p.val.2, w.val k x ∈ p.val.1 := by
    obtain ⟨U,V,hU,hV,hsub,h⟩ := w.property
    exact ⟨⟨(U,V),hU,hV,hsub⟩,h⟩
  choose pair hp using witness
  let encode (w : W) : Σ p : P, Fin 4 → C p :=
    ⟨pair w, fun k => ⟨(w.val k).toLinearMap, hp w k⟩⟩
  have inj : Function.Injective encode := by
    intro w w' h
    apply Subtype.ext
    funext k
    apply LinearEquiv.ext
    intro x
    exact congrArg (fun z : Σ p : P, Fin 4 → C p => (z.2 k).val x) h
  have count (p : P) : Nat.card (Fin 4 → C p) * 2 ^ (4 * (j * (finrank K S - i))) =
      2 ^ (4 * (finrank K S * finrank K S)) := by
    have h := map_count S p.val.1 p.val.2
    rw [p.property.1, p.property.2.1] at h
    rw [Nat.card_fun, Nat.card_fin, Nat.mul_comm 4, Nat.mul_comm 4,
      pow_mul (2 : ℕ) _ 4, pow_mul (2 : ℕ) _ 4,
      ← mul_pow]
    exact congrArg (fun m : ℕ => m ^ 4) h
  letI : Finite (Submodule K S) := Finite.of_injective
    (fun U : Submodule K S => (U : Set S)) SetLike.coe_injective
  letI : Finite (S →ₗ[K] S) := Finite.of_injective
    (fun A : S →ₗ[K] S => (A : S → S)) (fun _ _ h => LinearMap.ext (congrFun h))
  letI : Fintype P := by unfold P; exact Fintype.ofFinite _
  letI : ∀ p : P, Finite (C p) := fun p => by unfold C; infer_instance
  refine (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective encode inj)).trans_eq ?_
  change _ = Nat.card P * _
  rw [Nat.card_sigma, sum_mul]
  simp only [count, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

end Noncomputability.Expander
end
end

/- Noncomputability.Expansion -/
section
/-!
# Four invertibles and the identity expand all binary subspaces

We count bad tuples among all linear maps, then compare with the number
of invertible tuples. This avoids conditioning each column of a random
matrix on the preceding columns. The estimate suffices for every r ≥ 16.
-/
noncomputable section
namespace Noncomputability.Expander
open RandomPair Module Finset

private abbrev Space (r : ℕ) := Fin r → ZMod 2
private abbrev Draw (r : ℕ) := Fin 4 → Change (Space r)
private abbrev Dims (r : ℕ) := Fin (r+1) × Fin (r+1)

private theorem bound (r i j : ℕ) (gap : Gap r i j) :
    Nat.card {w : Draw r // Bad i j w} * 2^margin r ≤ 16 * 2^(4*(r*r)) := by
  have hr : finrank (ZMod 2) (Space r) = r := by simp [Space]
  have sub := nested_bound (Space r) i j (gap.2.1.le.trans_eq hr.symm) gap.2.2.1
  have maps := bad_count (Space r) i j
  rw [hr] at sub maps
  let E := i*(r-i)+j*(i-j)
  apply le_of_mul_le_mul_right _ (show 0 < 2^E by positivity)
  rw [mul_assoc, ← pow_add]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (room gap))).trans ?_
  exact maps.trans ((Nat.mul_le_mul_right _ sub).trans_eq (by unfold E; ring))

private theorem avoids (r : ℕ) (hr : 16 ≤ r) :
    ∃ w : Draw r, ∀ i j, Gap r i j → ¬Bad i j w := by
  classical
  letI : Finite (Change (Space r)) := Finite.of_injective
    (fun w : Change (Space r) => (w : Space r → Space r))
    (fun _ _ h => LinearEquiv.ext (congrFun h))
  let F (a : Dims r) := {w : Draw r // Gap r a.1.val a.2.val ∧ Bad a.1.val a.2.val w}
  have each (a : Dims r) : Nat.card (F a) * 2^margin r ≤ 16 * 2^(4*(r*r)) := by
    by_cases h : Gap r a.1.val a.2.val
    · simpa only [F,h,true_and] using bound r _ _ h
    · letI : IsEmpty (F a) := ⟨fun z => h z.property.1⟩
      simp
  by_contra! bad
  choose i j hg hb using bad
  have inj : Nat.card (Draw r) ≤ Nat.card (Σ a, F a) := by
    let f : Draw r → Σ a, F a := fun w =>
      let a : Dims r := (⟨i w,(hg w).2.1.trans (Nat.lt_succ_self _)⟩,
        ⟨j w, (hg w).2.2.1.trans_lt ((hg w).2.1.trans (Nat.lt_succ_self _))⟩)
      ⟨a,w,hg w,hb w⟩
    exact Nat.card_le_card_of_injective f
      (fun _ _ h => congrArg (fun z : Σ a, F a => z.2.val) h)
  have upper : Nat.card (Draw r) * 2^margin r ≤
      (r+1)*(r+1)*16 * 2^(4*(r*r)) := by
    refine (Nat.mul_le_mul_right _ inj).trans ?_
    rw [Nat.card_sigma, sum_mul]
    refine (sum_le_sum (s := univ) (fun a _ => each a)).trans_eq ?_
    rw [sum_const, card_univ, smul_eq_mul]
    simp [Dims, mul_assoc]
  have lower : 2^(4*(r*r)) ≤ 4^4 * Nat.card (Draw r) := by
    rw [show 4*(r*r) = (r*r)*4 by omega, pow_mul, Nat.card_fun, Nat.card_fin, ← mul_pow]
    exact Nat.pow_le_pow_left (invertibles_lower r) _
  have pos : 0 < Nat.card (Draw r) := by
    exact Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at lower;exact (by positivity : 0 < (2:ℕ)^(4*(r*r))).not_ge lower
  have tooSmall := (Nat.mul_lt_mul_of_pos_right (budget r hr) pos)
  apply tooSmall.not_ge
  rw [mul_comm (2^margin r), mul_assoc ((r+1)*(r+1)*16)]
  exact upper.trans (Nat.mul_le_mul_left _ lower)

theorem exists_expander (r : ℕ) (hr : 16 ≤ r) :
    ∃ L : Fin 5 → Change (Fin r → ZMod 2), L 0 = LinearEquiv.refl _ _ ∧ Expands L := by
  obtain ⟨w,hw⟩ := avoids r hr
  let L : Fin 5 → Change (Space r) := Fin.cons (LinearEquiv.refl _ _) w
  refine ⟨L,rfl,?_⟩
  intro U
  let W := ⨅ k, U.comap (L k).toLinearMap
  have sub : W ≤ U := by
    intro x hx
    exact (iInf_le (fun k => U.comap (L k).toLinearMap) 0) hx
  let i := finrank (ZMod 2) U
  let j := finrank (ZMod 2) W
  have le : j ≤ i := Submodule.finrank_mono sub
  have eq : finrank (ZMod 2) (Space r) = r := by simp [Space]
  change 3*min i (finrank (ZMod 2) (Space r)-i) ≤ 10*(i-j)
  rw [eq]
  by_contra! h
  refine hw i j ⟨by omega,by omega,le,h⟩ ⟨U,W,rfl,rfl,sub,?_⟩
  intro k x hx
  have ha : L k.succ x ∈ U := (iInf_le (fun t => U.comap (L t).toLinearMap) k.succ) hx
  simpa [L] using ha

end Noncomputability.Expander
end
end

/- Noncomputability.GraphTests -/
section
/-! # Testing commutation one selected register at a time

The unknown helper maps occur only in their own paired equations.
The mixed terms in the core equations depend on the helper coordinates
through G alone.
-/
noncomputable section
namespace Noncomputability.Graph
open RandomPair Survival Finset

variable {b : ℕ} {G : Help b →+ Ctrl b} {J : Change (V b)}
  {w : Fin 56 → Change (V b)} {u : BlockChoice} {x : Data b}

private theorem ctrl_single (c : Ctrl b) (i : Fin 3) (z : V b × V b) :
    ctrlForm c (Pi.single i z) = pair (c i) z := by
  rw [ctrlForm,sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj]
  simp [pair,dot]

private theorem ctrl_test (hx : Kernel G J w u x) (i : Fin 3) (hi : i.castSucc ∈ u.2)
    (t s : V b) :
    pair (x.1.1 i + G x.2 i) (t,s) + dot x.1.2 ((Pi.single i (t,s) : Ctrl b) 0).2 = 0 := by
  have a : Supported u ((Pi.single i (t,s),0),0) := by
    refine ⟨fun j hj => Pi.single_eq_of_ne (fun h : j = i => hj (h.symm ▸ hi)) _,
      fun _ => rfl,fun _ _ => rfl⟩
  have h := hx.2 _ a
  simp only [coupled,map_zero,add_zero,ctrl_single,Pi.add_apply] at h
  simpa [pair,dot] using h

private theorem ctrl_equation (hx : Kernel G J w u x) (i : Fin 3) (hi : i.castSucc ∈ u.2) :
    ((x.1.1 i).2,(x.1.1 i).1 + if i = 0 then x.1.2 else 0) = -(G x.2 i).swap := by
  apply Prod.ext
  · change (x.1.1 i).2 = -(G x.2 i).2
    apply eq_neg_of_add_eq_zero_left
    apply dot_ext
    intro t
    have h := ctrl_test hx i hi t 0
    simpa [pair, Pi.single_apply, apply_ite Prod.snd, dot] using h
  · change (x.1.1 i).1 + _ = -(G x.2 i).1
    apply eq_neg_of_add_eq_zero_left
    apply dot_ext
    intro t
    have h := ctrl_test hx i hi 0 t
    rw [add_right_comm, dot_add_left,dot_symm ((x.1.1 i).1 + _)]
    by_cases he : i = 0
    · subst i
      simpa [pair,dot] using h
    · simpa [pair,he,Ne.symm he,Pi.single_apply,dot] using h

private theorem payload_equation (hx : Kernel G J w u x) (ha : 3 ∈ u.2) :
    J x.1.2 + (x.1.1 0).2 = 0 := by
  apply dot_ext
  intro p
  have h := hx.2 ((0,p),0) ⟨fun _ _ => rfl,fun h => (h ha).elim,fun _ _ => rfl⟩
  rw [dot_add_left, add_comm, dot_symm (x.1.1 0).2]
  simpa [coupled,ctrlForm,pair,dot] using h

theorem core_equations (hx : Kernel G J w u x) :
    CoreEquations J u.2 ((fun i => -(G x.2 i).swap),0) x.1 :=
  ⟨fun i => ⟨ctrl_equation hx i,hx.1.1 i⟩,payload_equation hx,hx.1.2.1⟩

theorem helper_test (hx : Kernel G J w u x) (i : Fin 56) (hi : i ∈ u.1)
    (t s : V b) :
    dual b (x.2 i).2 (w i t) + dot (w i (x.2 i).1) s =
      - ctrlForm (x.1.1 + G x.2) (G (Pi.single i (t,s))) := by
  have a : Supported u ((0,0),Pi.single i (t,s)) :=
    ⟨fun _ _ => rfl,fun _ => rfl,
      fun j hj => Pi.single_eq_of_ne (fun h : j = i => hj (h.symm ▸ hi)) _⟩
  have h := hx.2 _ a
  rw [coupled, sum_eq_single_of_mem i (mem_univ _)] at h
  · rw [dual_apply, dot_symm (w i (x.2 i).1)]
    apply eq_neg_of_add_eq_zero_right
    simpa [pair,dot] using h
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj, pair,dot]

end Noncomputability.Graph
end
end

/- Noncomputability.SmallRadical -/
section
/-!
# Independent choices for all block unions

Freeze the input before counting the choices. The target may couple all
input coordinates, but the choices that achieve it form a product set.
Summing over inputs and then over unions gives a single good choice.
-/

namespace Noncomputability.SmallRadical
noncomputable section
open Finset

variable {I A B M : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Zero A] [DecidableEq B] [Fintype M] [Nonempty M]
  (F : I → M → A → B)

section Single
variable (active : Finset I) (target : I → (I → A) → B)

/-- Exact membership probability summed over all possible inputs. -/
theorem expected_eq :
    expected F active target = ∑ x : I → A, ∏ i,
      if i ∈ active then pointProb (F i) (x i) (target i x) else
        if x i = 0 then 1 else 0 := by
  let good (x : I → A) (i : I) := univ.filter fun m : M =>
    (i ∈ active → F i m (x i) = target i x) ∧ (i ∉ active → x i = 0)
  have joint (x : I → A) :
      (univ.filter fun w => x ∈ solutions F active target w) = Fintype.piFinset (good x) := by
    ext w
    simp [solutions, good]
  have count (w : I → M) : ((solutions F active target w).card : ℝ) =
      ∑ x, if x ∈ solutions F active target w then (1:ℝ) else 0 := by simp
  unfold expected
  simp_rw [count]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_boole, joint, Fintype.card_piFinset, Nat.cast_prod, Fintype.card_pi,
    Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ active
  · simp [hi, good, pointProb]
  · by_cases hz : x i = 0 <;> simp [good, hi, hz, Fintype.card_ne_zero]

variable (c : I → A → ℝ)
  (hp : ∀ i x y, pointProb (F i) x y ≤ c i x)

include hp

/-- Input-dependent bounds multiply on the active coordinates only. -/
theorem expected_le_product :
    expected F active target ≤ ∏ i ∈ active, ∑ z, c i z := by
  let C (i : I) (z : A) : ℝ :=
    if i ∈ active then c i z else if z = 0 then 1 else 0
  rw [expected_eq]
  calc
    _ ≤ ∑ x : I → A, ∏ i, C i (x i) := by
      apply sum_le_sum
      intro x _
      apply prod_le_prod
      · intro i _
        unfold pointProb
        split
        · positivity
        · split <;> simp
      · intro i _
        unfold C
        split
        · exact hp _ _ _
        · exact le_rfl
    _ = ∏ i ∈ active, ∑ z, c i z := by
      have total (i : I) : ∑ z, C i z = if i ∈ active then ∑ z, c i z else 1 := by
        by_cases h : i ∈ active <;> simp [C, h]
      rw [← Fintype.prod_sum C]
      simp_rw [total]
      rw [← prod_filter]
      simp

theorem expected_le (hc : ∀ i, ∑ x, c i x ≤ 6) :
    expected F active target ≤ 6 ^ active.card := by
  obtain ⟨m⟩ := ‹Nonempty M›
  refine (expected_le_product F active target c hp).trans ?_
  rw [← prod_const]
  apply prod_le_prod _ (fun i _ => hc i)
  intro i _
  refine sum_nonneg fun x _ => le_trans ?_ (hp i x (F i m x))
  unfold pointProb
  positivity

end Single

section Simultaneous

variable {U : Type} [Fintype U] (active : U → Finset I)
  (target : U → I → (I → A) → B) (c : I → A → ℝ)
  (hp : ∀ i x y, pointProb (F i) x y ≤ c i x) (hc : ∀ i, ∑ x, c i x ≤ 6)

include hp hc

/-- One draw controls the sum of the solution counts over every union.
There is no independence requirement between different unions. -/
theorem exists_total_le :
    ∃ w, (∑ u, (solutions F (active u) (target u) w).card) ≤ ∑ u, 6^(active u).card := by
  let K : ℕ := ∑ u, 6^(active u).card
  let n (w : I → M) := ∑ u, (solutions F (active u) (target u) w).card
  have hav : (∑ w, (n w : ℝ)) / Fintype.card (I → M) ≤ (K : ℝ) := by
    simp only [n, K, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
    rw [sum_comm, sum_div]
    exact sum_le_sum fun u _ => expected_le F (active u) (target u) c hp hc
  have hsum : (∑ w, (n w : ℝ)) ≤ ∑ _ : I → M, (K : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hav
  obtain ⟨w, _, hw⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨w, Nat.cast_le.mp hw⟩

/-- All unions of the 60 blocks allow the same 56 helper maps. -/
theorem exists_common (hI : Fintype.card I ≤ 56) (hU : Fintype.card U ≤ 2^60) :
    ∃ w, ∀ u, (solutions F (active u) (target u) w).card < 2^240 := by
  obtain ⟨w, hw⟩ := exists_total_le F active target c hp hc
  refine ⟨w, fun u => ?_⟩
  calc
    _ ≤ ∑ v, (solutions F (active v) (target v) w).card :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ u)
    _ ≤ ∑ v, 6^(active v).card := hw
    _ ≤ ∑ _ : U, 6^56 := sum_le_sum fun v _ =>
      Nat.pow_le_pow_right (by decide) ((card_le_univ _).trans hI)
    _ = Fintype.card U * 6^56 := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ 2^60 * 6^56 := Nat.mul_le_mul_right _ hU
    _ < 2^240 := by norm_num

end Simultaneous
end
end Noncomputability.SmallRadical
end


