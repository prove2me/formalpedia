-- Prove2me | Definitions.hex_30.hex_c5.Def_NCEntropy38
-- name    : NCEntropy38
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:21:23.616393+00:00
-- url     : https://prove2.me/theorems/30c56f62-1a77-5ee0-9192-e920835f2c43
-- title:
--   Bell output matrices for an arbitrary finite matching
-- statement:
--   Tensor products of the local sector projectors separate the visible payload labels from auxiliary words and spectator systems. Isometric reindexing and resampling independent uniform labels preserve the required blocks of the output matrix. The resulting Bell calculation applies to any finite pairing of the two arrays, including pairings across channel uses.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.TensorDiagonal, Noncomputability.TensorBranch, Noncomputability.GeneratedBlock, Noncomputability.PortObservation.

import Definitions.hex_30.hex_88.Def_NCEntropy37

/- Noncomputability.TensorDiagonal -/
section
/-! # Products of diagonal entries with an arbitrary residual register -/

namespace Noncomputability.Sampling.Pivot
open Sharing Survival ReferencePurity Finset

/-- The component factors may depend on all residual coordinates.
Only their product has to describe a state. -/
theorem tensor_diagonal {b n : ℕ} {Y Z B : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] [Fintype B] [DecidableEq B]
    (π : Equiv.Perm (Fin n)) (f : Fin n → Word b → Y) (g : Fin n → Word b → Z)
    (D : Rows b n → QIT.State B) (d : Fin n → Word b → B → B → ℂ)
    (prod : ∀ x i j, (D x).matrix i j = ∏ t, d t (x t) i j)
    (ρ : QIT.State (((Fin n → Y) × (Fin n → Z)) × B))
    (tensor : ∀ (i : (Fin n → Y) × (Fin n → Z)) (u v : B),
      ρ.matrix (i,u) (i,v) = ∏ t, ∑ x, if (f t x, g (π t) x) = (i.1 t,i.2 (π t)) then
        (Fintype.card (Word b) : ℝ)⁻¹ • d t x u v else 0)
    (i : (Fin n → Y) × (Fin n → Z)) :
    ReferencePurity.block ρ.matrix i i =
      ∑ x : Rows b n, if ((fun t => f t (x t)), (fun t => g t (x (π.symm t)))) = i then
        (Fintype.card (Rows b n) : ℝ)⁻¹ • (D x).matrix else 0 := by
  have weight : (∏ _ : Fin n, (Fintype.card (Word b) : ℝ)⁻¹) =
      (Fintype.card (Rows b n) : ℝ)⁻¹ := by
    simp only [Rows, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]
  ext u v : 1
  change ρ.matrix (i,u) (i,v) = _
  let term (t : Fin n) (x : Word b) :=
    if (f t x, g (π t) x) = (i.1 t,i.2 (π t)) then
      (Fintype.card (Word b) : ℝ)⁻¹ • d t x u v else 0
  rw [tensor, Matrix.sum_apply, Fintype.prod_sum term]
  refine sum_congr rfl fun x _ => ?_
  have agree : ((fun t => f t (x t)), (fun t => g t (x (π.symm t)))) = i ↔
      ∀ t, (f t (x t), g (π t) (x t)) = (i.1 t,i.2 (π t)) := by
    constructor
    · intro h t
      refine Prod.ext (congrFun (congrArg Prod.fst h) t) ?_
      simpa using congrFun (congrArg Prod.snd h) (π t)
    · intro h
      refine Prod.ext (funext fun t => congrArg Prod.fst (h t)) (funext fun t => ?_)
      simpa using congrArg Prod.snd (h (π.symm t))
  by_cases hx : ((fun t => f t (x t)), (fun t => g t (x (π.symm t)))) = i
  · have all := agree.mp hx
    simp only [term, if_pos (all _), if_pos hx, Matrix.smul_apply, Complex.real_smul,
      prod_mul_distrib, prod]
    rw [← Complex.ofReal_prod, weight]
  · obtain ⟨t,ht⟩ := not_forall.mp (mt agree.mpr hx)
    rw [if_neg hx, prod_eq_zero (mem_univ t) (show term t (x t) = 0 from if_neg ht)]
    rfl

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.TensorBranch -/
section
/-! # Conditional report blocks for an arbitrary finite matching -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Pivot

open Sampling.Nomination

open Sampling.Pivot.BellDraw


variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))

variable {m k Δ : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1))

/-- The ordinary spectators are assembled only over activated
unswitched pairs. Summing over words commutes with the tensor product,
even when many words give the same report. -/
theorem before_comparison {Z : Type} [Fintype Z] [DecidableEq Z]
    (a : BellChoice b r.n) (c : Coins m k)
    (T : Fin r.n → Word b → QIT.State (Mask.PairRows (total b) 1)) (D : Residual b r.n)
    (state : ∀ j, PairResidual L w U V' Φ (Ψ (a.table.1 j)) χ (a.table.1 j)
      (BellDraw.mask a.draw j) (a.second (r.π j)) (BellDraw.report a.draw j)
      (decide (r.π j ∈ BellDraw.switches a.draw)) (T j))
    (prod : ∀ x y z, (D x).matrix y z = ∏ j, (T j (x j)).matrix (y j) (z j))
    (ω : QIT.State Z) (tensor : TensorBranch U V' Φ Ψ χ r a c ω) :
    r.BeforeComparison a c D ω := by
  obtain ⟨ρ,M,entries,iso,out⟩ := tensor
  let I := BellDraw.spectators r.π a.draw
  let C := BellDraw.Side r.π a.draw
  let B := BellMemory b r.n
  choose A localEntry using fun t => pair_entry U V' Φ (Ψ (a.table.1 t)) χ
    (BellDraw.mask a.draw t) (a.second (r.π t)) (BellDraw.report a.draw t)
    (decide (r.π t ∈ BellDraw.switches a.draw)) L w (a.table.1 t) (a.table.2 (r.π t))
    (T t) (state t)
  choose R marg mat using fun x : Rows b r.n =>
    side_product I (fun t => A t (x t)) (D x)
  refine ⟨ρ,R,M,marg,?_,iso,out⟩
  let d := fun (t : Fin r.n) (x : Word b) (u v : C × B) =>
    (if t ∈ I then (A t x).matrix (sideAt I u.1 t) (sideAt I v.1 t) else 1) *
      (T t x).matrix (u.2 t) (v.2 t)
  have hd (x : Rows b r.n) (u v : C × B) :
      (R x).matrix u v = ∏ t, d t (x t) u v := by
    rw [mat, prod]
    exact (prod_mul_distrib).symm
  let f := fun t => ⇑(readWord (BellDraw.report a.draw t) (a.table.1 t))
  let g := fun t => ⇑(readWord (BellDraw.secondWidth a.draw t) (a.table.2 t))
  have tensorLaw (z : PortReports b r.n) (u v : C × B) :
      ρ.matrix (z,u) (z,v) = ∏ t, ∑ x, if (f t x, g (r.π t) x) = (z.1 t,z.2 (r.π t)) then
        (Fintype.card (Word b) : ℝ)⁻¹ • d t x u v else 0 := by
    rw [entries]
    refine prod_congr rfl fun t _ => ?_
    rw [localEntry]
    simp only [d, f, g, BellDraw.secondWidth, initialSecond, decide_eq_true_eq,
      decide_eq_false_iff_not, I, BellDraw.spectators, mem_filter, mem_univ, true_and]
  exact tensor_diagonal r.π f g R d hd ρ tensorLaw


end Noncomputability.Graph
end

/- Noncomputability.GeneratedBlock -/
section
/-! # The Bell block at every admissible scale of a generated plan -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Pivot

open Sampling.Nomination

open Sampling.Pivot.BellDraw

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
include actU actV

variable {m k Δ : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1))
    (store : StoresOutcome (sectorOperator L w V') Φ)
    (reportLaw : ∀ h t, ReportsLabel (payloadProjector L w) (readWord (some t) h) (Ψ h t))
    (pure : χ.vonNeumann = 0)
include store reportLaw pure


/-- The comparison budgets, supported flags and conditional coin laws
are consequences of the generated plan and the single scale constraint. -/
theorem generated_extension_block {Ω Z : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype Z] [DecidableEq Z]
    (E : QIT.Ensemble Ω Z)
    (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (h : OfferGraph r.n Δ) (used : r.Uses h)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (drawLaw : law (fun i => (E.probs i : ℝ)) (fun i => ((a i).coarse, c i)) =
      fun z => experimentMass up act sw r.markRate (h.rate (p^5)) (fun j i => h.rate (p^5) i j)
        z.1 * coinMass r.V r.γ z.2)
    (u : ℝ) (value : bits (fun i => (E.probs i : ℝ)) + BellPlan.preliminaryTotal p b r.n = (m+1:ℝ) * u)
    (T : Ω → Fin r.n → Word b → QIT.State (Mask.PairRows (total b) 1))
    (D : Ω → Residual b r.n)
    (state : ∀ i j, PairResidual L w U V' Φ (Ψ ((a i).table.1 j)) χ ((a i).table.1 j)
      (BellDraw.mask (a i).draw j) ((a i).second (r.π j)) (BellDraw.report (a i).draw j)
      (decide (r.π j ∈ BellDraw.switches (a i).draw)) (T i j))
    (prod : ∀ i x y z, (D i x).matrix y z = ∏ j, (T i j (x j)).matrix (y j) (z j))
    (output : ∀ i, WordExtension (E.states i) (BellDraw.Aux r.π (a i).draw)
      (BellDraw.Side r.π (a i).draw) (r.record (a i).flag (a i).table)
      (r.live (a i).flag (c i)) (D i)) :
    Nonempty (BellBlock m k Δ b p u F E.cqState.vonNeumann) := by
  letI := r.fd
  obtain ⟨_, _, ⟨A, _, test, _⟩, product, bias⟩ := used
  have ht : ∀ i, r.markRate i ∈ Set.Icc (0:ℝ) 1 :=
    OfferGraph.mark_range (fun i => (r.e.symm i).2)
  obtain ⟨left, right⟩ := h.feasible p r.markRate hp adm ht
  refine sampled_extension_block L w U V' actU actV r Φ Ψ χ store reportLaw pure
    E a c up act sw r.markRate (h.rate (p^5)) (fun j i => h.rate (p^5) i j)
    left right hu ha hs ?_ ?_ product bias drawLaw u value T D state prod output
    (OfferGraph.small p hp adm)
  · intro i
    rw [test]
    rfl
  · intro j
    rw [test]
    rfl

end Noncomputability.Graph
end

/- Noncomputability.PortObservation -/
section
/-! # Recovering the auxiliary labels from the retained payloads -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

open PortRule

private theorem no_report (a : BellChoice b n) (i : Fin n)
    (hi : .inr () ∈ BellDraw.mask a.draw i) : BellDraw.report a.draw i = none := by
  by_contra h
  rw [BellDraw.eligible a.draw i h] at hi
  exact (notMem_empty _) hi

theorem PortRule.export_injective (I : Masks n) (s : Rows b n) :
    Function.Injective (exportLabel I s) := by
  have inj : Function.Injective (splitRecord (b := b) I) := by
    intro z w he
    simp only [splitRecord, Prod.mk.injEq] at he
    refine Prod.ext he.1.1 (Prod.ext (funext fun i => ?_) he.1.2.2)
    have hh := congrFun he.1.2.1 i
    rw [Prod.mk.injEq] at hh
    refine Prod.ext ?_ hh.2
    by_cases hi : i ∈ I
    · simpa [pickRows, tuple, full] using congrFun he.2 (I.equivFin ⟨i,hi⟩)
    · simpa [hi] using hh.1
  exact fun _ _ h => (shiftOutPerm s).injective (inj h)

theorem BellChoice.passive_input (a : BellChoice b n) (π : Equiv.Perm (Fin n))
    (x : Rows b n) :
    shiftIn (a.passive x) (a.observed π x) = a.initial π x := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : .inr () ∈ BellDraw.mask a.draw i
  · simp [shiftIn, passive, observed, initial, copyReports, reports, message, draws,
      BellDraw.firstWidth, initialFirst, hi, no_report a i hi]
  · simp [shiftIn, passive, observed, initial, copyReports, reports, message, draws,
      BellDraw.firstWidth, initialFirst, hi]
    exact ⟨rfl,rfl⟩

theorem BellChoice.observed_constant (a : BellChoice b n) (π : Equiv.Perm (Fin n))
    (x y : Rows b n) (same : ∀ i, i ∉ BellDraw.isolated π a.draw → x i = y i) :
    a.observed π x = a.observed π y := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · by_cases hi : i ∈ BellDraw.isolated π a.draw
    · simp [observed, copyReports, reports, message, draws, no_report a i (mem_filter.mp hi).2.2]
    · simp [observed, copyReports, reports, message, same i hi]
  · by_cases hi : π.symm j ∈ BellDraw.isolated π a.draw
    · have hj : j ∉ BellDraw.switches a.draw := by simpa using (mem_filter.mp hi).2.1
      simp [observed, copyReports, reports, message, draws, BellDraw.secondWidth, initialSecond, hj]
    · simp [observed, copyReports, reports, message, same (π.symm j) hi]

theorem BellPlan.complete_record (r : BellPlan m k Δ b p F)
    (a : BellChoice b r.n) (c : Coins m k) (x : Rows b r.n) :
    let d := r.rule a.flag c
    d.finish (a.initial r.π x) = r.record a.flag a.table x ∧
    d.active (full (a.initial r.π x)) = r.live a.flag c x := by
  intro d
  have arr : d.edges = r.T.arrows a.flag := by
    ext e
    exact mem_filter.trans (r.ordinary.rule a.flag e).symm
  have h := d.on_arrays (BellDraw.firstWidth a.draw) (BellDraw.secondWidth a.draw)
    (BellDraw.dropFirst a.draw a.markX a.keepX) (BellDraw.dropSecond a.draw a.markY a.keepY)
    (BellDraw.first_width a.draw a.markX a.markY a.keepX a.keepY a.offerX a.offerY)
    (BellDraw.second_width a.draw a.markX a.markY a.keepX a.keepY a.offerX a.offerY)
    a.table x (x ∘ r.π.symm)
  simp only [PortRule.first, PortRule.second] at h
  rw [arr] at h
  exact h

theorem BellPlan.raw_record (r : BellPlan m k Δ b p F)
    (a : BellChoice b r.n) (c : Coins m k) (x : Rows b r.n) :
    shiftOut (a.passive x) (r.physicalRecord a c x) = r.record a.flag a.table x ∧
    (r.rule a.flag c).active (full (a.observed r.π x)) = r.live a.flag c x := by
  have passive (i) (hi : a.passive x i ≠ 0) :
      (r.rule a.flag c).w.1 i = .inl (some true) := by
    apply BellDraw.retained_passive a.draw a.markX a.markY a.keepX a.keepY a.offerX a.offerY
    by_contra h
    exact hi (by simp [BellChoice.passive, h])
  have h := (r.rule a.flag c).passive_shift (a.passive x) passive (a.observed r.π x)
  rw [a.passive_input] at h
  have hh := r.complete_record a c x
  exact ⟨h.1.symm.trans hh.1, h.2.symm.trans hh.2⟩

theorem BellPlan.export_record (r : BellPlan m k Δ b p F)
    (a : BellChoice b r.n) (c : Coins m k) (x : Rows b r.n) :
    let I := BellDraw.isolated r.π a.draw
    exportLabel I (a.sector r.π x) (r.record a.flag a.table x) =
      (r.physicalRecord a c x, pickRows I x) := by
  intro I
  let z := r.physicalRecord a c x
  have zero (i) (hi : i ∈ I) : (z.2.1 i).1 = 0 := by
    have hr := no_report a i (mem_filter.mp hi).2.2
    simp only [z, physicalRecord, finish, keep]
    split
    · rfl
    · simp [BellChoice.observed, copyReports, reports, message, draws, hr]
  have word (i) : (z.2.1 i).1 + a.passive x i + a.sector r.π x i =
      if i ∈ I then x i else (z.2.1 i).1 := by
    by_cases hi : i ∈ I
    · obtain ⟨hs,hk⟩ := (mem_filter.mp hi).2
      simp [zero i hi, BellChoice.passive, BellChoice.sector, BellChoice.carries, hk, hs, hi]
    rw [if_neg hi]
    by_cases hk : .inr () ∈ BellDraw.mask a.draw i
    · have hs : r.π i ∈ BellDraw.switches a.draw := by
        by_contra hh
        exact hi (mem_filter.mpr ⟨mem_univ _, hh, hk⟩)
      simp [BellChoice.passive, BellChoice.sector, BellChoice.carries, hk, hs,
        add_assoc, word_add_self]
    · simp [BellChoice.passive, BellChoice.sector, BellChoice.carries, hk]
  rw [← (r.raw_record a c x).1]
  change splitRecord I (shiftOut _ (shiftOut _ z)) = (z, pickRows I x)
  refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => Prod.ext ?_ rfl) rfl))
    (funext fun j => ?_)
  · by_cases hi : i ∈ I
    · exact (if_pos hi).trans (zero i hi).symm
    · exact (if_neg hi).trans ((word i).trans (if_neg hi))
  · exact (word (I.equivFin.symm j).val).trans (if_pos (I.equivFin.symm j).property)

theorem BellPlan.isolated_constant (r : BellPlan m k Δ b p F)
    (a : BellChoice b r.n) (c : Coins m k) (x y : Rows b r.n)
    (same : ∀ i, i ∉ BellDraw.isolated r.π a.draw → x i = y i) :
    r.physicalRecord a c x = r.physicalRecord a c y ∧
    r.live a.flag c x = r.live a.flag c y := by
  have eq := a.observed_constant r.π x y same
  unfold physicalRecord
  rw [← (r.raw_record a c x).2, ← (r.raw_record a c y).2, eq]
  exact ⟨rfl, rfl⟩


end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ResampleRows -/
section
/-! # Uniform rows are unchanged by independent resampling -/

namespace Noncomputability.Sampling.Pivot
open Survival Finset

variable {n b : ℕ} (I : Masks n)

theorem fillRows_pickRows (x : Rows b n) : fillRows I x (pickRows I x) = x := by
  funext i
  by_cases hi : i ∈ I <;> simp [fillRows, pickRows, tuple, hi]

theorem pickRows_fillRows (x : Rows b n) (u : Rows b I.card) :
    pickRows I (fillRows I x u) = u := by
  funext j
  simp [pickRows, tuple, fillRows, (I.equivFin.symm j).property]

/-- Exchange the selected rows with a fresh tuple. The exchange is
an involution, so the joint uniform distribution is preserved. -/
theorem uniform_resample {V : Type} [AddCommGroup V] [Module ℝ V] (f : Rows b n → V) :
    (∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ • f x) =
      ∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ •
        (∑ u : Rows b I.card, (Fintype.card (Rows b I.card) : ℝ)⁻¹ • f (fillRows I x u)) := by
  let swap (z : Rows b n × Rows b I.card) := (fillRows I z.1 z.2, pickRows I z.1)
  have twice : Function.Involutive swap := by
    rintro ⟨x,u⟩
    refine Prod.ext ?_ (pickRows_fillRows I x u)
    change fillRows I (fillRows I x u) (pickRows I x) = x
    refine Eq.trans ?_ (fillRows_pickRows I x)
    funext i
    by_cases hi : i ∈ I <;> simp [fillRows, hi]
  let e : (Rows b n × Rows b I.card) ≃ (Rows b n × Rows b I.card) :=
    ⟨swap, swap, twice, twice⟩
  let F (z : Rows b n × Rows b I.card) :=
    (Fintype.card (Rows b n) : ℝ)⁻¹ • ((Fintype.card (Rows b I.card) : ℝ)⁻¹ • f z.1)
  have start : (∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ • f x) = ∑ z, F z := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [F]
    rw [← smul_sum, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul (Fintype.card (Rows b I.card) : ℝ), mul_inv_cancel₀ (by positivity), one_smul]
  rw [start, ← e.sum_comp F, Fintype.sum_prod_type]
  simp only [smul_sum]
  rfl

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.SectorWrite -/
section
/-! # Isometric relabelling controlled by orthogonal sectors -/

namespace Noncomputability.Sampling
open Finset
open scoped Matrix Kronecker ComplexOrder

/-- The sector of the residual state controls a single isometry. Each
sector may specify a different injection of the classical register. -/
theorem sector_write {Y Z B S : Type}
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (f : S → Y → Z) (inj : ∀ s, Function.Injective (f s))
    (P : S → QIT.CMatrix B) (adj : ∀ s, (P s)ᴴ = P s)
    (orth : ∀ s t, P s * P t = if s = t then P s else 0) (complete : ∑ s, P s = 1) :
    ∃ J : Matrix (Z × B) (Y × B) ℂ, Jᴴ * J = 1 ∧
      ∀ (s : S) (y : Y) (D : QIT.State B), P s * D.matrix = D.matrix →
        J * ((QIT.Classical.basisState y).prod D).matrix * Jᴴ =
          ((QIT.Classical.basisState (f s y)).prod D).matrix := by
  let E (s : S) : Matrix Z Y ℂ := fun z y => if f s y = z then 1 else 0
  have iso (s) : (E s)ᴴ * E s = 1 := by
    ext i j : 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [E, apply_ite star, star_one,
      star_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, Matrix.one_apply]
    simp [(inj s).eq_iff, eq_comm]
  have write (s y) :
      E s * (QIT.Classical.basisState y).matrix * (E s)ᴴ =
        (QIT.Classical.basisState (f s y)).matrix := by
    ext i j : 1
    rw [QIT.Classical.basisState_matrix, QIT.Classical.basisState_matrix, Matrix.mul_apply,
      sum_eq_single_of_mem y (mem_univ _)]
    · rw [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply, Matrix.single_apply]
      by_cases h : f s y = i <;> by_cases k : f s y = j <;> simp [E, h, k]
    · intro u _ hu
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hu, zero_mul]
  let J := ∑ s, E s ⊗ₖ P s
  refine ⟨J, ?_, ?_⟩
  · unfold J
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    calc
      _ = ∑ s, (1 : QIT.CMatrix Y) ⊗ₖ P s := by
        refine sum_congr rfl fun s _ => ?_
        rw [Matrix.conjTranspose_kronecker, adj, Matrix.mul_sum, sum_eq_single_of_mem s (mem_univ _)]
        · rw [← Matrix.mul_kronecker_mul, iso, orth, if_pos rfl]
        · intro t _ ht
          rw [← Matrix.mul_kronecker_mul, orth, if_neg (Ne.symm ht), Matrix.kronecker_zero]
      _ = (1 : QIT.CMatrix Y) ⊗ₖ (∑ s, P s) := by
        ext i j : 1
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_sum]
      _ = 1 := by rw [complete, Matrix.one_kronecker_one]
  · intro s y D support
    let X := (QIT.Classical.basisState y).prod D
    let M := E s ⊗ₖ (1 : QIT.CMatrix B)
    have left : J * X.matrix = M * X.matrix := by
      change J * ((QIT.Classical.basisState y).matrix ⊗ₖ D.matrix) =
        (E s ⊗ₖ (1 : QIT.CMatrix B)) * ((QIT.Classical.basisState y).matrix ⊗ₖ D.matrix)
      unfold J
      rw [Matrix.sum_mul, sum_eq_single_of_mem s (mem_univ _)]
      · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, support, Matrix.one_mul]
      · intro t _ ht
        have zero : P t * D.matrix = 0 := by
          rw [← support, ← Matrix.mul_assoc, orth, if_neg ht, Matrix.zero_mul]
        rw [← Matrix.mul_kronecker_mul, zero, Matrix.kronecker_zero]
    have right : X.matrix * Jᴴ = X.matrix * Mᴴ := by
      have herm : X.matrixᴴ = X.matrix := X.pos.isHermitian
      simpa only [Matrix.conjTranspose_mul, herm] using congrArg Matrix.conjTranspose left
    change J * X.matrix * Jᴴ = _
    rw [left, Matrix.mul_assoc, right, ← Matrix.mul_assoc]
    change (E s ⊗ₖ (1 : QIT.CMatrix B)) * ((QIT.Classical.basisState y).matrix ⊗ₖ D.matrix) *
      (E s ⊗ₖ (1 : QIT.CMatrix B))ᴴ = (QIT.Classical.basisState (f s y)).matrix ⊗ₖ D.matrix
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, write]

end Noncomputability.Sampling
end

/- Noncomputability.SectorMean -/
section
/-! # Isometric relabelling with fresh strings and weighted families -/

namespace Noncomputability.Sampling
open Finset
open scoped Matrix Kronecker

/-- The same sector isometry works for every fresh state. -/
theorem sector_write_fresh {Y Z B S : Type}
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (F : Type) [Fintype F] [DecidableEq F]
    (f : S → Y → Z) (inj : ∀ s, Function.Injective (f s))
    (P : S → QIT.CMatrix B) (adj : ∀ s, (P s)ᴴ = P s)
    (orth : ∀ s t, P s * P t = if s = t then P s else 0) (complete : ∑ s, P s = 1) :
    ∃ J : Matrix (F × Z × B) (F × Y × B) ℂ, Jᴴ * J = 1 ∧
      ∀ (s : S) (y : Y) (D : QIT.State B) (W : QIT.State F), P s * D.matrix = D.matrix →
        J * (W.prod ((QIT.Classical.basisState y).prod D)).matrix * Jᴴ =
          (W.prod ((QIT.Classical.basisState (f s y)).prod D)).matrix := by
  obtain ⟨K, iso, write⟩ := sector_write f inj P adj orth complete
  refine ⟨(1 : QIT.CMatrix F) ⊗ₖ K, ?_, ?_⟩
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, iso, Matrix.one_kronecker_one]
  · intro s y D W support
    change ((1 : QIT.CMatrix F) ⊗ₖ K) *
      (W.matrix ⊗ₖ ((QIT.Classical.basisState y).prod D).matrix) *
      ((1 : QIT.CMatrix F) ⊗ₖ K)ᴴ =
      W.matrix ⊗ₖ ((QIT.Classical.basisState (f s y)).prod D).matrix
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, write s y D support]

/-- A single isometry acts on the entire sum, including terms in
different sectors with different fresh states. -/
theorem sector_write_mean {Y Z B S : Type}
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (F : Type) [Fintype F] [DecidableEq F]
    (f : S → Y → Z) (inj : ∀ s, Function.Injective (f s))
    (P : S → QIT.CMatrix B) (adj : ∀ s, (P s)ᴴ = P s)
    (orth : ∀ s t, P s * P t = if s = t then P s else 0) (complete : ∑ s, P s = 1)
    {X : Type} [Fintype X] (q : X → ℝ) (s : X → S) (y : X → Y)
    (D : X → QIT.State B) (W : X → QIT.State F)
    (support : ∀ x, P (s x) * (D x).matrix = (D x).matrix) :
    ∃ J : Matrix (F × Z × B) (F × Y × B) ℂ, Jᴴ * J = 1 ∧
      J * (∑ x, q x • ((W x).prod ((QIT.Classical.basisState (y x)).prod (D x))).matrix) * Jᴴ =
        ∑ x, q x • ((W x).prod ((QIT.Classical.basisState (f (s x) (y x))).prod (D x))).matrix := by
  obtain ⟨J, iso, write⟩ := sector_write_fresh F f inj P adj orth complete
  refine ⟨J, iso, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, write (s x) (y x) (D x) (W x) (support x)]

end Noncomputability.Sampling
end

/- Noncomputability.AddLabelModel -/
section
/-! # Reordering auxiliary labels and spectators -/

namespace Noncomputability.Sampling

def addLabelEquiv (F Y B A : Type) : (F × Y × B) × A ≃ F × (Y × A) × B where
  toFun := fun ((w,y,b),a) => (w,(y,a),b)
  invFun := fun (w,(y,a),b) => ((w,y,b),a)
  left_inv := by rintro ⟨⟨w,y,b⟩,a⟩; rfl
  right_inv := by rintro ⟨w,⟨y,a⟩,b⟩; rfl

def spectatorEquiv (F Y C B : Type) : F × Y × C × B ≃ C × F × Y × B where
  toFun := fun (w,y,c,b) => (c,w,y,b)
  invFun := fun (c,w,y,b) => (w,y,c,b)
  left_inv := by rintro ⟨w,y,c,b⟩; rfl
  right_inv := by rintro ⟨c,w,y,b⟩; rfl

end Noncomputability.Sampling
end

/- Noncomputability.AddLabel -/
section
/-! # Adjoining an independent uniform label and tracing out a spectator -/

namespace Noncomputability.Sampling
open Finset
open scoped Kronecker

private theorem prod_entry {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : QIT.State A) (σ : QIT.State B) (i j : A) (u v : B) :
    (ρ.prod σ).matrix (i,u) (j,v) = ρ.matrix i j * σ.matrix u v := rfl

theorem add_label_matrix {F Y B A X : Type}
    [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype X]
    (ρ : QIT.State (F × Y × B)) (p : X → ℝ) (W : X → QIT.State F) (y : X → Y)
    (D : X → QIT.State B)
    (hρ : ρ.matrix = ∑ x, p x • ((W x).prod ((QIT.Classical.basisState (y x)).prod (D x))).matrix) :
    ((ρ.prod (QIT.State.maximallyMixed A)).reindex (addLabelEquiv F Y B A)).matrix =
      ∑ x, p x • ∑ u : A, (Fintype.card A : ℝ)⁻¹ •
        ((W x).prod ((QIT.Classical.basisState (y x,u)).prod (D x))).matrix := by
  ext ⟨i,⟨z,a⟩,u⟩ ⟨j,⟨t,c⟩,v⟩ : 1
  change ρ.matrix (i,z,u) (j,t,v) * (QIT.State.maximallyMixed A).matrix a c = _
  rw [hρ, Matrix.sum_apply, sum_mul, Matrix.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply,
    sum_eq_single_of_mem a (mem_univ _)]
  · by_cases h : a = c
    · subst c
      simp only [prod_entry, QIT.Classical.basisState_matrix, Matrix.single_apply, Prod.mk.injEq,
        and_true, QIT.State.maximallyMixed_matrix, Matrix.smul_apply, Matrix.one_apply_eq,
        Complex.real_smul, smul_eq_mul]
      ring
    · simp [prod_entry, QIT.Classical.basisState_matrix, Matrix.single_apply, h]
  · intro w _ hw
    simp [prod_entry, QIT.Classical.basisState_matrix, hw]

theorem spectator_matrix {F Y C B X : Type}
    [Fintype F] [DecidableEq F] [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C]
    [Fintype B] [DecidableEq B] [Fintype X]
    (τ : QIT.State (F × Y × C × B)) (p : X → ℝ) (W : X → QIT.State F) (y : X → Y)
    (R : X → QIT.State (C × B))
    (hτ : τ.matrix = ∑ x, p x • ((W x).prod ((QIT.Classical.basisState (y x)).prod (R x))).matrix) :
    (τ.reindex (spectatorEquiv F Y C B)).marginalB.matrix =
      ∑ x, p x • ((W x).prod ((QIT.Classical.basisState (y x)).prod (R x).marginalB)).matrix := by
  ext ⟨i,z,u⟩ ⟨j,t,v⟩ : 1
  change (∑ c, τ.matrix (i,z,c,u) (j,t,c,v)) = _
  simp only [hτ, Matrix.sum_apply, Matrix.smul_apply, prod_entry,
    QIT.State.marginalB_matrix, QIT.partialTraceA]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_sum, smul_sum]

end Noncomputability.Sampling
end

/- Noncomputability.AuxIsometry -/
section
/-! # Auxiliary registers under an isometric embedding and reindexing -/

namespace Noncomputability.Sampling.Pivot
open Finset
open scoped Matrix Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

private theorem relabel {I J I' J' : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype I'] [DecidableEq I'] [Fintype J']
    (M : Matrix J I ℂ) (D : QIT.State I) (e : J' ≃ J) (f : I ≃ I') :
    M.submatrix e f.symm * (D.reindex f).matrix * (M.submatrix e f.symm)ᴴ =
      (M * D.matrix * Mᴴ).submatrix e e := by
  rw [QIT.State.reindex_matrix, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- Use the right summand of the common space as the image of both
isometries. Reindexing the product merely permutes the columns. -/
theorem adds_of_isometry {Z X A Y : Type} [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Y] [DecidableEq Y]
    (ρ : QIT.State Z) (τ : QIT.State X) (e : Z × A ≃ Y) (J : Matrix Y X ℂ)
    (iso : Jᴴ * J = 1)
    (eq : J * τ.matrix * Jᴴ = ((ρ.prod (QIT.State.maximallyMixed A)).reindex e).matrix) :
    AddsUniform ρ A τ := by
  let K : Matrix (X ⊕ (Z × A)) (Z × A) ℂ := Matrix.of fun i j => if i = .inr j then 1 else 0
  let L := K.submatrix (Equiv.refl _) e.symm
  have hk : Kᴴ * K = 1 := by
    ext i j : 1
    simp [Matrix.mul_apply, K, Matrix.one_apply]
    by_cases h : i = j
    · subst j; rfl
    · rw [if_neg (Ne.symm h), if_neg h]
  have hl : Lᴴ * L = 1 := by
    unfold L
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hk, Matrix.submatrix_one_equiv]
  refine ⟨L * J, K, ?_, hk, ?_⟩
  · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Jᴴ Lᴴ L, hl,
      Matrix.mul_one, iso]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc L J τ.matrix,
      ← Matrix.mul_assoc _ Jᴴ Lᴴ, Matrix.mul_assoc L (J * τ.matrix) Jᴴ, eq]
    exact relabel K (ρ.prod (QIT.State.maximallyMixed A)) (Equiv.refl _) e

/-- Relabel the enlarged output and the corresponding summand of the
common space by the same equivalence. -/
theorem AddsUniform.reindex {Z X A X' : Type} [Fintype Z] [DecidableEq Z]
    [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype X'] [DecidableEq X'] {ρ : QIT.State Z} {τ : QIT.State X}
    (h : AddsUniform ρ A τ) (f : X ≃ X') : AddsUniform ρ A (τ.reindex f) := by
  obtain ⟨V,W,hv,hw,eq⟩ := h
  let d := Equiv.sumCongr f.symm (Equiv.refl (Z × A))
  refine ⟨V.submatrix d f.symm, W.submatrix d (Equiv.refl _), ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hv, Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hw, Matrix.submatrix_one_equiv]
  · rw [relabel V τ d f, eq]
    exact (relabel W (ρ.prod (QIT.State.maximallyMixed A)) d (Equiv.refl _)).symm

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.EmbeddedUniform -/
section
/-! # Adjoining uniform words after an isometric output embedding -/

namespace Noncomputability.Sampling
open Finset
open scoped Matrix Kronecker Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

/-- The embedding of the original conditional output also embeds the
enlarged output after tensoring with the identity on the uniform words. -/
theorem adds_of_isometry_embedded {Z X A Y K : Type}
    [Fintype Z] [DecidableEq Z] [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Y] [DecidableEq Y]
    [Fintype K] [DecidableEq K] (ρ : QIT.State Z) (τ : QIT.State X) (ω : QIT.State K)
    (M : Matrix K Z ℂ) (isoM : Mᴴ * M = 1) (out : ω.matrix = M * ρ.matrix * Mᴴ)
    (e : Z × A ≃ Y) (J : Matrix Y X ℂ) (iso : Jᴴ * J = 1)
    (eq : J * τ.matrix * Jᴴ = ((ρ.prod (QIT.State.maximallyMixed A)).reindex e).matrix) :
    Pivot.AddsUniform ω A τ := by
  let μ := QIT.State.maximallyMixed A
  let L := J.submatrix e (Equiv.refl X)
  let T : Matrix (K × A) (Z × A) ℂ := M ⊗ₖ (1 : QIT.CMatrix A)
  have hL : Lᴴ * L = 1 := by
    unfold L
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, iso, Matrix.submatrix_one_equiv]
  have hT : Tᴴ * T = 1 := by
    unfold T
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, isoM,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  have remove : L * τ.matrix * Lᴴ = (ρ.prod μ).matrix := by
    change L * τ.matrix.submatrix (Equiv.refl X) (Equiv.refl X) * Lᴴ = _
    unfold L
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, eq, QIT.State.reindex_matrix]
    ext i j : 1
    simp [μ]
  refine Pivot.adds_of_isometry ω τ (Equiv.refl (K × A)) (T * L) ?_ ?_
  · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Lᴴ Tᴴ T, hT,
      Matrix.mul_one, hL]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc T L τ.matrix,
      ← Matrix.mul_assoc _ Lᴴ Tᴴ, Matrix.mul_assoc T (L * τ.matrix) Lᴴ, remove]
    change T * (ρ.matrix ⊗ₖ μ.matrix) * Tᴴ = ω.matrix ⊗ₖ μ.matrix
    unfold T
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, out]

end Noncomputability.Sampling
end

/- Noncomputability.LiftSupport -/
section
/-! # Lifting a support condition across an arbitrary extension -/

namespace Noncomputability.Sampling
open Finset
open scoped Matrix Kronecker ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

/-- An operator that fixes the marginal fixes the joint state when
extended by the identity. No projection hypothesis is needed. -/
theorem lift_support {C B : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    (P : QIT.CMatrix B) (ρ : QIT.State (C × B))
    (h : P * ρ.marginalB.matrix = ρ.marginalB.matrix) :
    ((1 : QIT.CMatrix C) ⊗ₖ P) * ρ.matrix = ρ.matrix := by
  let T := 1 - P
  let M : QIT.CMatrix (C × B) := (1 : QIT.CMatrix C) ⊗ₖ T
  have zero : T * ρ.marginalB.matrix = 0 := by
    rw [show T = 1 - P from rfl, Matrix.sub_mul, Matrix.one_mul, h, sub_self]
  have tr : (M * ρ.matrix * Mᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle]
    unfold M
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul]
    refine (QIT.trace_kronecker_one_mul_eq_trace_mul_partialTraceA ρ.matrix (Tᴴ * T)).trans ?_
    change (Tᴴ * T * ρ.marginalB.matrix).trace = 0
    rw [Matrix.mul_assoc, zero, Matrix.mul_zero, Matrix.trace_zero]
  let S := QIT.psdSqrt ρ.matrix
  have sq : S * S = ρ.matrix := QIT.psdSqrt_mul_self_of_posSemidef ρ.pos
  have vanish : M * S = 0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_mul, show Sᴴ = S from (QIT.psdSqrt_isHermitian _).eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc M S S, sq, tr]
  have kill : M * ρ.matrix = 0 := by
    rw [← sq, ← Matrix.mul_assoc, vanish, Matrix.zero_mul]
  have add : M + ((1 : QIT.CMatrix C) ⊗ₖ P) = 1 := by
    unfold M T
    rw [← Matrix.kronecker_add, sub_add_cancel, Matrix.one_kronecker_one]
  simpa only [Matrix.add_mul, kill, zero_add, Matrix.one_mul] using
    congrArg (fun K : QIT.CMatrix (C × B) => K * ρ.matrix) add

/-- The lifted sectors still form an orthogonal resolution of the identity. -/
theorem lift_projectors (C : Type) [Fintype C] [DecidableEq C] {B S : Type}
    [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S]
    (P : S → QIT.CMatrix B) (adj : ∀ s, (P s)ᴴ = P s)
    (orth : ∀ s t, P s * P t = if s = t then P s else 0) (complete : ∑ s, P s = 1) :
    let Q : S → QIT.CMatrix (C × B) := fun s => (1 : QIT.CMatrix C) ⊗ₖ P s
    (∀ s, (Q s)ᴴ = Q s) ∧ (∀ s t, Q s * Q t = if s = t then Q s else 0) ∧
      (∑ s, Q s) = 1 := by
  intro Q
  refine ⟨?_, ?_, ?_⟩
  · intro s
    unfold Q
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, adj]
  · intro s t
    unfold Q
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, orth]
    split
    · rfl
    · exact Matrix.kronecker_zero _
  · have eq : ∑ s, Q s = (1 : QIT.CMatrix C) ⊗ₖ (∑ s, P s) := by
      ext i j : 1
      simp only [Q, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_sum]
    rw [eq, complete, Matrix.one_kronecker_one]

end Noncomputability.Sampling
end

/- Noncomputability.SectorExtension -/
section
/-! # Extracting independent words from an augmented record -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open scoped Matrix Kronecker

/-- Apply a single isometry controlled by the residual system. Resampling
the isolated coordinates proves independence of the exported words,
including independence from the entire spectator system. -/
theorem sector_extension {m k b n : ℕ} {Y C B S Z : Type}
    [Fintype Y] [DecidableEq Y] [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    [Fintype S] [DecidableEq S] [Fintype Z] [DecidableEq Z]
    (I : Masks n) (y y₀ : Rows b n → Y) (g : Rows b n → Finset (Slot m k))
    (R : Rows b n → QIT.State (C × B)) (s : Rows b n → S) (f : S → Y → Y × Rows b I.card)
    (inj : ∀ t, Function.Injective (f t))
    (rewriteLabel : ∀ x, f (s x) (y x) = (y₀ x, pickRows I x))
    (same : ∀ x x' : Rows b n, (∀ i, i ∉ I → x i = x' i) →
      y₀ x = y₀ x' ∧ g x = g x' ∧ R x = R x')
    (P : S → QIT.CMatrix B) (adj : ∀ t, (P t)ᴴ = P t)
    (orth : ∀ t u, P t * P u = if t = u then P t else 0) (complete : ∑ t, P t = 1)
    (support : ∀ x, P (s x) * (R x).marginalB.matrix = (R x).marginalB.matrix)
    (ρ : QIT.State (Strings m k b × Y × C × B))
    (mix : ρ.matrix = ∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ •
      ((freshWords (g x) b).prod ((QIT.Classical.basisState (y₀ x)).prod (R x))).matrix)
    (ω : QIT.State Z) (M : Matrix Z (Strings m k b × Y × C × B) ℂ)
    (iso : Mᴴ * M = 1) (out : ω.matrix = M * ρ.matrix * Mᴴ) :
    WordExtension ω (Rows b I.card) C y g (fun x => (R x).marginalB) := by
  let W := fun x => freshWords (g x) b
  let q := fun _ : Rows b n => (Fintype.card (Rows b n) : ℝ)⁻¹
  let τ := uniformOutput fun x => (W x).prod ((QIT.Classical.basisState (y x)).prod (R x))
  let Q := fun t => (1 : QIT.CMatrix C) ⊗ₖ P t
  obtain ⟨a,o,c⟩ := lift_projectors C P adj orth complete
  obtain ⟨J,hJ,update⟩ := sector_write_mean (Strings m k b) f inj Q a o c q s y R W
    (fun x => lift_support _ _ (support x))
  refine ⟨_, ?_, spectator_matrix τ q W y R rfl⟩
  apply AddsUniform.reindex
  apply adds_of_isometry_embedded ρ τ ω M iso out
    (addLabelEquiv _ _ _ (Rows b I.card)) J hJ
  refine update.trans (Eq.trans ?_ (add_label_matrix ρ q W y₀ R mix).symm)
  simp only [rewriteLabel]
  refine (uniform_resample I (fun x =>
    ((W x).prod ((QIT.Classical.basisState (y₀ x,pickRows I x)).prod (R x))).matrix)).trans ?_
  refine sum_congr rfl fun x _ => congrArg ((q x) • ·) ?_
  refine sum_congr rfl fun u _ => ?_
  obtain ⟨hy,hg,hR⟩ := same (fillRows I x u) x (fun i hi => by simp [fillRows, hi])
  simp only [W, hy, hg, hR, pickRows_fillRows]


end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ResampleJoint -/
section
/-! # Resampling a spectator without changing any record block -/

namespace Noncomputability.Sampling.Pivot
open Survival Finset

/-- Only the record and the retained marginal need to be invariant under
changes on the selected rows. Averaging makes the joint state invariant too. -/
theorem resample_joint {n b : ℕ} {B C Y : Type} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
    (I : Masks n) (g : Rows b n → Y) (D : Rows b n → QIT.State B)
    (R : Rows b n → QIT.State (C × B)) (marg : ∀ x, (R x).marginalB = D x)
    (same : ∀ x y : Rows b n, (∀ i, i ∉ I → x i = y i) → g x = g y ∧ D x = D y) :
    ∃ R' : Rows b n → QIT.State (C × B),
      (∀ x, (R' x).marginalB = D x) ∧
      (∀ x y : Rows b n, (∀ i, i ∉ I → x i = y i) → R' x = R' y) ∧
      ∀ j, (∑ x, if g x = j then (Fintype.card (Rows b n) : ℝ)⁻¹ • (R x).matrix else 0) =
        ∑ x, if g x = j then (Fintype.card (Rows b n) : ℝ)⁻¹ • (R' x).matrix else 0 := by
  let R' (x : Rows b n) := uniformOutput fun u => R (fillRows I x u)
  have fixed (x : Rows b n) (u : Rows b I.card) :
      g (fillRows I x u) = g x ∧ D (fillRows I x u) = D x :=
    same _ _ fun i hi => by simp [fillRows, hi]
  refine ⟨R', ?_, ?_, ?_⟩
  · intro x
    apply QIT.State.ext
    ext i j : 1
    have coord (u : Rows b I.card) :
        (∑ c, (R (fillRows I x u)).matrix (c,i) (c,j)) = (D x).matrix i j :=
      congrArg (fun σ : QIT.State B => σ.matrix i j) ((marg _).trans (fixed x u).2)
    simp only [R', uniformOutput, QIT.State.marginalB_matrix, QIT.partialTraceA,
      Matrix.sum_apply, Matrix.smul_apply]
    rw [sum_comm]
    simp only [← smul_sum, coord, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · intro x y h
    unfold R'
    apply congrArg uniformOutput
    funext u
    apply congrArg R
    funext i
    by_cases hi : i ∈ I <;> simp [fillRows, hi, h]
  · intro j
    let F (x : Rows b n) := if g x = j then (R x).matrix else 0
    have start (x : Rows b n) :
        (if g x = j then (Fintype.card (Rows b n) : ℝ)⁻¹ • (R x).matrix else 0) =
          (Fintype.card (Rows b n) : ℝ)⁻¹ • F x := by
      by_cases h : g x = j <;> simp [F, h]
    simp_rw [start]
    rw [uniform_resample I F]
    refine sum_congr rfl fun x _ => ?_
    have key (u : Rows b I.card) := (fixed x u).1
    by_cases h : g x = j <;> simp [F, key, h, R', uniformOutput]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ProductSectorModel -/
section
/-! # Tensor products of local sectors -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Finset

def productSector {n : ℕ} {B S : Type} (P : Fin n → S → QIT.CMatrix B)
    (x : Fin n → S) : QIT.CMatrix (Fin n → B) :=
  fun i j => ∏ l, (P l (x l)) (i l) (j l)

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.ProductSector -/
section
/-! # Joint projectors onto an array of sector labels -/

namespace Noncomputability.Sampling.Pivot
open Finset
open scoped Matrix

variable {n : ℕ} {B S : Type} [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
private theorem mul_sector (P : Fin n → S → QIT.CMatrix B)
    (x : Fin n → S) (Q : Fin n → QIT.CMatrix B) (D : QIT.CMatrix (Fin n → B))
    (prod : ∀ i j, D i j = ∏ l, Q l (i l) (j l)) (i j : Fin n → B) :
    (productSector P x * D) i j = ∏ l, (P l (x l) * Q l) (i l) (j l) := by
  simp only [Matrix.mul_apply, productSector, prod, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun l t => (P l (x l)) (i l) t * Q l t (j l))).symm

/-- Each tuple specifies one sector of the full register. -/
theorem product_sectors [Fintype S] [DecidableEq S] (P : Fin n → S → QIT.CMatrix B)
    (adj : ∀ l s, (P l s)ᴴ = P l s)
    (orth : ∀ l s t, P l s * P l t = if s = t then P l s else 0)
    (complete : ∀ l, ∑ s, P l s = 1) :
    (∀ x, (productSector P x)ᴴ = productSector P x) ∧
    (∀ x y, productSector P x * productSector P y =
      if x = y then productSector P x else 0) ∧
    ∑ x, productSector P x = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    ext i j : 1
    simp only [Matrix.conjTranspose_apply, productSector, star_prod]
    refine prod_congr rfl fun l _ => ?_
    exact congrArg (fun M : QIT.CMatrix B => M (i l) (j l)) (adj l (x l))
  · intro x y
    ext i j : 1
    rw [mul_sector P x (fun l => P l (y l)) (productSector P y) (fun _ _ => rfl)]
    by_cases h : x = y
    · subst y
      simp only [orth, if_true, productSector]
    · obtain ⟨l,hl⟩ := not_forall.mp (fun h' => h (funext h'))
      rw [if_neg h, Matrix.zero_apply]
      exact prod_eq_zero (mem_univ l) (by rw [orth, if_neg hl, Matrix.zero_apply])
  · ext i j : 1
    rw [Matrix.sum_apply, Matrix.one_apply]
    change (∑ x : Fin n → S, ∏ l, (P l (x l)) (i l) (j l)) = _
    rw [← Fintype.prod_sum (fun l s => (P l s) (i l) (j l))]
    simp_rw [← Matrix.sum_apply, complete, Matrix.one_apply]
    by_cases h : i = j
    · subst j
      simp
    · obtain ⟨l,hl⟩ := not_forall.mp (fun h' => h (funext h'))
      rw [if_neg h]
      exact prod_eq_zero (mem_univ l) (if_neg hl)

/-- Support on a specified sector at each position implies support
on the corresponding joint sector. -/
theorem product_supported (P : Fin n → S → QIT.CMatrix B)
    (x : Fin n → S) (R : Fin n → QIT.State B) (D : QIT.State (Fin n → B))
    (prod : ∀ i j, D.matrix i j = ∏ l, (R l).matrix (i l) (j l))
    (localState : ∀ l, P l (x l) * (R l).matrix = (R l).matrix) :
    productSector P x * D.matrix = D.matrix := by
  ext i j : 1
  rw [mul_sector P x (fun l => (R l).matrix) _ prod, prod]
  exact prod_congr rfl fun l _ =>
    congrArg (fun M : QIT.CMatrix B => M (i l) (j l)) (localState l)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.PairSector -/
section
/-! # The joint sector of retained payloads at switched pairs -/

namespace Noncomputability.Sampling.Pivot
open Graph Sharing RandomPair Survival RealPauli ReferencePurity Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

/-- The residual states support a simultaneous readout of all retained
payloads paired with a switch. Other positions have sector zero. -/
theorem pair_sector {b n : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1))
    (a : BellChoice b n) (π : Equiv.Perm (Fin n))
    (T : Fin n → Word b → QIT.State (Mask.PairRows (total b) 1))
    (D : Residual b n)
    (state : ∀ j, PairResidual L w U V' Φ (Ψ (a.table.1 j)) χ (a.table.1 j)
      (BellDraw.mask a.draw j) (a.second (π j)) (BellDraw.report a.draw j)
      (decide (π j ∈ BellDraw.switches a.draw)) (T j))
    (prod : ∀ x y z, (D x).matrix y z = ∏ j, (T j (x j)).matrix (y j) (z j)) :
    ∃ P : Rows b n → QIT.CMatrix (Fin n → Mask.PairRows (total b) 1),
      (∀ s, (P s)ᴴ = P s) ∧
      (∀ s t, P s * P t = if s = t then P s else 0) ∧
      (∑ s, P s = 1) ∧
      ∀ x, P (a.sector π x) * (D x).matrix = (D x).matrix := by
  let C (s : Word b) := (1 : Register (total b) 1) ⊗ₖ payloadProjector L w s
  let Q (j : Fin n) (s : Word b) : QIT.CMatrix (Mask.PairRows (total b) 1) :=
    if a.carries π j then C s else if s = 0 then 1 else 0
  have adj (j s) : (Q j s)ᴴ = Q j s := by
    by_cases h : a.carries π j
    · simp only [Q, if_pos h, C, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        payload_projector_adjoint]
    · by_cases z : s = 0 <;> simp [Q, h, z]
  have orth (j s t) : Q j s * Q j t = if s = t then Q j s else 0 := by
    by_cases h : a.carries π j
    · simp only [Q, if_pos h, C, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        payload_projector_mul]
      by_cases same : s = t <;> simp [same]
    · by_cases same : s = t
      · subst t
        by_cases z : s = 0 <;> simp [Q, h, z]
      · by_cases z : s = 0
        · subst s
          simp [Q, h, same, Ne.symm same]
        · simp [Q, h, same, z]
  have complete (j) : ∑ s, Q j s = 1 := by
    by_cases h : a.carries π j
    · calc
        _ = (1 : Register (total b) 1) ⊗ₖ (∑ y, payloadProjector L w y) := by
          ext i k : 1
          simp only [Q, if_pos h, C, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_sum]
        _ = 1 := by rw [payload_projector_sum, Matrix.one_kronecker_one]
    · simp [Q, h]
  obtain ⟨herm, disjoint, total⟩ := product_sectors Q adj orth complete
  refine ⟨productSector Q, herm, disjoint, total, ?_⟩
  intro x
  refine product_supported Q (a.sector π x) (fun j => T j (x j)) (D x) (prod x) ?_
  intro j
  by_cases h : a.carries π j
  · have idle : BellDraw.report a.draw j = none := by
      by_contra active
      have keep := h.1
      rw [BellDraw.eligible a.draw j active] at keep
      exact notMem_empty _ keep
    have localData := state j
    rw [idle, decide_eq_true h.2] at localData
    simp only [PairResidual] at localData
    simp only [Q, BellChoice.sector, if_pos h]
    exact localData.2 h.1 (x j)
  · simp [Q, BellChoice.sector, h]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.PairIsolated -/
section
/-! # Auxiliary words at isolated positions -/

namespace Noncomputability.Sampling.Pivot
open Graph Sharing RandomPair Survival RealPauli ReferencePurity Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

/-- An isolated payload is retained without a switch or an activation.
Its auxiliary word therefore has no effect on the joint residual state. -/
theorem pair_isolated {b n : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1))
    (a : BellChoice b n) (π : Equiv.Perm (Fin n))
    (T : Fin n → Word b → QIT.State (Mask.PairRows (total b) 1))
    (D : Residual b n)
    (state : ∀ j, PairResidual L w U V' Φ (Ψ (a.table.1 j)) χ (a.table.1 j)
      (BellDraw.mask a.draw j) (a.second (π j)) (BellDraw.report a.draw j)
      (decide (π j ∈ BellDraw.switches a.draw)) (T j))
    (prod : ∀ x y z, (D x).matrix y z = ∏ j, (T j (x j)).matrix (y j) (z j))
    (x y : Rows b n) (same : ∀ i, i ∉ BellDraw.isolated π a.draw → x i = y i) : D x = D y := by
  have equal (i : Fin n) : T i (x i) = T i (y i) := by
    by_cases hi : i ∈ BellDraw.isolated π a.draw
    · obtain ⟨off, kept⟩ := (mem_filter.mp hi).2
      have idle : BellDraw.report a.draw i = none := by
        by_contra active
        rw [BellDraw.eligible a.draw i active] at kept
        exact notMem_empty _ kept
      have localData := state i
      rw [idle, decide_eq_false off] at localData
      simp only [PairResidual] at localData
      exact (localData _).trans (localData _).symm
    · rw [same i hi]
  apply QIT.State.ext
  ext u v : 1
  simp only [prod, equal]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.Processed -/
section
/-! # From the observed ports to the entropy calculation -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Pivot

open Sampling.Nomination

open Sampling.Pivot.BellDraw


variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))

variable {m k Δ : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1))

/-- The comparison channel sees only the observed reports. At retained
ports, the extra labels used in the entropy bound can be introduced by
an isometry and independent uniform words. -/
theorem processed_extension {Z : Type} [Fintype Z] [DecidableEq Z]
    (a : BellChoice b r.n) (c : Coins m k)
    (T : Fin r.n → Word b → QIT.State (Mask.PairRows (total b) 1)) (D : Residual b r.n)
    (state : ∀ j, PairResidual L w U V' Φ (Ψ (a.table.1 j)) χ (a.table.1 j)
      (BellDraw.mask a.draw j) (a.second (r.π j)) (BellDraw.report a.draw j)
      (decide (r.π j ∈ BellDraw.switches a.draw)) (T j))
    (prod : ∀ x y z, (D x).matrix y z = ∏ j, (T j (x j)).matrix (y j) (z j))
    (ω : QIT.State Z) (before : r.BeforeComparison a c D ω) :
    WordExtension ω (BellDraw.Aux r.π a.draw) (BellDraw.Side r.π a.draw)
      (r.record a.flag a.table) (r.live a.flag c) D := by
  obtain ⟨ρ,R,M,marg,diag,iso,out⟩ := before
  let I := BellDraw.isolated r.π a.draw
  let d := r.rule a.flag c
  obtain ⟨R',marg',fixed,blocks⟩ := resample_joint I (a.observed r.π) D R marg
    (fun x y same => ⟨a.observed_constant r.π x y same,
      pair_isolated L w U V' Φ Ψ χ a r.π T D state prod x y same⟩)
  obtain ⟨P,adj,orth,complete,support⟩ := pair_sector L w U V' Φ Ψ χ a r.π T D state prod
  have mix := prepare_records (fun z => freshWords (d.active (PortRule.full z)) b)
    d.finish (fun _ : Rows b r.n => (Fintype.card (Rows b r.n) : ℝ)⁻¹)
    (a.observed r.π) R' ρ (fun j => (diag j).trans (blocks j))
  have live (x) : d.active (PortRule.full (a.observed r.π x)) = r.live a.flag c x :=
    (r.raw_record a c x).2
  simp only [live] at mix
  have h := sector_extension I (r.record a.flag a.table) (r.physicalRecord a c)
    (r.live a.flag c) R' (a.sector r.π) (PortRule.exportLabel I)
    (PortRule.export_injective I) (r.export_record a c)
    (fun x y same => by
      obtain ⟨h₁,h₂⟩ := r.isolated_constant a c x y same
      exact ⟨h₁,h₂,fixed x y same⟩)
    P adj orth complete (fun x => by rw [marg']; exact support x)
    (d.run ρ) mix ω M iso out
  rw [show (fun x => (R' x).marginalB) = D from funext marg'] at h
  exact h


end Noncomputability.Graph
end

/- Noncomputability.ProcessedBlock -/
section
/-! # A Bell block from the actual pre-comparison reports -/

namespace Noncomputability.Graph
open Sharing RandomPair Survival RealPauli ReferencePurity Sampling Switching Control Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 32768

open Sampling.Pivot

open Sampling.Nomination

open Sampling.Pivot.BellDraw


variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U V' : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (actU : Mask.ActsBySigns (widths b) (physical L w) U)
    (actV : Mask.ActsBySigns (widths b) (physical L w) V')
include actU actV

variable {m k Δ : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (Φ : QIT.Channel (Rows (total b) 1) (Word b × Rows (total b) 1))
    (Ψ : Hash b → Bool → QIT.Channel (Rows (total b) 1) (Word b × Word (b/2)))
    (χ : QIT.State (Rows (total b) 1))
    (store : StoresOutcome (sectorOperator L w V') Φ)
    (reportLaw : ∀ h t, ReportsLabel (payloadProjector L w) (readWord (some t) h) (Ψ h t))
    (pure : χ.vonNeumann = 0)
include store reportLaw pure


theorem processed_block {Ω Z : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype Z] [DecidableEq Z]
    (E : QIT.Ensemble Ω Z)
    (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (h : OfferGraph r.n Δ) (used : r.Uses h)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (drawLaw : law (fun i => (E.probs i : ℝ)) (fun i => ((a i).coarse, c i)) =
      fun z => experimentMass up act sw r.markRate (h.rate (p^5)) (fun j i => h.rate (p^5) i j)
        z.1 * coinMass r.V r.γ z.2)
    (u : ℝ) (value : bits (fun i => (E.probs i : ℝ)) + BellPlan.preliminaryTotal p b r.n = (m+1:ℝ) * u)
    (T : Ω → Fin r.n → Word b → QIT.State (Mask.PairRows (total b) 1))
    (D : Ω → Residual b r.n)
    (state : ∀ i j, PairResidual L w U V' Φ (Ψ ((a i).table.1 j)) χ ((a i).table.1 j)
      (BellDraw.mask (a i).draw j) ((a i).second (r.π j)) (BellDraw.report (a i).draw j)
      (decide (r.π j ∈ BellDraw.switches (a i).draw)) (T i j))
    (prod : ∀ i x y z, (D i x).matrix y z = ∏ j, (T i j (x j)).matrix (y j) (z j))
    (before : ∀ i, r.BeforeComparison (a i) (c i) (D i) (E.states i)) :
    Nonempty (BellBlock m k Δ b p u F E.cqState.vonNeumann) := by
  apply generated_extension_block L w U V' actU actV r Φ Ψ χ store reportLaw pure
    E a c up act sw h used hp adm hu ha hs drawLaw u value T D state prod
  exact fun i => processed_extension L w U V' r Φ Ψ χ (a i) (c i) (T i) (D i)
    (state i) (prod i) (E.states i) (before i)


end Noncomputability.Graph
end

/- Noncomputability.ProvisionalBellBlock -/
section
/-! # The Bell block on a fixed provisional channel -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {m k Δ b n : ℕ} {p F : ℝ} {C : Ports b}

open scoped ComplexOrder

-- A single codomain for the different spectator dimensions.
private theorem pack_branch {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (f : X → Y) (inj : Function.Injective f)
    (ρ : QIT.State X) :
    ∃ (σ : QIT.State Y) (M : Matrix Y X ℂ), Mᴴ * M = 1 ∧
      σ.matrix = M * ρ.matrix * Mᴴ ∧ σ.vonNeumann = ρ.vonNeumann := by
  let M : Matrix Y X ℂ := fun y x => if f x = y then 1 else 0
  have iso : Mᴴ * M = 1 := by
    ext i j : 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [M, apply_ite star, star_one,
      star_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, Matrix.one_apply]
    simp [inj.eq_iff, eq_comm]
  let σ := QIT.POVM.isometryLiftState ρ M iso
  refine ⟨σ,M,iso,rfl,?_⟩
  have poly := QIT.Matrix.charpoly_isometry_conj M ρ.matrix iso
  rw [← show σ.matrix = M * ρ.matrix * Mᴴ from rfl] at poly
  have roots := QIT.Matrix.roots_re_xlog2_sum_eq_of_X_pow_mul_eq
    (Matrix.charpoly_monic σ.matrix).ne_zero (Matrix.charpoly_monic ρ.matrix).ne_zero poly
  rw [σ.pos.isHermitian.roots_charpoly_eq_eigenvalues,
    ρ.pos.isHermitian.roots_charpoly_eq_eigenvalues] at roots
  rw [QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset,
    QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset]
  congr 1
  simpa [QIT.eigenvalueMultiset, Multiset.map_map, Function.comp_def] using roots

private theorem gate_residuals (J : Gates C) (even : 2 ∣ b)
    (π : Equiv.Perm (Fin n)) (a : BellChoice b n) :
    ∃ (T : Fin n → Word b → QIT.State (Mask.PairRows (Graph.total b) 1))
      (D : Residual b n),
      (∀ j, PairResidual C.control C.helper J.U J.V J.Φ (J.Ψ (a.table.1 j)) J.χ
        (a.table.1 j) (BellDraw.mask a.draw j) (a.second (π j))
        (BellDraw.report a.draw j) (decide (π j ∈ BellDraw.switches a.draw)) (T j)) ∧
      (∀ x i j, (D x).matrix i j = ∏ l, (T l (x l)).matrix (i l) (j l)) := by
  have each (i : Fin n) := pair_residual C.control C.helper J.U J.V J.first J.second
    even J.Φ J.store (J.Ψ (a.table.1 i)) J.χ J.pure (a.table.1 i) (J.report (a.table.1 i))
    (BellDraw.mask a.draw i) (a.second (π i)) (BellDraw.report a.draw i)
    (decide (π i ∈ BellDraw.switches a.draw)) (BellDraw.eligible a.draw i)
    (fun h => a.switched (π i) (of_decide_eq_true h))
  choose T localState _ _ using each
  have product (x : Rows b n) :
      ∃ τ : QIT.State (Fin n → Mask.PairRows (Graph.total b) 1),
        ∀ i j, τ.matrix i j = ∏ l, (T l (x l)).matrix (i l) (j l) := by
    obtain ⟨τ,mat,_⟩ := Smoothing.product_state (fun i => Purity.density (T i (x i)))
    exact ⟨Nonadditivity.FlagEntropy.toState τ,mat⟩
  choose D prod using product
  exact ⟨T,D,localState,prod⟩

private theorem equal_ensemble_entropy {Ω Z W : Type}
    [Fintype Ω] [DecidableEq Ω] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
    (M : QIT.Ensemble Ω Z) (E : QIT.Ensemble Ω W)
    (mass : M.probs = E.probs)
    (entropy : ∀ i, (E.states i).vonNeumann = (M.states i).vonNeumann) :
    M.cqState.vonNeumann = E.cqState.vonNeumann := by
  rw [QIT.cqState_vonNeumann, QIT.cqState_vonNeumann, mass]
  simp only [entropy]

/-- A product identity for each conditional branch suffices. The spectator
alphabet may vary with the assignment. It is enough to match entropy after
the comparison on the two presentations of the residual registers. -/
theorem provisional_bell_block {valid : C.Valid p}
    (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (used : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (J : Gates C) (P : Provisional J valid r h up act sw)
    (ρ : QIT.State (PortWord b r.n × PortWord b r.n))
    (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K) (one : ∑ K : Keeps r.n, keepMass p K = 1)
    (paired : ∀ (K : Keeps r.n) (i : Initial m k b r.n),
      let a := withKeeps K (chosen C valid i)
      let I := BellDraw.spectators r.π a.draw
      let D := BellDraw.Side r.π a.draw
      let B := BellMemory b r.n
      let d := r.rule a.flag (initialCoins i)
      ∃ σ : QIT.State (PortReports b r.n × D × B),
        (∀ (z : PortReports b r.n) (u v : D × B), σ.matrix (z,u) (z,v) =
          ∏ t, pairEntry J.U J.V J.Φ (J.Ψ (a.table.1 t)) J.χ
            (BellDraw.mask a.draw t) (a.second (r.π t)) (BellDraw.report a.draw t)
            (decide (r.π t ∈ BellDraw.switches a.draw)) (z.1 t) (z.2 (r.π t))
            (sideAt I u.1 t) (sideAt I v.1 t) (u.2 t) (v.2 t)) ∧
        (d.run σ).vonNeumann = (d.run ((P.branch i).applyState ρ)).vonNeumann) :
    Nonempty (BellBlock m k Δ b p (stageValue b g p) F
      (comparisonEntropy r (P.channel.applyState ρ) nn one)) := by
  let _ := r.fd
  have _ : Nonempty (Initial m k b r.n) := P.flags.cqState.marginalA.nonempty
  let a := fun z : (Keeps r.n × Initial m k b r.n) => withKeeps z.1 (chosen C valid z.2)
  let c := fun z : (Keeps r.n × Initial m k b r.n) => initialCoins z.2
  let d := fun z : (Keeps r.n × Initial m k b r.n) => r.rule (a z).flag (c z)
  let ω := fun z : (Keeps r.n × Initial m k b r.n) => (d z).run ((P.branch z.2).applyState ρ)
  let Y := fun z : (Keeps r.n × Initial m k b r.n) => Strings m k b × FinalRecord b r.n ×
    BellDraw.Side r.π (a z).draw × BellMemory b r.n
  let Z := Σ z : (Keeps r.n × Initial m k b r.n), Y z
  have make (z : (Keeps r.n × Initial m k b r.n)) :
      ∃ η : QIT.State Z, TensorBranch J.U J.V J.Φ J.Ψ J.χ r (a z) (c z) η ∧
        η.vonNeumann = (ω z).vonNeumann := by
    obtain ⟨σ,entries,entropy⟩ := paired z.1 z.2
    let f : Y z → Z := fun y => ⟨z,y⟩
    have inj : Function.Injective f := sigma_mk_injective
    obtain ⟨η,M,iso,out,ent⟩ := pack_branch f inj ((d z).run σ)
    exact ⟨η,⟨σ,M,entries,iso,out⟩,ent.trans entropy⟩
  choose η tensor entropy using make
  let E := jointEnsemble (keepMass p) nn one P.flags η
  have total := (provisional_comparison P ρ nn one).trans
    (equal_ensemble_entropy (jointEnsemble (keepMass p) nn one P.flags ω) E rfl entropy)
  have cost := provisional_cost J valid r h up act sw P used hp adm
  rw [stage_value r g h used edges sites hp adm up act sw hu ha hs] at cost
  choose T D state prod using fun z => gate_residuals J r.valid.even r.π (a z)
  rw [total]
  refine processed_block C.control C.helper J.U J.V J.first J.second r J.Φ J.Ψ J.χ
    J.store J.report J.pure E a c up act sw h used hp adm hu ha hs
    (provisional_bell J valid r h up act sw P) (stageValue b g p) cost T D state prod ?_
  exact fun z => before_comparison C.control C.helper J.U J.V r J.Φ J.Ψ J.χ
    (a z) (c z) (T z) (D z) (state z) (prod z) (η z) (tensor z)

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ProvisionalOutputBlock -/
section
/-! # The Bell block from the unpadded output of each provisional branch -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {m k Δ b n : ℕ} {p F : ℝ} {C : Ports b}

/-- The pre-deletion branch states determine the comparison entropy.
Their entry identities are independent of both survival choices. -/
theorem provisional_output_block {valid : C.Valid p}
    (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (used : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (J : Gates C) (P : Provisional J valid r h up act sw)
    (ρ : QIT.State (PortWord b r.n × PortWord b r.n))
    (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K) (one : ∑ K : Keeps r.n, keepMass p K = 1)
    (entry : ∀ i : Initial m k b r.n,
      let a := chosen C valid i
      ∀ (z : PortReports b r.n) (x y : Fin r.n → Pair b),
      ((P.branch i).applyState ρ).matrix (z,x) (z,y) =
        ∏ t, rawPairEntry J.U J.V J.Φ (J.Ψ (a.table.1 t)) J.χ
          (BellDraw.mask a.draw t) (a.second (r.π t)) (BellDraw.report a.draw t)
          (decide (r.π t ∈ BellDraw.switches a.draw)) (z.1 t) (z.2 (r.π t))
          (rawPairs r.π x t) (rawPairs r.π y t)) :
    Nonempty (BellBlock m k Δ b p (stageValue b g p) F
      (comparisonEntropy r (P.channel.applyState ρ) nn one)) := by
  refine provisional_bell_block r g h used edges sites hp adm up act sw hu ha hs J P ρ nn one ?_
  intro K i a I D B d
  obtain ⟨σ,entries,entropy⟩ :=
    pack_spectators J r.π (chosen C valid i) ((P.branch i).applyState ρ) (entry i)
  exact ⟨σ,entries,entropy d⟩

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.CrossedParallel -/
section
/-! # A crossed input to two arrays of local channels -/

namespace Noncomputability.Sampling
open Finset
open scoped Matrix Kronecker
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

private def crossed {n : ℕ} {A C X : Type}
    (a : X ≃ (Fin n → A × C)) (π : Equiv.Perm (Fin n)) : X ≃ (Fin n → A × C) where
  toFun w i := ((a w i).1,(a w (π i)).2)
  invFun f := a.symm fun i => ((f i).1,(f (π.symm i)).2)
  left_inv w := by simp
  right_inv f := by funext i; simp

/-- The first output at i and the second output at π i retain their original
locations. The permutation describes only the pairing of the input matrices. -/
theorem crossed_parallel {n : ℕ} {A B C D Z Y X T : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
    [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]
    (a : X ≃ (Fin n → A × C)) (b : T ≃ (Fin n → (Z × B) × Y × D))
    (L : Fin n → QIT.Channel A (Z × B)) (R : Fin n → QIT.Channel C (Y × D))
    (N : QIT.Channel X T)
    (along : Along a (b.trans (Equiv.piCongrRight fun _ =>
      Equiv.prodProdProdComm Z B Y D)) (fun i => parallelRead (L i) (R i)) N)
    (π : Equiv.Perm (Fin n)) (θ : Fin n → QIT.CMatrix (A × C)) (ρ : QIT.CMatrix X)
    (entries : ∀ w v, ρ w v = ∏ i,
      θ i ((a w i).1,(a w (π i)).2) ((a v i).1,(a v (π i)).2))
    (x y : T) :
    N.map ρ x y = ∏ i, ((L i).prod (R (π i))).map (θ i)
      ((b x i).1,(b x (π i)).2) ((b y i).1,(b y (π i)).2) := by
  let e := pairRows (crossed a π) (crossed a π)
  let F (i : Fin n) (z : (A × C) × (A × C)) :=
    θ i z.1 z.2 * ((L i).prod (R (π i))).map (Matrix.single z.1 z.2 1)
      ((b x i).1,(b x (π i)).2) ((b y i).1,(b y (π i)).2)
  have expand (i : Fin n) : ((L i).prod (R (π i))).map (θ i)
      ((b x i).1,(b x (π i)).2) ((b y i).1,(b y (π i)).2) = ∑ z, F i z := by
    rw [Fintype.sum_prod_type, QIT.MatrixMap.map_eq_sum_single]
    simp only [F, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [parallel_expansion a b L R N along]
  simp_rw [expand]
  rw [Fintype.prod_sum F, ← e.sum_comp (fun u => ∏ i, F i (u i))]
  refine sum_congr rfl fun w _ => ?_
  let l (i : Fin n) :=
    (L i).map (Matrix.single (a w.1 i).1 (a w.2 i).1 1) (b x i).1 (b y i).1
  let r (i : Fin n) :=
    (R i).map (Matrix.single (a w.1 i).2 (a w.2 i).2 1) (b x i).2 (b y i).2
  have localTerm (i : Fin n) :
      F i (e w i) = θ i ((a w.1 i).1,(a w.1 (π i)).2) ((a w.2 i).1,(a w.2 (π i)).2) *
        (l i * r (π i)) := by
    let u := (a w.1 i).1
    let v := (a w.2 i).1
    let s := (a w.1 (π i)).2
    let t := (a w.2 (π i)).2
    change θ i (u,s) (v,t) * ((L i).prod (R (π i))).map (Matrix.single (u,s) (v,t) 1)
      ((b x i).1,(b x (π i)).2) ((b y i).1,(b y (π i)).2) = _
    rw [QIT.single_prod_eq_kronecker_single]
    erw [QIT.Channel.prod_map_kronecker (L i) (R (π i))
      (Matrix.single u v 1) (Matrix.single s t 1)]
    rfl
  change ρ w.1 w.2 * (∏ i, l i * r i) = _
  simp_rw [localTerm]
  rw [entries, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp π r]

/-- The crossed matrix is a normalized quantum state whenever each pair
is a state. This construction makes no reference to a channel or to its flags. -/
theorem crossed_state {n : ℕ} {A C X : Type}
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X]
    (a : X ≃ (Fin n → A × C)) (π : Equiv.Perm (Fin n))
    (θ : Fin n → QIT.State (A × C)) :
    ∃ ρ : QIT.State X, ∀ w v, ρ.matrix w v = ∏ i,
      (θ i).matrix ((a w i).1,(a w (π i)).2) ((a v i).1,(a v (π i)).2) := by
  obtain ⟨σ, entries, _⟩ := Smoothing.product_state (fun i => Purity.density (θ i))
  exact ⟨(Nonadditivity.FlagEntropy.toState σ).reindex (crossed a π).symm,
    fun w v => entries (crossed a π w) (crossed a π v)⟩

end Noncomputability.Sampling
end

/- Noncomputability.SwappedPair -/
section
/-! # Entries of a pair of channels after exchanging the input order -/

namespace Noncomputability.Sampling
open Finset
open scoped Matrix Kronecker Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

theorem swapped_pair {A B D H Z T : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H]
    [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
    (L : QIT.Channel A D) (R : QIT.Channel B H)
    (P : QIT.Channel A A) (Q : QIT.Channel B B)
    (F : QIT.Channel A Z) (G : QIT.Channel B T)
    (d d' : D) (h h' : H) (z z' : Z) (t t' : T) (α β : ℂ)
    (left : ∀ X, L.map X d d' = F.map (P.map X) z z' * α)
    (right : ∀ Y, R.map Y h h' = G.map (Q.map Y) t t' * β)
    (ρ : QIT.State (A × B)) :
    let Y := (((QIT.Channel.idChannel A).prod Q).applyState ρ).reindex (Equiv.prodComm A B)
    let X := ((QIT.Channel.idChannel B).prod P).applyState Y
    (L.prod R).map ρ.matrix (d,h) (d',h') =
      ((G.prod F).applyState X).matrix (t,z) (t',z') * (α * β) := by
  intro Y X
  let e := (Equiv.prodComm A B).symm
  let swap : QIT.MatrixMap (A × B) (B × A) :=
    { toFun := fun U => U.submatrix e e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have swap_kr (U : QIT.CMatrix A) (V : QIT.CMatrix B) :
      swap (U ⊗ₖ V) = V ⊗ₖ U := by
    ext ⟨b,a⟩ ⟨b',a'⟩ : 1
    exact mul_comm (U a a') (V b b')
  have ident {I : Type} [Fintype I] [DecidableEq I] (U : QIT.CMatrix I) :
      (QIT.Channel.idChannel I).map U = U := by
    simp [QIT.Channel.idChannel, QIT.MatrixMap.ofKraus]
  let M : QIT.MatrixMap (A × B) (T × Z) :=
    (G.prod F).map.comp (((QIT.Channel.idChannel B).prod P).map.comp
      (swap.comp ((QIT.Channel.idChannel A).prod Q).map))
  have step (U : QIT.CMatrix A) (V : QIT.CMatrix B) :
      (L.prod R).map (U ⊗ₖ V) (d,h) (d',h') =
        M (U ⊗ₖ V) (t,z) (t',z') * (α * β) := by
    change _ = (G.prod F).map (((QIT.Channel.idChannel B).prod P).map
      (swap (((QIT.Channel.idChannel A).prod Q).map (U ⊗ₖ V)))) (t,z) (t',z') * (α * β)
    erw [QIT.Channel.prod_map_kronecker L R U V,
      QIT.Channel.prod_map_kronecker (QIT.Channel.idChannel A) Q U V, ident,
      swap_kr, QIT.Channel.prod_map_kronecker (QIT.Channel.idChannel B) P,
      ident, QIT.Channel.prod_map_kronecker G F]
    change L.map U d d' * R.map V h h' =
      G.map (Q.map V) t t' * F.map (P.map U) z z' * (α * β)
    rw [left, right, mul_mul_mul_comm, mul_comm (F.map (P.map U) z z')]
  change _ = M ρ.matrix (t,z) (t',z') * (α * β)
  rw [QIT.MatrixMap.map_eq_sum_single (L.prod R).map ρ.matrix,
    QIT.MatrixMap.map_eq_sum_single M ρ.matrix]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul]
  refine sum_congr rfl fun ⟨a,b⟩ _ => sum_congr rfl fun ⟨a',b'⟩ _ => ?_
  rw [QIT.single_prod_eq_kronecker_single, mul_assoc]
  exact congrArg (ρ.matrix (a,b) (a',b') * ·) (step (Matrix.single a a' 1) (Matrix.single b b' 1))

end Noncomputability.Sampling
end


