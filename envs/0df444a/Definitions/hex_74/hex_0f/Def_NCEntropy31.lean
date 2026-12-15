-- Prove2me | Definitions.hex_74.hex_0f.Def_NCEntropy31
-- name    : NCEntropy31
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:09:50.03952+00:00
-- url     : https://prove2.me/theorems/740f2777-4f52-5d21-b7dd-988cba74de8f
-- title:
--   Recovering erased records and comparing hashes with revelations
-- statement:
--   One distribution of the records before comparison determines the removed symbols, the retained observations and the preparation labels. Conditional entropy bounds for selected tuples compare full revelations with independent surjective binary hashes. The same bounds control equal symbols that have been separated from their partners by a data-dependent matching.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.TestRemoved, Noncomputability.TestReport, Noncomputability.ReportLaws, Noncomputability.SupportedOutput.

import Definitions.hex_d5.hex_b1.Def_NCEntropy30
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/- Noncomputability.TestRemoved -/
section
/-! # Identifying the removed register on arbitrary arrays -/

namespace Noncomputability.Sampling.Pivot.Test
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {D : Type} {b n Δ m k : ℕ} {q : ℝ} (T : Test D b n Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (V : Masks k) (G : Edges n) (w : Flags n)
    (c : Coins m k) (ord : T.ExactArrows G q)
    (checked : T.ExactChecks (representatives e V) q)
include ord checked

/-- A mutual nomination executes only at full reports, so removing
the reported symbols gives exactly the erased subtuple of the source. -/
theorem removed_on_arrays (i : D) :
    let d : PortRule m k n := ⟨e,V,G,w,c⟩
    let z := reports (width ∘ w.1) (width ∘ w.2) (T.h i) (T.X i) (T.Y i)
    d.removed z = T.V (i,w) := by
  intro d z
  have edges : d.edges = T.arrows w := (T.port_rule e V G w c ord checked i).1
  have X : d.erasedLeft = erasedX T.G (i,w) := by
    rw [PortRule.erasedLeft, edges]
    ext j
    simp [erasedX, checked.rule, Prod.exists, exists_or, PortRule.checked, d]
  have Y : d.erasedRight = erasedY T.G (i,w) := by
    rw [PortRule.erasedRight, edges]
    ext j
    simp [erasedY, checked.rule, Prod.exists, exists_or, PortRule.checked, d]
  rw [PortRule.removed, X, Y]
  unfold Test.V erasedPair
  refine Prod.ext ?_ ?_
  · funext j
    by_cases hj : j ∈ erasedX T.G (i,w)
    · obtain ⟨l, ex⟩ := (mem_filter.mp hj).2
      have mark : w.1 j = .inr l := ex.2.2.1
      simp [retain, hj, z, PortRule.full, reports, message, draws, mark, Noncomputability.Sampling.Nomination.width]
    · simp [retain, hj]
  · funext j
    by_cases hj : j ∈ erasedY T.G (i,w)
    · obtain ⟨l, ex⟩ := (mem_filter.mp hj).2
      have mark : w.2 j = .inr l := ex.2.2.2
      simp [retain, hj, z, PortRule.full, reports, message, draws, mark, Noncomputability.Sampling.Nomination.width]
    · simp [retain, hj]

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.TestReport -/
section
/-! # The comparison report on a trial of the test -/

namespace Noncomputability.Sampling.Pivot.Test
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {D : Type} {b n Δ m k : ℕ} {q : ℝ} (T : Test D b n Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (V : Masks k) (G : Edges n)
    (ord : T.ExactArrows G q) (checked : T.ExactChecks (representatives e V) q)
include ord checked

/-- On every test trial the reversible split and the actual channel
report agree. The removed record is precisely the erased pair. -/
theorem test_report (t : Nomination.Trial D n) (c : Coins m k) :
    let a := T.reportAt t c
    PublicReport.erased e V G a = T.V t ∧
    PublicReport.slots e V G a = T.liveSlots e V t c ∧
    PublicReport.saved e V G a = (T.W t, t.2, T.h t.1, c, (T.O t).2.2) ∧
    PublicReport.saved e V G a = PublicReport.kept e V G a := by
  intro a
  let d := PublicReport.rule e V G a
  let z := a.2.2.2
  have rest : d.rest z = (d.finish z).2 :=
    d.rest_on_reports (T.h t.1) (T.X t.1) (T.Y t.1)
  have same : PublicReport.saved e V G a = PublicReport.kept e V G a := by
    change ((d.finish z).1, a.1, a.2.1, a.2.2.1, d.rest z) = _
    rw [rest]
    rfl
  have clear (p : Widths n) : p = post p ∅ := by
    funext i
    simp [post]
  obtain ⟨out, live⟩ := d.on_arrays (width ∘ d.w.1) (width ∘ d.w.2) ∅ ∅
    (clear _) (clear _) (T.h t.1) (T.X t.1) (T.Y t.1)
  have rules := T.port_rule e V G t.2 c ord checked t.1
  have final : d.finish z = (T.W t, (T.O t).2.2) := by
    have arrows : d.edges = T.arrows t.2 := rules.1
    have left : d.first = T.left t := rules.2.1
    have right : d.second = T.right t := rules.2.2.1
    refine out.trans ?_
    rw [arrows, left, right]
    rfl
  refine ⟨T.removed_on_arrays e V G t.2 c ord checked t.1, live.trans rules.2.2.2,
    same.trans ?_, same⟩
  change ((d.finish z).1, t.2, T.h t.1, c, (d.finish z).2) = _
  rw [final]

end Noncomputability.Sampling.Pivot.Test
end

/- Noncomputability.ReportLaws -/
section
/-! # One law before comparison determines all three output laws -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PublicReport
open scoped ComplexOrder

namespace Test

private theorem after_reports {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
    {b n Δ m k : ℕ} (T : Test D b n Δ)
    (p : Nomination.Trial D n → Coins m k → ℝ)
    (Γ : QIT.Channel B (Rows b n)) (ρ : QIT.State (PublicReport m k b n × B))
    (reports' : T.ReportLaw p Γ ρ)
    {Y : Type} [Fintype Y] [DecidableEq Y] (f : PublicReport m k b n → Y) :
    law (observationLaw Γ ρ) (fun j => f (complete j.1 j.2)) =
      law (fun j : Nomination.Trial D n × Coins m k => p j.1 j.2)
        (fun j => f (T.reportAt j.1 j.2)) := by
  unfold ReportLaw at reports'
  simpa only [law_then] using congrArg (fun q => law q f) reports'

theorem report_support {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
    {b n Δ m k : ℕ} {q : ℝ} (T : Test D b n Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (V : Masks k) (G : Edges n)
    (ord : T.ExactArrows G q) (checks' : T.ExactChecks (representatives e V) q)
    (p : Nomination.Trial D n → Coins m k → ℝ)
    (Γ : QIT.Channel B (Rows b n)) (ρ : QIT.State (PublicReport m k b n × B))
    (reports' : T.ReportLaw p Γ ρ)
    (a : PublicReport m k b n) (z : Rows b n)
    (nz : observationLaw Γ ρ (a,z) ≠ 0) :
    PublicReport.saved e V G a = PublicReport.kept e V G a := by
  have positive : ∀ j, 0 ≤ observationLaw Γ ρ j :=
    fun j => (Complex.nonneg_iff.mp
      ((((QIT.Channel.idChannel _).prod Γ).applyState ρ).pos.diag_nonneg (i := j))).1
  have pos : 0 < law (observationLaw Γ ρ) (fun j => complete j.1 j.2) (complete a z) := by
    unfold law
    refine lt_of_lt_of_le (lt_of_le_of_ne (positive (a,z)) (Ne.symm nz)) ?_
    simpa only [if_pos rfl, if_true] using! single_le_sum
      (f := fun j => if complete j.1 j.2 = complete a z then observationLaw Γ ρ j else 0)
      (fun j _ => by split <;> simp [positive]) (mem_univ (a,z))
  unfold ReportLaw at reports'
  rw [reports'] at pos
  apply (complete_kept e V G a z).mp
  by_contra bad
  apply pos.ne'
  refine sum_eq_zero fun j _ => if_neg fun h => bad ?_
  rw [← h]
  exact (T.test_report e V G ord checks' j.1 j.2).2.2.2

variable {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
    {b n Δ m k : ℕ} {q : ℝ} (T : Test D b n Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (V : Masks k) (G : Edges n)
    (ord : T.ExactArrows G q) (checks' : T.ExactChecks (representatives e V) q)
    {γ : Fin k → ℝ} (p : Nomination.Trial D n → Coins m k → ℝ)
    (coins : T.CoinLaw e V γ p)
    (Γ : QIT.Channel B (Rows b n)) (ρ : QIT.State (PublicReport m k b n × B))
    (reports' : T.ReportLaw p Γ ρ)

include ord checks' reports'

theorem report_weights (J : Finset (Slot m k)) :
    law (observationLaw Γ ρ) (fun j => PublicReport.slots e V G j.1) J =
      ∑ t, ∑ c, if T.liveSlots e V t c = J then p t c else 0 := by
  have h := T.after_reports p Γ ρ reports' (PublicReport.slots e V G)
  simp only [complete_slots] at h
  rw [h, law, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun c _ => ?_
  rw [(T.test_report e V G ord checks' t c).2.1]

include coins in
theorem report_joint :
    law (observationLaw Γ ρ) (fun j => (PublicReport.erased e V G j.1,PublicReport.read (PublicReport.saved e V G j.1,j.2))) =
      law T.w (fun t => (T.V t,T.W t,T.O t)) := by
  let f := fun a : PublicReport m k b n =>
    (PublicReport.erased e V G a, (PublicReport.saved e V G a).1,
      (PublicReport.saved e V G a).2.1, (PublicReport.saved e V G a).2.2.1,
      (PublicReport.saved e V G a).2.2.2.2)
  have h := T.after_reports p Γ ρ reports' f
  have lhs (a : PublicReport m k b n) (z : Rows b n) :
      f (complete a z) = (PublicReport.erased e V G a, PublicReport.read (PublicReport.saved e V G a,z)) := by
    simp only [f, complete_erased, complete_saved]
    rfl
  have rhs (t : Nomination.Trial D n) (c : Coins m k) :
      f (T.reportAt t c) = (T.V t,T.W t,T.O t) := by
    obtain ⟨h₁,_,h₂,_⟩ := T.test_report e V G ord checks' t c
    simp only [f,h₁,h₂]
    rfl
  simp only [lhs, rhs] at h
  refine h.trans ?_
  funext z
  rw [law, law, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  by_cases he : (T.V t,T.W t,T.O t) = z <;> simp [he,coins.mass t]


end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.SupportedOutput -/
section
/-! # Outputs depend only on records of positive weight -/

namespace Noncomputability.Sampling
open Control ReferencePurity Finset
open scoped Matrix Kronecker
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- The report may be changed on any label that is absent from the joint
observation. Such a label has zero marginal weight and hence its entire
conditional block on the quantum reference vanishes. -/
theorem prepare_on_support {A B K V F Z : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
    (v : A → V) (k k' : A → K) (W : V → QIT.State F)
    (Γ : QIT.Channel B Z) (ρ : QIT.State (A × B))
    (agree : ∀ a z, observationLaw Γ ρ (a,z) ≠ 0 → k a = k' a) :
    prepareOutput v k W ρ = prepareOutput v k' W ρ := by
  obtain ⟨E, _, weights, blocks⟩ := coarse_blocks ρ id
  unfold prepareOutput
  apply congrArg (fun σ : QIT.State ((F × K) × B) => σ.reindex (Equiv.prodAssoc F K B))
  apply QIT.State.ext
  rw [prepare_blocks, prepare_blocks]
  refine sum_congr rfl fun a _ => ?_
  by_cases eq : k a = k' a
  · rw [eq]
  have zero (z) : observationLaw Γ ρ (a,z) = 0 := by
    by_contra ne
    exact eq (agree a z ne)
  have mass : (E.probs a : ℝ) = 0 := by
    rw [weights, sum_eq_single_of_mem a (mem_univ a)]
    · rw [id_eq, if_pos rfl, observation_fst Γ ρ a]
      exact sum_eq_zero fun z _ => zero z
    · intro i _ ne
      exact if_neg ne
  have empty : ReferencePurity.block ρ.matrix a a = 0 := by
    have h := blocks a
    rw [mass, zero_smul, sum_eq_single_of_mem a (mem_univ a)] at h
    · simpa using h.symm
    · intro i _ ne
      simp [ne]
  rw [empty, Matrix.kronecker_zero, Matrix.kronecker_zero]

end Noncomputability.Sampling
end

/- Noncomputability.ReindexRead -/
section
/-! # Relabelling the second register before reading or preparing -/

namespace Noncomputability.Sampling
open Finset

variable {A B C F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]
    (e : B ≃ C) (ρ : QIT.State (A × B))

private theorem restore_slice (M : QIT.CMatrix B) :
    (QIT.Channel.reindex e.symm).map (M.submatrix e.symm e.symm) = M := by
  ext i j : 1
  simp only [QIT.Channel.reindex, QIT.MatrixMap.ofReferenceIsometry_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp [QIT.ReferenceIsometry.ofEquiv, Equiv.eq_symm_apply]

theorem move_read (Φ : QIT.Channel B F) :
    ∃ Ψ : QIT.Channel C F,
      ((QIT.Channel.idChannel A).prod Ψ).applyState (ρ.reindex ((Equiv.refl A).prodCongr e)) =
        ((QIT.Channel.idChannel A).prod Φ).applyState ρ := by
  let Ψ := Φ.comp (QIT.Channel.reindex e.symm)
  refine ⟨Ψ, ?_⟩
  apply QIT.State.ext
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  let τ := ρ.reindex ((Equiv.refl A).prodCongr e)
  let M : QIT.CMatrix B := fun a b => ρ.matrix (i,a) (j,b)
  change QIT.MatrixMap.kron (QIT.Channel.idChannel A).map Ψ.map τ.matrix (i,x) (j,y) =
    QIT.MatrixMap.kron (QIT.Channel.idChannel A).map Φ.map ρ.matrix (i,x) (j,y)
  rw [QIT.MatrixMap.kron_idChannel_left_apply_slice, QIT.MatrixMap.kron_idChannel_left_apply_slice]
  change Φ.map ((QIT.Channel.reindex e.symm).map (M.submatrix e.symm e.symm)) x y = Φ.map M x y
  rw [restore_slice]

theorem move_prepare (W : A → QIT.State F) :
    (((QIT.Channel.prepare W).prod (QIT.Channel.idChannel C)).applyState
      (ρ.reindex ((Equiv.refl A).prodCongr e))).vonNeumann =
        (((QIT.Channel.prepare W).prod (QIT.Channel.idChannel B)).applyState ρ).vonNeumann := by
  let σ := ((QIT.Channel.prepare W).prod (QIT.Channel.idChannel B)).applyState ρ
  let τ := ρ.reindex ((Equiv.refl A).prodCongr e)
  have eq : ((QIT.Channel.prepare W).prod (QIT.Channel.idChannel C)).applyState τ =
      σ.reindex ((Equiv.refl F).prodCongr e) := by
    apply QIT.State.ext
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    change QIT.MatrixMap.kron (QIT.Channel.prepare W).map (QIT.Channel.idChannel C).map
      τ.matrix (i,x) (j,y) =
        QIT.MatrixMap.kron (QIT.Channel.prepare W).map (QIT.Channel.idChannel B).map
          ρ.matrix (i,e.symm x) (j,e.symm y)
    rw [QIT.MatrixMap.kron_idChannel_apply_slice, QIT.MatrixMap.kron_idChannel_apply_slice]
    rfl
  rw [eq, QIT.State.vonNeumann_reindex]

end Noncomputability.Sampling
end

/- Noncomputability.ComparisonRegisters -/
section
/-! # Entropy, joint readout, and hidden preparation labels from one input -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open PublicReport
open scoped ComplexOrder

namespace Test

variable {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
    {b n Δ m k : ℕ} {q : ℝ} (T : Test D b n Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (V : Masks k) (G : Edges n)
    (ord : T.ExactArrows G q) (checks' : T.ExactChecks (representatives e V) q)
    {γ : Fin k → ℝ} (p : Nomination.Trial D n → Coins m k → ℝ)
    (coins : T.CoinLaw e V γ p)
    (Γ : QIT.Channel B (Rows b n)) (ρ : QIT.State (PublicReport m k b n × B))
    (reports' : T.ReportLaw p Γ ρ)

include ord checks' coins reports'

/-- Only the joint observation law before comparison is needed. The
classical diagonal condition concerns the public reports. The reference
is allowed to carry arbitrary quantum correlations. -/
theorem comparison_registers
    (diag : ∀ i j, i ≠ j → ReferencePurity.block ρ.matrix i j = 0) :
    let C := PublicReport m k b n × B
    ∃ (σ : QIT.State (Arrays b n × Differences b n × C))
      (Φ : QIT.Channel (Differences b n × C) (Differences b n × Observed b n))
      (label : QIT.State (Finset (Slot m k) × Differences b n × C)),
      σ.vonNeumann = ρ.vonNeumann ∧
      (((QIT.Channel.idChannel (Arrays b n)).prod Φ).applyState σ).matrix =
        Matrix.diagonal (fun z => (law T.w (fun t => (T.V t,T.W t,T.O t)) z : ℂ)) ∧
      label.marginalB = σ.marginalB ∧
      (∀ J, (label.marginalA.matrix J J).re =
        ∑ t, ∑ c, if T.liveSlots e V t c = J then p t c else 0) ∧
      (((QIT.Channel.prepare (fun J => freshWords J b)).prod
        (QIT.Channel.idChannel (Differences b n × C))).applyState label).vonNeumann =
        (PublicReport.run e V G ρ).vonNeumann := by
  intro C
  let v := PublicReport.erased (b := b) e V G
  let l := PublicReport.slots (b := b) e V G
  let k' := PublicReport.saved (b := b) e V G
  let s := splitOutput v k' ρ
  let t := splitOutput l k' ρ
  let f := Equiv.prodAssoc (Differences b n) (PublicReport m k b n) B
  obtain ⟨Φ,hΦ⟩ := split_observed v k' Γ ρ PublicReport.read
  obtain ⟨Ψ,read_eq⟩ := move_read f s Φ
  refine ⟨s.reindex ((Equiv.refl _).prodCongr f), Ψ,
    t.reindex ((Equiv.refl _).prodCongr f), ?_, ?_, ?_, ?_, ?_⟩
  · rw [QIT.State.vonNeumann_reindex]
    exact split_entropy v k' ρ (saved_injective e V G) diag
  · rw [read_eq]
    refine hΦ.trans ?_
    rw [show law (observationLaw Γ ρ) (fun j => (v j.1,PublicReport.read (k' j.1,j.2))) =
        law T.w (fun t => (T.V t,T.W t,T.O t)) from
      T.report_joint e V G ord checks' p coins Γ ρ reports']
  · change t.marginalB.reindex f = s.marginalB.reindex f
    exact congrArg (fun u => QIT.State.reindex u f)
      ((split_kept l k' ρ).trans (split_kept v k' ρ).symm)
  · intro J
    rw [QIT.State.marginalA_reindex_prodCongr, QIT.State.reindex_refl]
    exact (split_weights l k' Γ ρ J).trans
      (T.report_weights e V G ord checks' p Γ ρ reports' J)
  · haveI : Nonempty B := by
      obtain ⟨a,b'⟩ := ρ.nonempty
      exact ⟨b'⟩
    rw [move_prepare f t, show t = splitOutput l k' ρ from rfl, split_prepare]
    exact congrArg QIT.State.vonNeumann
      (prepare_on_support l k' (PublicReport.kept e V G) (fun J => freshWords J b) Γ ρ
        (T.report_support e V G ord checks' p Γ ρ reports'))


end Test

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ArrayWithTables -/
section
/-! # Independent uniform tables for an arbitrary joint array law -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private theorem independent_table {H X Z : Type} [Fintype H] [Fintype X]
    [Nonempty H] [DecidableEq H] [DecidableEq Z] (q : X → ℝ) (one : ∑ x, q x = 1)
    (f : X → Z) (a : Z) (y : H) :
    let u := fun z : H × X => (Fintype.card H : ℝ)⁻¹ * q z.2
    law u (fun z => (z.1, f z.2)) (y,a) =
      law u Prod.fst y * law u (fun z => f z.2) a := by
  intro u
  let r := (Fintype.card H : ℝ)⁻¹
  let s := ∑ x, if f x = a then r * q x else 0
  have joint : law u (fun z => (z.1, f z.2)) (y,a) = s := by
    rw [law, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : f x = a <;> simp [h, u, r]
  have left : law u Prod.fst y = r := by
    rw [law, Fintype.sum_prod_type, sum_comm]
    simp [u, r, ← mul_sum, one]
  have right : law u (fun z => f z.2) a = (Fintype.card H : ℝ) * s := by
    rw [law, Fintype.sum_prod_type]
    simp [u, s, r]
  rw [joint, left, right, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Drawing the hash tables independently preserves the full joint law.
The two arrays themselves may have arbitrary correlations. -/
theorem array_with_tables {b n : ℕ} (q : Arrays b n → ℝ) (nn : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) :
    ∃ A : ArraySource (Tables b n × Arrays b n) b n,
      A.h = Prod.fst ∧ A.X = (fun z => z.2.1) ∧ A.Y = (fun z => z.2.2) ∧
      A.base = (fun z => (Fintype.card (Tables b n) : ℝ)⁻¹ * q z.2) ∧
      law A.base (fun i => (A.X i,A.Y i)) = q := by
  letI := Switching.hash_nonempty b
  have mass : (Fintype.card (Tables b n) : ℝ) * (Fintype.card (Tables b n) : ℝ)⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  refine ⟨{ base := fun z => (Fintype.card (Tables b n) : ℝ)⁻¹ * q z.2
            h := Prod.fst
            X := fun z => z.2.1
            Y := fun z => z.2.2
            pos := fun z => mul_nonneg (by positivity) (nn _)
            one := ?_
            hx := fun a y => independent_table q one Prod.fst a y
            hy := fun a y => independent_table q one Prod.snd a y },
    rfl, rfl, rfl, rfl, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, one, mul_one, sum_const, card_univ, nsmul_eq_mul]
    exact mass
  · funext a
    change law (fun z : Tables b n × Arrays b n =>
      (Fintype.card (Tables b n) : ℝ)⁻¹ * q z.2) Prod.snd a = q a
    rw [law, Fintype.sum_prod_type]
    simp only [Fintype.sum_ite_eq', sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mass,
      one_mul]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ReportInput -/
section
/-! # The converse registers from a state before comparison -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b : ℕ} {p F : ℝ}

/-- Keep the Bell plan's geometry, comparison probabilities and reference
loss. Replace its paired source by the joint law of the measured input.
No independence of the two arrays or of distinct uses is assumed. -/
theorem readout_of_reports {L : PermutationTest} (r : BellPlan m k Δ b p F)
    (h : OfferGraph r.n Δ) (used : r.Uses h)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (g : Fin L.generators → Fin k) (reps : Fin L.queries → Option (Fin k))
    (covers : r.R.Covers L g reps) (sites : r.V = Repair.repSet L reps)
    {u ξ S : ℝ} (a : ReportInput L r reps u ξ S) :
    Nonempty (ReadoutBlock L m k Δ b p u F ξ S) := by
  letI := r.fd
  letI := r.fd₀
  letI := a.fa
  letI := a.da
  letI := a.fb
  letI := a.db
  obtain ⟨edges,checked,⟨A₀,_,test,_,_,_,_⟩,_,bias⟩ := used
  obtain ⟨A,ah,ax,ay,abase,arrays⟩ := array_with_tables a.q a.nn a.one
  let T := h.test A p r.markRate
  have pos : ∀ i, r.markRate i ∈ Set.Icc (0:ℝ) 1 :=
    OfferGraph.mark_range (fun i => (r.e.symm i).2)
  have valid : T.Valid (p^5) (p/2) := h.valid A p r.markRate r.valid.even hp adm pos
  have ord : T.ExactArrows r.G (p^5) := by
    rw [← edges]
    exact h.exact_arrows A p r.markRate
  have eq : T.ExactChecks (representatives r.e r.V) (p^5) := by
    change T.ExactChecks r.S _
    rw [← checked]
    exact h.exact_checks A p r.markRate
  have left : T.p = r.T.p := by rw [test]; rfl
  have right : T.r = r.T.r := by rw [test]; rfl
  let P := T.productCoins (m := m) r.V r.γ
  have coins : T.CoinLaw r.e r.V r.γ P := T.product_coins valid r.e r.V r.γ bias
  have obs : T.ReportLaw P a.Γ a.ρ := by
    unfold Test.ReportLaw
    rw [a.observed]
    unfold BellPlan.publicLaw BellPlan.reportMass P Test.productCoins Test.w Test.reportAt
    rw [← left, ← right]
    simp only [T, OfferGraph.test, ah, ax, ay, abase]
  obtain ⟨σ,Φ,label,start,joint,kept,weights,final⟩ :=
    T.comparison_registers r.e r.V r.G ord eq P coins a.Γ a.ρ obs a.diag
  have lawA : law T.base (fun i => (T.X i,T.Y i)) = a.q := arrays
  refine ⟨{
    n := r.n, e := r.e
    D := Tables b r.n × Arrays b r.n, D₀ := r.D₀
    T := T, U := r.U, valid := valid, single := r.single, identity := r.identity
    R := r.R, g := g, reps := reps, covers := covers, cycles := r.cycles
    H := r.H, types := r.types, outdeg := r.outdeg, indeg := r.indeg
    G := r.G, copies := r.copies, ordinary := ord, reference := r.reference
    checks := by rw [← sites]; exact eq
    binary := h.binary_second A p r.markRate
    left := by rw [left]; exact r.left
    right := by rw [right]; exact r.right
    first := r.first, γ := r.γ
    rate := by rw [← sites]; exact r.rate
    bias := by
      rw [← sites]
      intro i hi
      refine ⟨?_, (bias i hi).2⟩
      rw [r.rate i hi, r.initial, r.other, Repair.firstWidth, Repair.secondWidth]
      have hpos := hp.1
      have hmax := hp.2
      have lo : 0 ≤ rawRate p * Repair.rate p i := by unfold rawRate Repair.rate; positivity
      have lo' : 0 ≤ p * Repair.rate p i := by unfold Repair.rate; positivity
      have better : rawRate p ≤ 1/1000 := by unfold rawRate; norm_num; linarith
      linarith
    X := a.X, size := a.size
    tests := by rw [lawA]; exact a.tests
    A := a.A, δ := a.δ, measure := a.measure
    deletion := by rw [lawA]; exact a.deletion
    B := PublicReport m k b r.n × a.B, ρ := σ
    start := a.start.trans start.symm
    Φ := Φ, joint := joint, P := P
    coins := by rw [← sites]; exact coins
    I := Finset (Slot m k), label := label, kept := kept, live := id
    weights := ?_
    final := ?_ }⟩
  · intro J
    rw [← sites]
    simpa using weights J
  · rw [lawA]
    change ReplacementBlock _ _ _ (((QIT.Channel.prepare (fun J => freshWords J b)).prod
      (QIT.Channel.idChannel _)).applyState label).vonNeumann _ _
    rw [final]
    exact a.final


end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ReportRun -/
section
/-! # A lower bound on the pre-comparison entropy suffices -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b : ℕ} {p F : ℝ}

/-- The three sampling bounds are monotone in the excess. Absorb any
surplus entropy into that parameter before applying the converse. -/
theorem readout_of_run {L : PermutationTest} (r : BellPlan m k Δ b p F)
    (h : OfferGraph r.n Δ) (used : r.Uses h)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (g : Fin L.generators → Fin k) (reps : Fin L.queries → Option (Fin k))
    (covers : r.R.Covers L g reps) (sites : r.V = Repair.repSet L reps)
    {q : Arrays b r.n → ℝ} {X u ξ S : ℝ}
    (size : 8*(r.n:ℝ) ≤ X) (tests : Tests q (rawRate p) (rawRate p) p ((18*17090328+132)*X))
    (a : ReportRun L r reps q X u ξ S) :
    Nonempty (ReadoutBlock L m k Δ b p u F ξ S) := by
  letI := a.fa
  letI := a.da
  letI := a.fb
  letI := a.db
  let Y := a.ρ.vonNeumann - (m+1:ℝ)*u + 246*r.n + quantumLoss p a.δ
  have le : X ≤ Y := by unfold Y; linarith [a.start]
  have cost : (18*17090328+132)*X ≤ (18*17090328+132)*Y :=
    mul_le_mul_of_nonneg_left le (by norm_num)
  obtain ⟨nn,one,hx,hy,hxy⟩ := tests
  apply readout_of_reports r h used hp adm g reps covers sites
  exact {
    q := q, nn := nn, one := one, X := Y, size := size.trans le
    tests := ⟨nn, one, hx.trans cost, hy.trans cost, hxy.trans cost⟩
    A := a.A, δ := a.δ, measure := a.measure, deletion := a.deletion
    B := a.B, ρ := a.ρ, diag := a.diag, start := by unfold Y; ring
    Γ := a.Γ, observed := a.observed, final := a.final }


end Noncomputability.Sampling.Pivot
end

/- Noncomputability.GivenRules -/
section
/-! # Conditional Shannon inequalities for deterministic observations

All observables are evaluated on the same finite probability space.
They can be correlated, and samples of weight zero are allowed.
-/

namespace Noncomputability.Sampling
open Control Finset

variable {Ω A B C D : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (w : Ω → ℝ) (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1)

include pos one

/-- Apply the shared-information inequality to the law of the three
observations, so the two pairs together recover the entire sample. -/
private theorem triple (X : Ω → A) (Y : Ω → B) (W : Ω → C) :
    bits (law w W) + bits (law w (fun u => (W u,X u,Y u))) ≤
      bits (law w (fun u => (W u,X u))) + bits (law w (fun u => (W u,Y u))) := by
  let t := fun u => (W u,X u,Y u)
  have nonneg (z) : 0 ≤ law w t z :=
    sum_nonneg fun u _ => by split <;> simp [pos]
  have mass : ∑ z, law w t z = 1 := by
    unfold law
    rw [sum_comm]
    simpa using one
  have h := shared_info (law w t) nonneg mass
    (fun z => (z.1,z.2.1)) (fun z => (z.1,z.2.2)) Prod.fst Prod.fst Prod.fst
    (fun _ => rfl) (fun _ => rfl) (by
      intro x y e
      obtain ⟨left,right⟩ := Prod.mk.inj e
      exact Prod.ext (Prod.mk.inj left).1
        (Prod.ext (Prod.mk.inj left).2 (Prod.mk.inj right).2))
  simp only [observe_twice] at h
  exact h

/-- X and Y each determine Z, and together determine T. -/
private theorem common (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (T : Ω → D)
    (left : ∀ u v, X u = X v → Z u = Z v)
    (right : ∀ u v, Y u = Y v → Z u = Z v)
    (joint : ∀ u v, X u = X v → Y u = Y v → T u = T v) :
    bits (law w Z) + bits (law w T) ≤ bits (law w X) + bits (law w Y) := by
  have hx := determined_bits w pos one (fun u => (Z u,X u)) X
    (fun u v h => Prod.ext (left u v h) h)
  have hy := determined_bits w pos one (fun u => (Z u,Y u)) Y
    (fun u v h => Prod.ext (right u v h) h)
  have ht := determined_bits w pos one T (fun u => (Z u,X u,Y u)) (by
    intro u v h
    obtain ⟨x,y⟩ := Prod.mk.inj (Prod.mk.inj h).2
    exact joint u v x y)
  exact (add_le_add le_rfl ht).trans ((triple w pos one X Y Z).trans (add_le_add hx hy))

/-- More conditioning information and a deterministic decoding can only
decrease conditional entropy. -/
theorem given_le (X : Ω → A) (W : Ω → B) (Y : Ω → C) (Z : Ω → D)
    (more : ∀ u v, W u = W v → Z u = Z v)
    (get : ∀ u v, W u = W v → Y u = Y v → X u = X v) :
    given w X W ≤ given w Y Z := by
  have h := common w pos one W (fun u => (Z u,Y u)) Z (fun u => (W u,X u)) more
    (fun _ _ e => (Prod.mk.inj e).1)
    (fun u v e d => Prod.ext e (get u v e (Prod.mk.inj d).2))
  unfold given
  linarith only [h]

theorem given_pair (X : Ω → A) (Y : Ω → B) (W : Ω → C) :
    given w (fun u => (X u,Y u)) W ≤ given w X W + given w Y W := by
  unfold given
  linarith only [triple w pos one X Y W]

theorem given_bits (X : Ω → A) (W : Ω → B) :
    given w X W ≤ bits (law w X) := by
  unfold given
  linarith only [observed_pair w pos one W X]

/-- The two-predictor inequality (A4). The shared information of the
predictors and the two residual entropies control the uncertainty in X. -/
theorem two_predictors (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (W : Ω → D) :
    given w X W ≤ given w Y W + given w Z W - given w (fun u => (Y u,Z u)) W +
      given w X (fun u => (W u,Y u)) + given w X (fun u => (W u,Z u)) := by
  have h := common w pos one (fun u => ((W u,Y u),X u)) (fun u => ((W u,Z u),X u))
    (fun u => (W u,X u)) (fun u => (W u,Y u,Z u))
    (fun _ _ e => Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.mk.inj e).2)
    (fun _ _ e => Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.mk.inj e).2)
    (by
      intro u v e d
      obtain ⟨hw,hy⟩ := Prod.mk.inj (Prod.mk.inj e).1
      exact Prod.ext hw (Prod.ext hy (Prod.mk.inj (Prod.mk.inj d).1).2))
  unfold given
  linarith only [h]

end Noncomputability.Sampling
end

/- Noncomputability.RetainUnion -/
section
/-! # Combining padded subtuples without transmitting a mask -/

namespace Noncomputability.Sampling
open Survival Finset

variable {b n : ℕ}

/-- The union can be read directly from two padded observations. At each
coordinate take the first value unless it is zero. -/
theorem retain_union_eq (x y : Rows b n) (A B C D : Finset (Fin n))
    (ha : retain x A = retain y C) (hb : retain x B = retain y D) :
    retain x (A ∪ B) = retain y (C ∪ D) := by
  have join (z : Rows b n) (U V : Finset (Fin n)) (i) :
      retain z (U ∪ V) i = if retain z U i = 0 then retain z V i else retain z U i := by
    by_cases hu : i ∈ U <;> by_cases hv : i ∈ V <;> simp [retain, hu, hv]
  funext i
  rw [join,join,ha,hb]

theorem retain_subset_eq (x y : Rows b n) (A B T : Finset (Fin n))
    (l : T ⊆ A) (r : T ⊆ B) (same : retain x A = retain y B) :
    retain x T = retain y T := by
  funext i
  by_cases hi : i ∈ T
  · simpa [retain, hi, l hi, r hi] using congrFun same i
  · simp [retain, hi]

end Noncomputability.Sampling
end

/- Noncomputability.GivenCombine -/
section
/-! # Joint recovery and discarding side information -/

namespace Noncomputability.Sampling
open Control Survival Finset

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (w : Ω → ℝ) (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1)

include pos one

/-- Any reconstruction from the message and the side information
bounds the original entropy by their joint entropy. -/
theorem recover_bits (X : Ω → A) (Y : Ω → B) (W : Ω → C)
    (get : ∀ u v, W u = W v → Y u = Y v → X u = X v) :
    bits (law w X) ≤ bits (law w W) + given w Y W := by
  unfold given
  rw [add_sub_cancel]
  exact determined_bits w pos one _ _ fun u v h => get u v (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- The cost of forgetting auxiliary randomness is bounded by its entropy. -/
theorem forget_aux (X : Ω → A) (W : Ω → B) (R : Ω → C) :
    given w X W ≤ given w X (fun u => (W u,R u)) + bits (law w R) := by
  have inc := determined_bits w pos one (fun u => (W u, X u)) (fun u => ((W u,R u), X u))
    (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2)
  have sub := observed_pair w pos one W R
  unfold given
  linarith only [inc,sub]

/-- Conditional entropy of the union of two data-dependent tuples.
The two sets can overlap and need not be known to the receiver. -/
theorem given_union {b n : ℕ} (X : Ω → Rows b n) (S T : Ω → Finset (Fin n)) (W : Ω → A) :
    given w (fun u => retain (X u) (S u ∪ T u)) W ≤
      given w (fun u => retain (X u) (S u)) W + given w (fun u => retain (X u) (T u)) W := by
  refine le_trans ?_ (given_pair w pos one _ _ W)
  apply given_le w pos one
  · exact fun _ _ e => e
  intro u v _ h
  exact retain_union_eq _ _ _ _ _ _ (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- A receiver holding the tuple on S and the side information can
reconstruct the whole array by reading the two additional masks. -/
theorem cover_bits {b n : ℕ} (Y : Ω → Rows b n) (S A B : Ω → Finset (Fin n))
    (W : Ω → C) (cover : ∀ u, S u ∪ (A u ∪ B u) = univ)
    (seen : ∀ u v, W u = W v → retain (Y u) (S u) = retain (Y v) (S v)) :
    bits (law w Y) ≤ bits (law w W) +
      given w (fun u => (retain (Y u) (A u),retain (Y u) (B u))) W := by
  apply recover_bits w pos one
  intro u v h hv
  have e := retain_union_eq _ _ _ _ _ _ (seen u v h)
    (retain_union_eq _ _ _ _ _ _ (Prod.mk.inj hv).1 (Prod.mk.inj hv).2)
  have full (x : Rows b n) : retain x univ = x := by funext i; simp [retain]
  rwa [cover,cover,full,full] at e

end Noncomputability.Sampling
end

/- Noncomputability.GivenWidth -/
section
/-! # Entropy of an adaptively selected tuple -/
namespace Noncomputability.Sampling
open Nonadditivity Control Survival Sharing Finset

private theorem bits_le_log {I : Type} [Fintype I] [Nonempty I] (q : I → ℝ)
    (pos : ∀ i, 0 ≤ q i) (one : ∑ i, q i = 1) :
    bits q ≤ QIT.log2 (Fintype.card I) := by
  rw [QIT.log2, le_div_iff₀ (Real.log_pos one_lt_two), bits, FlagEntropy.shannon_bits_to_nats]
  exact Entropy.shannon_le_log_card q pos one

/-- The entropy contribution of a row, including a row of mass zero. -/
private theorem row_bound {I : Type} [Fintype I] [Nonempty I] (q : I → ℝ)
    (pos : ∀ i, 0 ≤ q i) (m : ℝ) (mass : ∑ i, q i = m) :
    -(∑ i, QIT.xlog2 (q i)) ≤ -QIT.xlog2 m + m * QIT.log2 (Fintype.card I) := by
  have hm : 0 ≤ m := mass ▸ sum_nonneg (s := univ) fun i _ => pos i
  by_cases hz : m = 0
  · have zero (i) : q i = 0 := le_antisymm
      ((single_le_sum (fun j _ => pos j) (mem_univ i)).trans_eq (mass.trans hz)) (pos i)
    simp [zero, hz, QIT.xlog2]
  let r (i) := q i / m
  have one : ∑ i, r i = 1 := by unfold r; rw [← sum_div, mass, div_self hz]
  have bound := bits_le_log r (fun i => div_nonneg (pos i) hm) one
  have term (i) : QIT.xlog2 (q i) = m * QIT.xlog2 (r i) + q i * QIT.log2 m := by
    by_cases h : q i = 0
    · simp [r, h, QIT.xlog2]
    simp only [QIT.xlog2, r, if_neg h, if_neg (div_ne_zero h hz), QIT.log2,
      Real.log_div h hz]
    rw [← mul_assoc, mul_div_cancel₀ _ hz]
    ring
  rw [show QIT.xlog2 m = m * QIT.log2 m from if_neg hz]
  simp_rw [term]
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, mass]
  unfold bits at bound
  linarith only [mul_le_mul_of_nonneg_left bound hm]

variable {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1)

include pos one

/-- An observation given a label can be coded in a different alphabet
for each label. The entropy bound averages the logarithms of their sizes. -/
theorem given_alphabet {I : Type} [Fintype I] [DecidableEq I] (f : Ω → I) (g : Ω → W)
    (A : W → Type) [∀ y, Fintype (A y)] [∀ y, Nonempty (A y)]
    (encode : ∀ ω, A (g ω)) (decode : ∀ y, A y → I)
    (ok : ∀ ω, decode (g ω) (encode ω) = f ω) :
    given w f g ≤ ∑ ω, w ω * QIT.log2 (Fintype.card (A (g ω))) := by
  classical
  let c (ω) : Sigma A := ⟨g ω, encode ω⟩
  let d (z : Sigma A) := (z.1, decode z.1 z.2)
  have recover (ω) : d (c ω) = (g ω, f ω) := Prod.ext rfl (ok ω)
  have bound := determined_bits w pos one (fun ω => (g ω, f ω)) c
    (fun x y eq => (recover x).symm.trans ((congrArg d eq).trans (recover y)))
  let q := law w c
  have marginal (y) : ∑ a : A y, q ⟨y,a⟩ = law w g y := by
    have h : law q Sigma.fst = law w g := observe_twice w c Sigma.fst
    rw [← h, law, Fintype.sum_sigma]
    rw [sum_eq_single_of_mem y (mem_univ _)]
    · simp
    · intro z _ hz
      simp [hz]
  have row (y) := row_bound (fun a : A y => q ⟨y,a⟩)
    (fun _ => sum_nonneg fun ω _ => ite_nonneg (pos ω) le_rfl) _ (marginal y)
  have avg : ∑ y, law w g y * QIT.log2 (Fintype.card (A y)) =
      ∑ ω, w ω * QIT.log2 (Fintype.card (A (g ω))) := by
    simp only [law, sum_mul]
    rw [sum_comm]
    simp
  refine (sub_le_iff_le_add'.mpr ?_)
  refine bound.trans ?_
  change bits q ≤ _
  unfold bits
  rw [Fintype.sum_sigma, ← sum_neg_distrib, ← avg]
  simpa only [sum_add_distrib, sum_neg_distrib] using sum_le_sum (s := univ) fun y _ => row y

/-- Any mask on n positions has at most n bits of entropy. -/
theorem mask_bits (S : Ω → Finset (Fin n)) : bits (law w S) ≤ (n : ℝ) := by
  have mass : ∑ T, law w S T = 1 := by
    unfold law
    rw [sum_comm]
    simpa using one
  refine (bits_le_log (law w S) (fun _ => sum_nonneg fun ω _ =>
    ite_nonneg (pos ω) le_rfl) mass).trans_eq ?_
  rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, QIT.log2,
    Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- Once the mask is known, only its retained words need to be encoded. -/
theorem given_width (X : Ω → Rows b n) (S : Ω → Finset (Fin n)) (g : Ω → W)
    (fixed : ∀ α β, g α = g β → S α = S β) :
    given w (fun ω => retain (X ω) (S ω)) g ≤ ∑ ω, w ω * ((S ω).card * (b : ℝ)) := by
  classical
  let T (y : W) := if h : ∃ ω, g ω = y then S h.choose else ∅
  have eq (ω) : T (g ω) = S ω := by
    have h : ∃ α, g α = g ω := ⟨ω,rfl⟩
    rw [show T (g ω) = _ from dif_pos h]
    exact fixed _ _ h.choose_spec
  let A (y : W) := ↥(T y) → Word b
  let encode (ω) : A (g ω) := fun i => X ω i.val
  let decode (y : W) (z : A y) : Rows b n := fun i => if hi : i ∈ T y then z ⟨i,hi⟩ else 0
  have ok (ω) : decode (g ω) (encode ω) = retain (X ω) (S ω) := by
    funext i
    simp [decode, encode, retain, eq]
  refine (given_alphabet w pos one _ g A encode decode ok).trans_eq ?_
  refine sum_congr rfl fun ω _ => congrArg (w ω * ·) ?_
  have size : (Fintype.card (A (g ω)) : ℝ) = (2 : ℝ) ^ (b * (S ω).card) := by
    simp [A, Word, ZMod.card, eq, pow_mul]
  rw [size, QIT.log2, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne',
    Nat.cast_mul, mul_comm]

/-- Without the mask, describing it adds at most n bits. -/
theorem retain_bits (X : Ω → Rows b n) (S : Ω → Finset (Fin n)) :
    bits (law w (fun ω => retain (X ω) (S ω))) ≤
      (n : ℝ) + ∑ ω, w ω * ((S ω).card * (b : ℝ)) := by
  let Y (ω) := retain (X ω) (S ω)
  have joint := determined_bits w pos one Y (fun ω => (S ω, Y ω))
    (fun _ _ h => congrArg Prod.snd h)
  have cond := given_width w pos one X S S (fun _ _ h => h)
  exact joint.trans ((sub_le_iff_le_add'.mp cond).trans
    (add_le_add_left (mask_bits w pos one S) _))

end Noncomputability.Sampling
end

/- Noncomputability.SeparatedEquality -/
section
/-! # Equal symbols separated from their matched partners -/

namespace Noncomputability.Sampling
open Control Finset

/-- The symbols on J are recoverable from the first array on its matched
preimage. When the two sets are disjoint, only the other coordinates and
the two masks must still be supplied to recover the first array. -/
theorem separated_equality {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (π : Rule b n) (K : ℝ) (h : Routes q π K)
    (J : Arrays b n → Masks n) (equal : ∀ z, ∀ i ∈ J z, z.1 i = z.2 i)
    (apart : ∀ z, ∀ i ∈ J z, (π z).symm i ∉ J z) :
    volume q J ≤ K + ((n : ℝ)*b - bits (law q Prod.fst)) + 2*n := by
  let T (z) := (J z).image (π z).symm
  let C (z) := (T z ∪ J z)ᶜ
  let X (z : Arrays b n) := retain z.1 (T z)
  let Y (z : Arrays b n) := retain z.2 (J z)
  let M (z) := (T z,J z)
  let W (z) := (X z,M z)
  have predict : given q (fun z => retain z.1 (J z)) W ≤ K := by
    have same : (fun z => retain z.1 (J z)) = Y := by
      funext z i
      by_cases hi : i ∈ J z
      · simp [Y, retain, hi, equal z i hi]
      · simp [Y, retain, hi]
    rw [same]
    have nn : 0 ≤ given q X (fun z => (Y z,M z)) := by
      rw [given, sub_nonneg]
      exact determined_bits q pos one _ _ (fun _ _ e => (Prod.mk.inj e).1)
    have identity : law q id = q := by
      funext z
      unfold law
      rw [sum_eq_single_of_mem z (mem_univ _)]
      · exact if_pos rfl
      · exact fun _ _ hz => if_neg hz
    exact (le_add_of_nonneg_left nn).trans (h _ q id pos one identity J)
  have side : bits (law q W) ≤ (n : ℝ) + n + volume q T := by
    have masks := (observed_pair q pos one T J).trans
      (add_le_add (mask_bits q pos one T) (mask_bits q pos one J))
    have width := given_width q pos one Prod.fst T M (fun _ _ e => (Prod.mk.inj e).1)
    exact (recover_bits q pos one W X M (fun _ _ em ex => Prod.ext ex em)).trans
      (add_le_add masks width)
  have cost := given_width q pos one Prod.fst C W (by
    intro z v e
    obtain ⟨ht,hj⟩ := Prod.mk.inj (Prod.mk.inj e).2
    unfold C
    rw [ht,hj])
  have cover := cover_bits q pos one Prod.fst T J C W
    (fun z => by rw [← union_assoc]; exact union_compl _) (fun _ _ e => (Prod.mk.inj e).1)
  have recover : bits (law q Prod.fst) ≤ (n : ℝ) + n + volume q T + (K + volume q C) :=
    cover.trans (add_le_add side
      ((given_pair q pos one _ _ W).trans (add_le_add predict cost)))
  have count (z) : ((T z).card : ℝ) + (J z).card + (C z).card = n := by
    have disj : Disjoint (T z) (J z) := by
      refine disjoint_left.mpr fun i hi => ?_
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact apart z j hj
    rw [← Nat.cast_add, ← Nat.cast_add, ← card_union_of_disjoint disj]
    unfold C
    rw [card_add_card_compl, Fintype.card_fin]
  have total : volume q T + volume q J + volume q C = (n : ℝ)*b := by
    unfold volume
    rw [← sum_add_distrib, ← sum_add_distrib]
    simp only [← mul_add, ← add_mul, count, ← sum_mul, one, one_mul]
  linarith only [recover, total]

end Noncomputability.Sampling
end

/- Noncomputability.FalsePositives -/
section
/-! # A deterministic estimate for false positives in (13) -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192

/-- A permutation admits a separated subset of at least one third
of its moved equalities. Use this subset in the adaptive guarantee.
The selection may depend on both arrays. -/
theorem moved_equal_bound {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (π : Rule b n) (K : ℝ) (h : Routes q π K) :
    volume q (movedEqual π) ≤ 3 * (K + ((n : ℝ)*b - bits (law q Prod.fst)) + 2*n) := by
  have select (z : Arrays b n) := Repair.select_moved (π z) (movedEqual π z)
    (fun _ hi => (mem_filter.mp hi).2.2)
  choose J sub size disj using select
  have eq (z) (i) (hi : i ∈ J z) : z.1 i = z.2 i := (mem_filter.mp (sub z hi)).2.1
  have bound := separated_equality q pos one π K h J eq disj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 3))
  unfold volume
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm (3:ℝ) (q z), ← mul_assoc (3:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast size z) (by positivity)) (pos z)

/-- Both costs hold for the same rule. The second bound applies before
any choice of representative types or type repair. -/
theorem matched_reliable {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (K D : ℝ) (h : Matched q K)
    (dx : (n : ℝ)*b - bits (law q Prod.fst) ≤ D) :
    Reliable q K (3 * (K + D + 2*n)) := by
  obtain ⟨π,ok⟩ := h
  exact ⟨π,ok,(moved_equal_bound q pos one π K ok).trans (by linarith only [dx])⟩

end Noncomputability.Sampling
end

/- Noncomputability.HashTransitive -/
section
/-! # Transitivity of input changes on surjective binary hashes -/

namespace Noncomputability.Switching
open Sharing

variable {b : ℕ}

/-- Split the input into the hash value and a vector in the kernel. -/
private theorem hash_coordinates (f : Hash b) :
    ∃ e : (Word (b/2) × ↥(f.val.ker)) ≃ₗ[ZMod 2] Word b, ∀ z, f.val (e z) = z.1 := by
  obtain ⟨s,hs⟩ := f.val.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.property)
  have section_eq (y) : f.val (s y) = y := LinearMap.congr_fun hs y
  let L := s.coprod f.val.ker.subtype
  have first (z) : f.val (L z) = z.1 := by
    change f.val (s z.1 + z.2.val) = z.1
    rw [map_add, section_eq, LinearMap.mem_ker.mp z.2.property, add_zero]
  have inj : Function.Injective L := by
    intro x y h
    have eq : x.1 = y.1 := (first x).symm.trans ((congrArg f.val h).trans (first y))
    change s x.1 + x.2.val = s y.1 + y.2.val at h
    rw [eq] at h
    exact Prod.ext eq (Subtype.ext (add_left_cancel h))
  have onto : Function.Surjective L := by
    intro x
    have mem : x - s (f.val x) ∈ f.val.ker := by
      rw [LinearMap.mem_ker, map_sub, section_eq, sub_self]
    exact ⟨(f.val x, ⟨x - s (f.val x),mem⟩), add_sub_cancel _ _⟩
  exact ⟨LinearEquiv.ofBijective L ⟨inj,onto⟩, first⟩

/-- All surjective hashes onto the same word space lie in one orbit
under invertible changes of the input. -/
theorem hash_transitive (f g : Hash b) :
    ∃ e : Word b ≃ₗ[ZMod 2] Word b, ∀ x, f.map (e x) = g.map x := by
  obtain ⟨F,hF⟩ := hash_coordinates f
  obtain ⟨G,hG⟩ := hash_coordinates g
  have dim : Module.finrank (ZMod 2) g.val.ker = Module.finrank (ZMod 2) f.val.ker := by
    have h := g.val.finrank_range_add_finrank_ker.trans
      f.val.finrank_range_add_finrank_ker.symm
    rw [LinearMap.range_eq_top.mpr g.property, LinearMap.range_eq_top.mpr f.property] at h
    exact Nat.add_left_cancel h
  let K := LinearEquiv.ofFinrankEq _ _ dim
  let P := (LinearEquiv.refl (ZMod 2) (Word (b/2))).prodCongr K
  refine ⟨G.symm.trans (P.trans F), fun x => ?_⟩
  change f.val (F (P (G.symm x))) = g.val x
  rw [hF, ← G.apply_symm_apply x, hG, G.symm_apply_apply]
  rfl

end Noncomputability.Switching
end

/- Noncomputability.HashPair -/
section
/-! # Averaging a complementary pair of binary hashes -/

noncomputable section
namespace Noncomputability.Switching
open Sharing Finset

/-- At even width the two coordinate halves give full-rank hashes
whose combined output determines the entire word. -/
theorem hash_pair (b : ℕ) (even : 2 ∣ b) :
    ∃ f g : Hash b, ∀ x y, f.map x = f.map y → g.map x = g.map y → x = y := by
  have width : b/2 + b/2 = b := by omega
  let idx : (Fin (b/2) ⊕ Fin (b/2)) ≃ Fin b := finSumFinEquiv.trans (finCongr width)
  let left : Word b →ₗ[ZMod 2] Word (b/2) :=
    { toFun := fun x i => x (idx (.inl i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let right : Word b →ₗ[ZMod 2] Word (b/2) :=
    { toFun := fun x i => x (idx (.inr i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hl : Function.Surjective left := by
    intro y
    refine ⟨fun i => Sum.elim y (fun _ => 0) (idx.symm i), ?_⟩
    funext i
    change Sum.elim y (fun _ => 0) (idx.symm (idx (.inl i))) = _
    rw [idx.symm_apply_apply]
    rfl
  have hr : Function.Surjective right := by
    intro y
    refine ⟨fun i => Sum.elim (fun _ => 0) y (idx.symm i), ?_⟩
    funext i
    change Sum.elim (fun _ => 0) y (idx.symm (idx (.inr i))) = _
    rw [idx.symm_apply_apply]
    rfl
  refine ⟨⟨left,hl⟩, ⟨right,hr⟩, ?_⟩
  intro x y hx hy
  funext i
  obtain ⟨j,rfl⟩ := idx.surjective i
  cases j with
  | inl j => exact congrFun hx j
  | inr j => exact congrFun hy j

private abbrev Auto (b : ℕ) := Word b ≃ₗ[ZMod 2] Word b

local instance autoFintype (b : ℕ) : Fintype (Auto b) :=
  Fintype.ofInjective (fun e : Auto b => (e : Word b → Word b))
    (fun _ _ h => LinearEquiv.ext (congrFun h))

variable {b : ℕ}

private def shiftHash (e : Auto b) : Equiv.Perm (Hash b) where
  toFun h := ⟨h.val.comp e.toLinearMap, h.property.comp e.surjective⟩
  invFun h := ⟨h.val.comp e.symm.toLinearMap, h.property.comp e.symm.surjective⟩
  left_inv h := Subtype.ext (LinearMap.ext fun x => congrArg h.val (e.apply_symm_apply x))
  right_inv h := Subtype.ext (LinearMap.ext fun x => congrArg h.val (e.symm_apply_apply x))

private def shiftAuto (e : Auto b) : Equiv.Perm (Auto b) where
  toFun a := a.trans e
  invFun a := a.trans e.symm
  left_inv a := LinearEquiv.ext fun x => e.symm_apply_apply (a x)
  right_inv a := LinearEquiv.ext fun x => e.apply_symm_apply (a x)

/-- Precomposing a fixed hash by a uniform automorphism gives a uniform
hash. Double count the sum over all choices of both objects. -/
private theorem orbit_cost
    (c : Hash b → ℝ) (f : Hash b) :
    (Fintype.card (Hash b) : ℝ) * (∑ e : Auto b, c (shiftHash e f)) =
      (Fintype.card (Auto b) : ℝ) * ∑ h, c h := by
  have same (g : Hash b) : (∑ e : Auto b, c (shiftHash e f)) = ∑ e : Auto b, c (shiftHash e g) := by
    obtain ⟨u,hu⟩ := hash_transitive f g
    rw [← Equiv.sum_comp (shiftAuto u) (fun e => c (shiftHash e f))]
    refine sum_congr rfl fun e _ => congrArg c ?_
    exact Subtype.ext (LinearMap.ext fun x => hu (e x))
  have eq := sum_congr (s₁ := univ) rfl fun g _ => same g
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at eq
  simpa only [Equiv.sum_comp, sum_const, card_univ, nsmul_eq_mul] using eq

/-- Apply the same random change of input coordinates to the two
halves. Each hash is uniform and the two still recover the input. -/
theorem hash_mean_pair (even : 2 ∣ b) (c : Hash b → ℝ) (r : ℝ)
    (bound : ∀ f g : Hash b,
      (∀ x y, f.map x = f.map y → g.map x = g.map y → x = y) → r ≤ c f + c g) :
    r / 2 ≤ (∑ h : Hash b, c h) / (Fintype.card (Hash b) : ℝ) := by
  obtain ⟨f,g,hfg⟩ := hash_pair b even
  have hf : 0 < (Fintype.card (Hash b) : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨f⟩)
  have he : 0 < (Fintype.card (Auto b) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨LinearEquiv.refl _ _⟩)
  have each (e : Auto b) : r ≤ c (shiftHash e f) + c (shiftHash e g) :=
    bound _ _ fun x y hx hy => e.injective (hfg (e x) (e y) hx hy)
  have total := sum_le_sum (s := univ) fun e _ => each e
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib] at total
  replace total := mul_le_mul_of_nonneg_left total hf.le
  rw [mul_add, orbit_cost c f, orbit_cost c g] at total
  rw [le_div_iff₀ hf]
  apply le_of_mul_le_mul_left _ he
  linarith only [total]

end Noncomputability.Switching
end
end

/- Noncomputability.UpdateMean -/
section
/-! # Replacing one coordinate of a uniform tuple -/

namespace Noncomputability.Sampling
open Finset

/-- Exchanging one coordinate with an independent copy preserves the
uniform law on tuples. The unnormalized identity also holds for empty J. -/
theorem sum_update {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (f : (I → J) → ℝ) (i : I) :
    (∑ g : I → J, ∑ j : J, f (Function.update g i j)) =
      (Fintype.card J : ℝ) * ∑ g, f g := by
  let swap (p : (I → J) × J) := (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := by
    intro p
    simp [swap, Function.update_eq_self]
  let e : Equiv.Perm ((I → J) × J) := ⟨swap, swap, inv, inv⟩
  have h := Equiv.sum_comp e (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_sum] using! h

end Noncomputability.Sampling
end

/- Noncomputability.HashReplacement -/
section
/-! # Replacing fair revelations by independent full-rank hashes

Replace one coordinate at a time. Two complementary hashes together
recover the revealed coordinate and individually contain the observation
with that coordinate omitted.
-/

noncomputable section
namespace Noncomputability.Sampling
open Survival Sharing Switching Control Finset
open scoped symmDiff

variable {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}

private theorem common_joint {I : Type} [Fintype I] [DecidableEq I]
    (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (U V L R : Ω → I) (Z : Ω → W)
    (left : ∀ u v, L u = L v → U u = U v)
    (right : ∀ u v, R u = R v → U u = U v)
    (both : ∀ u v, L u = L v → R u = R v → V u = V v) :
    given w U Z + given w V Z ≤ given w L Z + given w R Z := by
  have known (P : Ω → I) (h : ∀ u v, P u = P v → U u = U v) :
      given w U (fun u => (Z u,P u)) ≤ 0 := by
    rw [given, sub_nonpos]
    exact determined_bits w pos one _ _ fun u v e => Prod.ext e (h u v (Prod.mk.inj e).2)
  have joint := given_le w pos one V Z (fun u => (L u,R u)) Z (fun _ _ h => h)
    (fun u v _ h => both u v (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  linarith only [two_predictors w pos one U L R Z, known L left, known R right, joint]

/-- Hash T and reveal the remaining coordinates in A. -/
private def hybrid (T A : Masks n) (h : Hashes b n) (x : Rows b n) (j : Fin n) :
    Word b × Word (b/2) :=
  if j ∈ T then (0,(h j).map (x j)) else (retain x A j,0)

private theorem omit_one (T A : Masks n) (h : Hashes b n) (i : Fin n) (hi : i ∉ T)
    (p : Hash b) (x y : Rows b n)
    (e : hybrid (insert i T) A (Function.update h i p) x =
      hybrid (insert i T) A (Function.update h i p) y) :
    hybrid T (A.erase i) h x = hybrid T (A.erase i) h y := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [hybrid, hi, retain]
  · simpa [hybrid, hj, retain] using congrFun e j

private theorem recover_one (T A : Masks n) (h : Hashes b n) (i : Fin n) (hi : i ∉ T)
    (p q : Hash b) (pair : ∀ x y, p.map x = p.map y → q.map x = q.map y → x = y)
    (x y : Rows b n)
    (e : hybrid (insert i T) A (Function.update h i p) x =
      hybrid (insert i T) A (Function.update h i p) y)
    (d : hybrid (insert i T) A (Function.update h i q) x =
      hybrid (insert i T) A (Function.update h i q) y) :
    hybrid T (insert i A) h x = hybrid T (insert i A) h y := by
  funext j
  by_cases hj : j = i
  · subst j
    have eq := pair (x i) (y i) (by simpa [hybrid] using congrFun e i)
      (by simpa [hybrid] using congrFun d i)
    simp [hybrid, hi, retain, eq]
  · simpa [hybrid, hj, retain] using congrFun e j

variable (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (even : 2 ∣ b) (X : Ω → Rows b n) (Z : Ω → W)

private def cost (T A : Masks n) (h : Hashes b n) :=
  given w (fun u => hybrid T A h (X u)) Z

include pos one even

private theorem replace_one (T A : Masks n) (h : Hashes b n) (i : Fin n) (hi : i ∉ T) :
    (Fintype.card (Hash b) : ℝ) * (cost w X Z T A h + cost w X Z T (A ∆ {i}) h) ≤
      2 * ∑ p, cost w X Z (insert i T) A (Function.update h i p) := by
  letI : Nonempty (Hash b) := hash_nonempty b
  have fair : cost w X Z T A h + cost w X Z T (A ∆ {i}) h =
      cost w X Z T (A.erase i) h + cost w X Z T (insert i A) h := by
    by_cases ha : i ∈ A
    · have flip : A ∆ {i} = A.erase i := by
        ext j
        by_cases hj : j = i <;> simp [mem_symmDiff, hj, ha]
      rw [flip, insert_eq_of_mem ha, add_comm]
    · have flip : A ∆ {i} = insert i A := by
        ext j
        by_cases hj : j = i <;> simp [mem_symmDiff, hj, ha]
      rw [flip, erase_eq_of_notMem ha]
  rw [fair]
  have avg := hash_mean_pair even
    (fun p => cost w X Z (insert i T) A (Function.update h i p))
    (cost w X Z T (A.erase i) h + cost w X Z T (insert i A) h) (by
      intro p q pair
      apply common_joint w pos one
      · exact fun u v => omit_one T A h i hi p (X u) (X v)
      · exact fun u v => omit_one T A h i hi q (X u) (X v)
      · exact fun u v => recover_one T A h i hi p q pair (X u) (X v))
  rw [le_div_iff₀ (by positivity : 0 < (Fintype.card (Hash b) : ℝ))] at avg
  linarith only [avg]

private theorem replace_total (T : Masks n) :
    (∑ A, ∑ h, cost w X Z ∅ A h) ≤ ∑ A, ∑ h, cost w X Z T A h := by
  induction T using Finset.induction_on with
  | empty => exact le_rfl
  | @insert i T hi ih =>
    refine ih.trans ?_
    let e : Equiv.Perm (Masks n) :=
      ⟨(· ∆ {i}), (· ∆ {i}), symmDiff_left_involutive _, symmDiff_left_involutive _⟩
    have flip : (∑ A, ∑ h, cost w X Z T (A ∆ {i}) h) = ∑ A, ∑ h, cost w X Z T A h :=
      Equiv.sum_comp e (fun A => ∑ h, cost w X Z T A h)
    have step := sum_le_sum (s := univ) fun A _ =>
      sum_le_sum (s := univ) fun h _ => replace_one w pos one even X Z T A h i hi
    simp only [← mul_sum, sum_add_distrib, sum_update, flip] at step
    letI : Nonempty (Hash b) := hash_nonempty b
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card (Hash b) : ℝ))
    linarith only [step]

/-- Hashing every word has at least the average conditional entropy of
independently revealing each word with probability one half. -/
theorem reveal_le_hash : revealMean w X Z ≤ arrayMean w X Z := by
  letI : Nonempty (Hash b) := hash_nonempty b
  have initial (A : Masks n) (h : Hashes b n) :
      given w (fun z => retain (X z) A) Z ≤ cost w X Z ∅ A h := by
    apply given_le w pos one
    · exact fun _ _ e => e
    intro u v _ e
    funext i
    simpa [hybrid] using congrFun e i
  have final (A : Masks n) (h : Hashes b n) :
      cost w X Z univ A h ≤ given w (fun z => hashed h (X z)) Z := by
    apply given_le w pos one
    · exact fun _ _ e => e
    intro u v _ e
    funext i
    simpa [hybrid, hashed] using congrFun e i
  have total := (sum_le_sum (s := univ) fun A _ =>
    sum_le_sum (s := univ) fun h _ => initial A h).trans
      ((replace_total w pos one even X Z univ).trans
        (sum_le_sum fun A _ => sum_le_sum fun h _ => final A h))
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at total
  rw [revealMean, arrayMean, div_le_div_iff₀ (by positivity) (by positivity)]
  rwa [mul_comm, mul_comm _ (Fintype.card (Masks n) : ℝ)]

end Noncomputability.Sampling
end
end

/- Noncomputability.FixedReveal -/
section
/-! # The entropy cost of revealing a fixed set of words -/

namespace Noncomputability.Sampling
open Control Survival Finset

variable {b n : ℕ}

private theorem recover_complements (x y : Rows b n) (A : Masks n)
    (ha : retain x A = retain y A) (hb : retain x Aᶜ = retain y Aᶜ) : x = y := by
  have h := retain_union_eq _ _ _ _ _ _ ha hb
  funext i
  simpa [retain, union_compl] using congrFun h i

section
variable {Ω : Type} [Fintype Ω] (q : Ω → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)

include pos one

/-- A fixed set costs no bits to specify. -/
theorem fixed_bits (X : Ω → Rows b n) (A : Masks n) :
    bits (law q (fun z => retain (X z) A)) ≤ (A.card : ℝ)*b := by
  let T := fun z => retain (X z) A
  have h := recover_bits q pos one T T (fun _ => ()) (fun _ _ _ e => e)
  have cost := given_width q pos one X (fun _ => A) (fun _ => ()) (fun _ _ _ => rfl)
  have zero : bits (law q (fun _ => ())) = 0 := by
    simp [bits, law, one, QIT.xlog2, QIT.log2]
  rw [zero, zero_add] at h
  rw [← sum_mul, one, one_mul] at cost
  exact h.trans cost

private theorem reveal_cost (X : Ω → Rows b n) (A : Masks n) (Y : Ω → Rows b n) :
    let T := fun z => retain (X z) A
    given q T Y + bits (law q Y) ≤ (A.card : ℝ)*b + given q Y T := by
  intro T
  have swap := determined_bits q pos one (fun z => (Y z,T z)) (fun z => (T z,Y z))
    (fun _ _ h => congrArg Prod.swap h)
  have bound : bits (law q T) ≤ (A.card : ℝ)*b := fixed_bits q pos one X A
  unfold given
  linarith only [swap, bound]

end

private theorem complement_width (b : ℕ) (A : Masks n) :
    (A.card : ℝ)*b + (Aᶜ.card : ℝ)*b = (n : ℝ)*b := by
  rw [← add_mul, ← Nat.cast_add, card_add_card_compl, Fintype.card_fin]

/-- Fixed masks in the first and second arrays. The dependence between
the revealed and hidden parts of the first array is measured after
conditioning on the observed part of the second array. -/
theorem fixed_reveal (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
    (A C : Masks n) :
    let X := fun z : Arrays b n => retain z.1 A
    let U := fun z : Arrays b n => retain z.1 Aᶜ
    let Y := fun z : Arrays b n => retain z.2 C
    let dep := given q X Y + given q U Y - given q (fun z => (X z,U z)) Y
    let dx := (n : ℝ)*b - bits (law q Prod.fst)
    let dy := (n : ℝ)*b - bits (law q Prod.snd)
    (given q X Y ≤ (A.card : ℝ)*b + given q Y X - (C.card : ℝ)*b + dy) ∧
      (0 ≤ dep) ∧ (dep ≤ given q Y X + given q Y U - (C.card : ℝ)*b + dx + dy) := by
  intro X U Y dep dx dy
  have hx := reveal_cost q pos one Prod.fst A Y
  have hu := reveal_cost q pos one Prod.fst Aᶜ Y
  have hy : (C.card : ℝ)*b - dy ≤ bits (law q Y) := by
    have rest := recover_bits q pos one Prod.snd (fun z => retain z.2 Cᶜ) Y
      (fun z v h e => recover_complements _ _ C h e)
    have cost := fixed_bits q pos one Prod.snd Cᶜ
    have cover := rest.trans (add_le_add le_rfl
      ((given_bits q pos one (fun z => retain z.2 Cᶜ) Y).trans cost))
    unfold dy
    linarith only [cover, complement_width b C]
  have whole := recover_bits q pos one Prod.fst (fun z => (X z,U z)) Y
    (fun z v _ e => recover_complements _ _ A (Prod.mk.inj e).1 (Prod.mk.inj e).2)
  refine ⟨?_, sub_nonneg.mpr (given_pair q pos one X U Y), ?_⟩
  · linarith only [hx, hy]
  · unfold dep dx
    linarith only [hx, hu, hy, whole, complement_width b A]

end Noncomputability.Sampling
end

/- Noncomputability.ArrayCost -/
section
/-! # From the joint hash cost to revelation and conditional entropy bounds -/

namespace Noncomputability.Sampling
open Survival Control Finset

variable {b n : ℕ}

/-- The two complementary observations recover all coordinates. -/
private theorem mask_split {Ω : Type} [Fintype Ω] (q : Ω → ℝ)
    (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
    (X : Ω → Rows b n) (A : Masks n) :
    bits (law q X) ≤ bits (law q (fun z => retain (X z) A)) +
      bits (law q (fun z => retain (X z) Aᶜ)) := by
  refine le_trans ?_ (observed_pair q pos one _ _)
  apply determined_bits q pos one
  intro u v e
  obtain ⟨h,k⟩ := Prod.mk.inj e
  have both := retain_union_eq _ _ _ _ _ _ h k
  funext i
  simpa [retain] using congrFun both i

private theorem mask_mean {Ω : Type} [Fintype Ω] (q : Ω → ℝ)
    (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1) (X : Ω → Rows b n) :
    (Fintype.card (Masks n) : ℝ) * bits (law q X) ≤
      2 * ∑ A : Masks n, bits (law q (fun z => retain (X z) A)) := by
  let e : Equiv.Perm (Masks n) := ⟨(·ᶜ), (·ᶜ), compl_compl, compl_compl⟩
  have flip : (∑ A : Masks n, bits (law q (fun z => retain (X z) Aᶜ))) =
      ∑ A : Masks n, bits (law q (fun z => retain (X z) A)) :=
    Equiv.sum_comp e (fun A => bits (law q (fun z => retain (X z) A)))
  have total := sum_le_sum (s := univ) fun A _ => mask_split q pos one X A
  rwa [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, flip, ← two_mul] at total

/-- The first estimate averages over the revealed coordinates. The second
bounds the excess of the hash entropy over half the conditional entropy. -/
theorem array_cost (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
    (even : 2 ∣ b) (L : ℝ) (dx : (n : ℝ)*b - bits (law q Prod.fst) ≤ L)
    (dy : (n : ℝ)*b - bits (law q Prod.snd) ≤ L) (C : Masks n) :
    let Z := fun z : Arrays b n => retain z.2 C
    ((∑ A : Masks n, given q Z (fun z => retain z.1 A)) ≤
      Fintype.card (Masks n) * ((C.card : ℝ)*b/2 + arrayCost q C + L/2)) ∧
    (2 * arrayMean q Prod.fst Z - given q Prod.fst Z ≤ 2 * arrayCost q C + 2*L) := by
  intro Z
  dsimp only [arrayCost]
  constructor
  · have swap (A : Masks n) :
        given q Z (fun z => retain z.1 A) + bits (law q (fun z => retain z.1 A)) ≤
          given q (fun z => retain z.1 A) Z + bits (law q Z) := by
      unfold given
      rw [sub_add_cancel, sub_add_cancel]
      exact determined_bits q pos one _ _ fun _ _ e => congrArg Prod.swap e
    have total := sum_le_sum (s := univ) fun A _ => swap A
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at total
    have nz : 0 < (Fintype.card (Masks n) : ℝ) := by positivity
    have replaced := (div_le_iff₀ nz).mp (reveal_le_hash q pos one even Prod.fst Z)
    have lower := mask_mean q pos one (Prod.fst : Arrays b n → Rows b n)
    have deficit := mul_le_mul_of_nonneg_left dx nz.le
    linarith only [total, replaced, lower, deficit]
  · have split := mask_split q pos one Prod.snd C
    have rest := fixed_bits q pos one Prod.snd Cᶜ
    have size : (C.card : ℝ)*b + (Cᶜ.card : ℝ)*b = (n : ℝ)*b := by
      rw [← add_mul, ← Nat.cast_add, card_add_card_compl, Fintype.card_fin]
    have recover := recover_bits q pos one Prod.fst Prod.fst Z (fun _ _ _ e => e)
    linarith only [split, rest, size, recover, dx, dy]

end Noncomputability.Sampling
end

/- Noncomputability.GivenChain -/
section
/-! # Chain rule and deterministic factors for conditional entropy -/

namespace Noncomputability.Sampling
open Control

variable {Ω I J W : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]
    (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
include pos one

private theorem same_partition (X : Ω → I) (Y : Ω → J)
    (same : ∀ u v, X u = X v ↔ Y u = Y v) :
    bits (law w X) = bits (law w Y) :=
  le_antisymm (determined_bits w pos one X Y fun u v => (same u v).mpr)
    (determined_bits w pos one Y X fun u v => (same u v).mp)

/-- Reveal X before Y, keeping Z in both conditioning registers. -/
theorem given_chain (X : Ω → I) (Y : Ω → J) (Z : Ω → W) :
    given w (fun u => (X u, Y u)) Z = given w X Z + given w Y (fun u => (X u,Z u)) := by
  have swap := same_partition w pos one (fun u => (Z u,X u)) (fun u => (X u,Z u))
    (by intros; simp only [Prod.mk.injEq, and_comm])
  have regroup := same_partition w pos one (fun u => (Z u,X u,Y u))
    (fun u => ((X u,Z u),Y u)) (by intros; simp only [Prod.mk.injEq, and_assoc, and_left_comm])
  unfold given
  rw [swap, regroup]
  ring

/-- If X and Z determine Y, no entropy is added by adjoining Y to X. -/
theorem given_factor (X : Ω → I) (Y : Ω → J) (Z : Ω → W)
    (get : ∀ u v, Z u = Z v → X u = X v → Y u = Y v) :
    given w X Z = given w Y Z + given w X (fun u => (Y u,Z u)) := by
  rw [← given_chain w pos one Y X Z]
  apply le_antisymm
  · exact given_le w pos one _ _ _ _ (fun _ _ e => e) (fun _ _ _ e => (Prod.mk.inj e).2)
  · exact given_le w pos one _ _ _ _ (fun _ _ e => e)
      (fun u v h e => Prod.ext (get u v h e) e)

end Noncomputability.Sampling
end

/- Noncomputability.GivenVector -/
section
/-! # Conditional subadditivity for a finite vector -/

namespace Noncomputability.Sampling
open Finset

/-- Joint prediction costs at most the sum of the separate conditional
entropies, without any independence assumption on the coordinates. -/
theorem given_vector {Ω I W : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (X : Ω → Fin n → I) (Z : Ω → W) :
    given w X Z ≤ ∑ i, given w (fun u => X u i) Z := by
  induction n with
  | zero =>
    rw [given, Fin.sum_univ_zero, sub_nonpos]
    exact Control.determined_bits w pos one _ Z fun _ _ h => Prod.ext h (Subsingleton.elim _ _)
  | succ n ih =>
    let head := fun u => X u 0
    let tail := fun u (j : Fin n) => X u j.succ
    have split := given_le w pos one X Z (fun u => (head u,tail u)) Z (fun _ _ e => e) (by
      intro u v _ h
      obtain ⟨h₀,ht⟩ := Prod.mk.inj h
      funext i
      exact Fin.cases h₀ (fun j => congrFun ht j) i)
    rw [Fin.sum_univ_succ]
    exact split.trans ((given_pair w pos one head tail Z).trans (add_le_add le_rfl (ih tail)))

end Noncomputability.Sampling
end

/- Noncomputability.HashResidual -/
section
/-! # Residual entropy after hashing an array -/

namespace Noncomputability.Sampling
open Survival Finset

/-- For fixed hashes, a decoder with the entire hashed array has every
individual hashed symbol. Subadditivity then bounds the residual entropy
even for correlated symbols. -/
theorem hash_residual {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W]
    {b n : ℕ} (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (X : Ω → Rows b n) (Z : Ω → W) (h : Hashes b n) :
    given w X Z - given w (fun z => hashed h (X z)) Z ≤
      ∑ i, (given w (fun z => X z i) Z - given w (fun z => (h i).map (X z i)) Z) := by
  let Y (u) := hashed h (X u)
  rw [given_factor w pos one X Y Z (fun _ _ _ e => congrArg (hashed h) e), add_sub_cancel_left]
  refine (given_vector w pos one X (fun u => (Y u,Z u))).trans ?_
  refine sum_le_sum fun i _ => ?_
  rw [given_factor w pos one (fun z => X z i) (fun z => (h i).map (X z i)) Z
    (fun _ _ _ e => congrArg (h i).map e), add_sub_cancel_left]
  apply given_le w pos one
  · intro u v e
    exact Prod.ext (congrFun (Prod.mk.inj e).1 i) (Prod.mk.inj e).2
  · exact fun _ _ _ e => e

end Noncomputability.Sampling
end

/- Noncomputability.MeanResidual -/
section
/-! # Averaging the array residual over independent hashes -/

namespace Noncomputability.Sampling
open Switching Survival Finset

/-- A coordinate of a uniform tuple is uniform. -/
theorem mean_coordinate {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (i : I) (f : J → ℝ) :
    (∑ h : I → J, f (h i)) / (Fintype.card (I → J) : ℝ) =
      (∑ h, f h) / (Fintype.card J : ℝ) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  simpa only [Function.update_self, sum_const, card_univ, nsmul_eq_mul, mul_comm] using
    (sum_update (fun h => f (h i)) i).symm

/-- Average the fixed-hash inequality and then take each coordinate's
uniform marginal. The input words may have an arbitrary joint law. -/
theorem mean_residual {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W]
    {b n : ℕ} (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (X : Ω → Rows b n) (Z : Ω → W) :
    given w X Z - arrayMean w X Z ≤
      ∑ i, (given w (fun z => X z i) Z - hashMean w (fun z => X z i) Z) := by
  letI := hash_nonempty b
  let N := (Fintype.card (Hashes b n) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have avg (r : ℝ) (F : Hashes b n → ℝ) :
      (∑ h, (r - F h)) / N = r - (∑ h, F h) / N := by
    rw [sum_sub_distrib, sub_div, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn.ne']
  have h := div_le_div_of_nonneg_right
    (sum_le_sum (s := univ) fun h _ => hash_residual w pos one X Z h) hn.le
  rw [avg, sum_comm] at h
  refine h.trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [avg]
  exact congrArg (given w (fun z => X z i) Z - ·)
    (mean_coordinate i (fun h : Hash b => given w (fun z => h.map (X z i)) Z))

end Noncomputability.Sampling
end

/- Noncomputability.HashHalf -/
section
/-! # Conditional entropy retained by a hash or a uniform reveal -/

namespace Noncomputability.Sampling
open Sharing Survival Switching Finset

variable {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)

include pos one

/-- Complementary hashes jointly determine a word. Their two marginal
laws are uniform under a common random change of input coordinates. -/
theorem hash_half (even : 2 ∣ b) (X : Ω → Word b) (Z : Ω → W) :
    given w X Z / 2 ≤ hashMean w X Z := by
  unfold hashMean
  refine hash_mean_pair even (fun h => given w (fun u => h.map (X u)) Z) _ ?_
  intro f g inj
  refine le_trans ?_ (given_pair w pos one _ _ Z)
  exact given_le w pos one X Z _ Z (fun _ _ e => e)
    fun u v _ h => inj (X u) (X v) (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- Pair a mask with its complement. Each pair of padded observations
determines the full array, also in the presence of side information. -/
theorem reveal_half (X : Ω → Rows b n) (Z : Ω → W) :
    given w X Z / 2 ≤ revealMean w X Z := by
  let C : Equiv.Perm (Masks n) := ⟨fun A => Aᶜ, fun A => Aᶜ, compl_compl, compl_compl⟩
  let cost (A : Masks n) := given w (fun u => retain (X u) A) Z
  have pair (A : Masks n) : given w X Z ≤ cost A + cost (C A) := by
    refine le_trans ?_ (given_pair w pos one (fun u => retain (X u) A)
      (fun u => retain (X u) Aᶜ) Z)
    refine given_le w pos one _ _ _ _ (fun _ _ h => h) ?_
    intro u v _ h
    funext i
    by_cases hi : i ∈ A
    · simpa [retain, hi] using congrFun (Prod.mk.inj h).1 i
    · simpa [retain, hi] using congrFun (Prod.mk.inj h).2 i
  have total := sum_le_sum (s := univ) fun A _ => pair A
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, Equiv.sum_comp C cost] at total
  unfold revealMean
  rw [le_div_iff₀ (by positivity : 0 < (Fintype.card (Masks n) : ℝ))]
  unfold cost at total
  linarith only [total]

end Noncomputability.Sampling
end

/- Noncomputability.HashCondition -/
section
/-! # Conditioning a coordinatewise hash on a revealed subtuple -/

namespace Noncomputability.Sampling
open Survival Finset

/-- The hash of the revealed tuple can also be read from the full hash.
Conditioning on the tuple itself supplies at least this much information. -/
theorem hash_condition {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (X : Ω → Rows b n) (Z : Ω → W) (A : Masks n) :
    let T := fun z => retain (X z) A
    arrayMean w X (fun z => (T z,Z z)) + arrayMean w T Z ≤ arrayMean w X Z := by
  intro T
  unfold arrayMean
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun h _ => ?_) (Nat.cast_nonneg _)
  let Y := fun u => hashed h (X u)
  let U := fun u => hashed h (T u)
  have get (u v) (_ : Z u = Z v) (e : Y u = Y v) : U u = U v := by
    funext i
    by_cases hi : i ∈ A
    · simpa [U, T, Y, hashed, retain, hi] using congrFun e i
    · simp [U, T, hashed, retain, hi]
  rw [given_factor w pos one Y U Z get, add_comm]
  exact add_le_add le_rfl (given_le w pos one Y (fun z => (T z,Z z)) Y (fun z => (U z,Z z))
    (fun _ _ e => Prod.ext (congrArg (hashed h) (Prod.mk.inj e).1) (Prod.mk.inj e).2)
    (fun _ _ _ e => e))

end Noncomputability.Sampling
end

/- Noncomputability.ExcessMask -/
section
/-! # Comparing single-symbol hash excesses with the whole-array entropy -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- Conditional on the two revealed pieces, the remaining array can be
recovered symbol by symbol. The hashed version of the first piece is
already known, saving at least half its entropy. -/
theorem excess_mask {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (A C : Masks n) :
    let T := fun z : Arrays b n => retain z.1 A
    let Z := fun z : Arrays b n => retain z.2 C
    let W := fun z => (T z,Z z)
    hashExcess q A C ≤
      (∑ i ∈ Aᶜ, given q (fun z => z.1 i) W) / 2 + given q T Z / 2 +
        arrayMean q Prod.fst Z - given q Prod.fst Z := by
  intro T Z W
  let g := fun i => given q (fun z => z.1 i) W
  let h := fun i => hashMean q (fun z => z.1 i) W
  have outside : (∑ i, g i) ≤ ∑ i ∈ Aᶜ, g i := by
    rw [← sum_add_sum_compl Aᶜ g, compl_compl]
    refine add_le_of_nonpos_right (sum_nonpos fun i hi => ?_)
    apply sub_nonpos.mpr
    apply determined_bits q pos one
    intro x y e
    exact Prod.ext e (by simpa [T,retain,hi] using congrFun (Prod.mk.inj e).1 i)
  have low : hashExcess q A C ≤ ∑ i, (h i - g i / 2) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      sub_nonneg.mpr (hash_half q pos one even (fun z => z.1 i) W)
  have residual : given q Prod.fst W - arrayMean q Prod.fst W ≤ ∑ i, (g i - h i) :=
    mean_residual q pos one Prod.fst W
  rw [sum_sub_distrib, ← sum_div] at low
  rw [sum_sub_distrib] at residual
  have save : arrayMean q Prod.fst W + arrayMean q T Z ≤ arrayMean q Prod.fst Z :=
    hash_condition q pos one Prod.fst Z A
  have half := (reveal_half q pos one T Z).trans (reveal_le_hash q pos one even T Z)
  have chain : given q Prod.fst Z = given q T Z + given q Prod.fst W :=
    given_factor q pos one Prod.fst T Z (fun _ _ _ e => congrArg (fun x => retain x A) e)
  change _ ≤ (∑ i ∈ Aᶜ, g i) / 2 + _ / 2 + _ - _
  linarith only [outside,low,residual,save,half,chain]

end Noncomputability.Sampling
end


