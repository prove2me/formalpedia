-- Prove2me | solution 1 for DecompCommonAgency.proposition_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:36:17.160455+00:00
-- url     : https://prove2.me/submissions/2bc8d3bb-e474-4ae2-8c3a-57b53efbdd7b

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

open MeasureTheory Set Filter Topology
open scoped BigOperators
open DecompCommonAgency

universe uι uT uO uX uJ

/-- In the indiscrete topology every set is compact. -/
theorem isCompact_univ_indiscrete {X : Type*} [Nonempty X] :
    @IsCompact X ⊤ Set.univ := by
  letI : TopologicalSpace X := ⊤
  intro f hf _
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨x, mem_univ x, ?_⟩
  rw [ClusterPt, _root_.nhds_top, top_inf_eq]
  exact hf

/-- `ℕ` with the indiscrete topology, lifted to an arbitrary universe. -/
def IndNat : Type uO := ULift.{uO} ℕ

instance : TopologicalSpace IndNat.{uO} := ⊤
instance : MeasurableSpace IndNat.{uO} := ⊤
instance : Nonempty IndNat.{uO} := ⟨ULift.up 0⟩

/-- The value of an `IndNat`. -/
def IndNat.val (x : IndNat.{uO}) : ℕ := ULift.down x

theorem solution : ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type} {O : ι → Type}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (φ : (i : ι) → T → O i)
    (hopt : MutuallyP1Optimal m φ) (hupr : UPR m φ),
    ∃ σ : AgentStrategy ι T O, IsPBE m (rangeProfile m.type_nonempty φ) σ) := by
  intro h
  let m : Model PUnit.{1} PUnit.{1} (fun _ => IndNat.{0}) :=
    { prior := Measure.dirac PUnit.unit
      prior_probability := inferInstance
      type_nonempty := inferInstance
      type_compact := Set.finite_univ.isCompact
      outcome_nonempty := fun _ => inferInstance
      outcome_compact := fun _ => isCompact_univ_indiscrete
      agentUtility := fun o _ => ((o PUnit.unit).val : ℝ)
      principalUtility := fun _ _ _ => 0 }
  let φ : (i : PUnit.{1}) → PUnit.{1} → IndNat.{0} := fun _ _ => ULift.up 0
  -- every outcome profile over the one-principal index is determined by its value at `unit`
  have hprof : ∀ o o' : (i : PUnit.{1}) → IndNat.{0},
      o PUnit.unit = o' PUnit.unit → o = o' := by
    intro o o' h; funext i; cases i; exact h
  have hIV : ∀ (M : MenuProfile PUnit.{1} (fun _ => IndNat.{0})) (oi : IndNat.{0}) t,
      IsIndirectValue m M PUnit.unit oi t ((oi.val : ℕ) : ℝ) := by
    intro M oi t
    refine ⟨fun _ => oi, ⟨rfl, fun j hj => absurd (Subsingleton.elim j _) hj⟩, rfl, ?_⟩
    intro o' ho'
    have : o' = fun _ => oi := hprof _ _ ho'.1
    subst this; exact le_rfl
  have hopt : MutuallyP1Optimal m φ := by
    intro i
    cases i
    refine ⟨?_, ?_, ?_⟩
    · intro t t'
      exact ⟨_, _, hIV _ _ t, hIV _ _ t, le_rfl⟩
    · exact integrable_zero _ _ _
    · intro ψ _ _
      simp [directValue, m]
  have hupr : UPR m φ := by
    intro t
    refine ⟨fun i => φ i t, fun i => ⟨t, rfl⟩, ?_, fun i => rfl⟩
    intro o' ho'
    obtain ⟨s, hs⟩ := ho' PUnit.unit
    have : o' = fun i => φ i t := hprof _ _ hs.symm
    subst this; exact le_rfl
  obtain ⟨σ, hσ, -⟩ := h m φ hopt hupr
  let Mbig : MenuProfile PUnit.{1} (fun _ => IndNat.{0}) :=
    fun _ => ⟨Set.univ, Set.univ_nonempty⟩
  obtain ⟨-, ⟨o, ho⟩, hmax⟩ := hσ Mbig PUnit.unit
  obtain ⟨-, hbest⟩ := hmax o ho
  have := hbest (fun _ => ULift.up ((o PUnit.unit).val + 1)) (fun _ => Set.mem_univ _)
  simp [m, IndNat.val] at this
  exact absurd this (by norm_num)
