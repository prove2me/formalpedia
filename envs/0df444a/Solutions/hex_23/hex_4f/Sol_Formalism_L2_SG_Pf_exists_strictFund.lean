-- Prove2me | solution 1 for Formalism.L2.SG.Pf.exists_strictFund
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T09:18:30.811731+00:00
-- url     : https://prove2.me/submissions/458675d8-ce7f-4bf5-98cb-15570b48c554

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
theorem solution (Γ : Subgroup G) [DiscreteTopology Γ] :
    ∃ F : Set G, MeasurableSet F ∧ (∀ x, ∃ s ∈ Γ, s * x ∈ F) ∧ ∀ x ∈ F, ∀ s ∈ Γ, s * x ∈ F → s = 1 := by
  classical
  haveI : Countable Γ := countable_of_Lindelof_of_discrete
  -- an open neighbourhood U of 1 meeting Γ only in 1
  obtain ⟨U, hUo, hU⟩ : ∃ U : Set G, IsOpen U ∧ ∀ γ : Γ, (γ : G) ∈ U ↔ γ = 1 := by
    have h1 : IsOpen ({1} : Set Γ) := isOpen_discrete _
    rw [isOpen_induced_iff] at h1
    obtain ⟨U, hUo, hUe⟩ := h1
    refine ⟨U, hUo, fun γ => ?_⟩
    have : γ ∈ (Subtype.val ⁻¹' U : Set Γ) ↔ γ ∈ ({1} : Set Γ) := by rw [hUe]
    simpa using this
  have hU1 : (1 : G) ∈ U := by simpa using (hU 1).mpr rfl
  obtain ⟨V0, hV0o, hV01, hV0⟩ := exists_open_nhds_one_mul_subset (hUo.mem_nhds hU1)
  set V : Set G := V0 ∩ V0⁻¹ with hVdef
  have hVo : IsOpen V := hV0o.inter hV0o.inv
  have hV1 : (1 : G) ∈ V := ⟨hV01, by simpa using hV01⟩
  have hVinv : ∀ a ∈ V, a⁻¹ ∈ V := fun a ha => ⟨by simpa using ha.2, by simpa using ha.1⟩
  have hVV : ∀ a ∈ V, ∀ b ∈ V, a * b ∈ U := fun a ha b hb => hV0 (Set.mul_mem_mul ha.1 hb.1)
  -- countable cover by right translates of V
  let W : G → Set G := fun g => {x | x * g⁻¹ ∈ V}
  have hWo : ∀ g, IsOpen (W g) := fun g => hVo.preimage (continuous_id.mul continuous_const)
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  have hcov : ∀ x : G, ∃ g ∈ T, x ∈ W g := by
    intro x
    have : x ∈ ⋃ g, W g := Set.mem_iUnion.mpr ⟨x, by simpa [W] using hV1⟩
    rw [← hTU] at this
    simpa using this
  have hTne : T.Nonempty := by
    obtain ⟨g, hg, -⟩ := hcov 1
    exact ⟨g, hg⟩
  obtain ⟨g, hg⟩ := hTc.exists_eq_range hTne
  let A : ℕ → Set G := fun n => W (g n)
  have hAo : ∀ n, IsOpen (A n) := fun n => hWo _
  have hAc : ∀ x : G, ∃ n, x ∈ A n := by
    intro x
    obtain ⟨g', hg', hx⟩ := hcov x
    rw [hg] at hg'
    obtain ⟨n, rfl⟩ := hg'
    exact ⟨n, hx⟩
  have hAu : ∀ n (x s : G), s ∈ Γ → x ∈ A n → s * x ∈ A n → s = 1 := by
    intro n x s hs hx hsx
    have h1 : x * (g n)⁻¹ ∈ V := hx
    have h2 : s * x * (g n)⁻¹ ∈ V := hsx
    have h3 : s * x * (g n)⁻¹ * (x * (g n)⁻¹)⁻¹ ∈ U := hVV _ h2 _ (hVinv _ h1)
    have e : s * x * (g n)⁻¹ * (x * (g n)⁻¹)⁻¹ = s := by group
    rw [e] at h3
    have := (hU ⟨s, hs⟩).mp h3
    simpa using congrArg Subtype.val this
  let B : ℕ → Set G := fun m => {x | ∃ s : Γ, (s : G) * x ∈ A m}
  have hBo : ∀ m, IsOpen (B m) := by
    intro m
    have : B m = ⋃ s : Γ, (fun x => (s : G) * x) ⁻¹' A m := by
      ext x; simp [B]
    rw [this]
    exact isOpen_iUnion fun s => (hAo m).preimage (continuous_const.mul continuous_id)
  have hBmem : ∀ m x, x ∈ B m ↔ ∃ s ∈ Γ, s * x ∈ A m := by
    intro m x
    constructor
    · rintro ⟨s, hs⟩; exact ⟨s, s.2, hs⟩
    · rintro ⟨s, hs, h⟩; exact ⟨⟨s, hs⟩, h⟩
  have hBinv : ∀ m x (s : G), s ∈ Γ → x ∈ B m → s * x ∈ B m := by
    intro m x s hs hx
    obtain ⟨t, ht, h⟩ := (hBmem m x).mp hx
    refine (hBmem m _).mpr ⟨t * s⁻¹, Γ.mul_mem ht (Γ.inv_mem hs), ?_⟩
    simpa [mul_assoc] using h
  have hBA : ∀ m x, x ∈ A m → x ∈ B m := fun m x h => (hBmem m x).mpr ⟨1, Γ.one_mem, by simpa using h⟩
  refine ⟨⋃ n, A n \ ⋃ (m : ℕ) (_ : m < n), B m, ?_, ?_, ?_⟩
  · exact MeasurableSet.iUnion fun n => (hAo n).measurableSet.diff
      (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => (hBo m).measurableSet)
  · intro x
    have hex : ∃ n, x ∈ B n := by
      obtain ⟨n, hn⟩ := hAc x
      exact ⟨n, hBA n x hn⟩
    let n₀ := Nat.find hex
    have hn₀ : x ∈ B n₀ := Nat.find_spec hex
    have hmin : ∀ m < n₀, x ∉ B m := fun m hm => Nat.find_min hex hm
    obtain ⟨s, hs, hsx⟩ := (hBmem n₀ x).mp hn₀
    refine ⟨s, hs, Set.mem_iUnion.mpr ⟨n₀, hsx, ?_⟩⟩
    simp only [Set.mem_iUnion, not_exists]
    intro m hm hsm
    apply hmin m hm
    have := hBinv m _ (s⁻¹) (Γ.inv_mem hs) hsm
    simpa using this
  · intro x hx s hs hsx
    obtain ⟨n, hxn, hxn'⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n', hxn2, hxn2'⟩ := Set.mem_iUnion.mp hsx
    simp only [Set.mem_iUnion, not_exists] at hxn' hxn2'
    have hle1 : n' ≤ n := by
      by_contra hlt
      push Not at hlt
      apply hxn2' n hlt
      exact hBinv n x s hs (hBA n x hxn)
    have hle2 : n ≤ n' := by
      by_contra hlt
      push Not at hlt
      apply hxn' n' hlt
      have := hBinv n' _ (s⁻¹) (Γ.inv_mem hs) (hBA n' _ hxn2)
      simpa using this
    have : n = n' := le_antisymm hle2 hle1
    subst this
    exact hAu n x s hs hxn hxn2
