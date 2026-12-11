-- Prove2me | solution 1 for SP4WhiteheadSketch.cellular_approximation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-11T16:38:52.053137+00:00
-- url     : https://prove2.me/submissions/37faea95-7afc-4ca2-b9fb-da3a0de0d1a4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_59.hex_7e.Def_SP4WhiteheadSketch
import Definitions.hex_a2.hex_bf.Def_SP4TauCeti
import Definitions.hex_60.hex_38.Def_OAIQWUFI001
import Definitions.hex_e5.hex_8e.Def_OAIQWUFI003
import Theorems.hex_93.hex_00.Thm_OAI_UniversalFInfinity_Cellular_exists_cellular_approximation
import Theorems.hex_f3.hex_9c.Thm_SP4TauCeti_exists_homotopicRel_cellMap
import Theorems.hex_cb.hex_c1.Thm_SP4TauCeti_exists_homotopicRel_forall_mapsTo_skeletonLT

set_option autoImplicit false

open scoped ContinuousMap
open ContinuousMap Metric Set Topology Topology.RelCWComplex ENNReal

universe u v

/-- Proof of the cellular approximation theorem by transplanting TauCeti's skeleton-by-skeleton
argument and using the (already proved) OAI compression theorem
`OAI.UniversalFInfinity.Cellular.exists_cellular_approximation` for the single-cell step.
The only Open input is the infinite concatenation
`SP4TauCeti.exists_homotopicRel_forall_mapsTo_skeletonLT`. -/
theorem solution
    (X : Type u) [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)]
    (Y : Type v) [TopologicalSpace Y] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set Y)]
    (f : C(X, Y)) :
    ∃ g : C(X, Y), SP4WhiteheadSketch.CellularMap g ∧ Homotopic f g := by
  -- Hausdorff dimension of the closed unit ball of `Fin n → ℝ` is at most `n`.
  have closedBall_dimH_lt (n : ℕ) :
      dimH (Set.univ : Set (closedBall (0 : Fin n → ℝ) 1)) < (n + 1 : ENNReal) := by
    have himg : dimH (((↑) : closedBall (0 : Fin n → ℝ) 1 → (Fin n → ℝ)) ''
          (Set.univ : Set (closedBall (0 : Fin n → ℝ) 1))) =
        dimH (Set.univ : Set (closedBall (0 : Fin n → ℝ) 1)) :=
      isometry_subtype_coe.dimH_image (Set.univ : Set (closedBall (0 : Fin n → ℝ) 1))
    have hrange : (((↑) : closedBall (0 : Fin n → ℝ) 1 → (Fin n → ℝ)) ''
          (Set.univ : Set (closedBall (0 : Fin n → ℝ) 1))) =
        (closedBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ)) := by
      ext x; constructor
      · rintro ⟨y, -, rfl⟩; exact y.property
      · intro hx; exact ⟨⟨x, hx⟩, by simp, rfl⟩
    rw [← himg, hrange]
    calc
      dimH (closedBall (0 : Fin n → ℝ) 1 : Set (Fin n → ℝ))
          ≤ dimH (Set.univ : Set (Fin n → ℝ)) := dimH_mono (by intro x hx; trivial)
      _ = n := Real.dimH_univ_pi_fin n
      _ < n + 1 := by exact_mod_cast Nat.lt_succ_self n
  -- Single-cell compression: a map of the closed `n`-ball whose boundary already lands in the
  -- `n`-skeleton of `Y` is homotopic rel boundary into the `(n+1)`-skeleton of `Y`.
  have cell_compress (n : ℕ) (g : C((Set.univ : Set X), Y))
      (hg_boundary : ∀ (j : cell (Set.univ : Set X) n)
        (y : closedBall (0 : Fin n → ℝ) 1), (y : Fin n → ℝ) ∈ sphere 0 1 →
          g (SP4TauCeti.cellMap j y) ∈
            (Topology.CWComplex.skeletonLT (Set.univ : Set Y) (n : ℕ∞) : Set Y)) :
      ∀ j : cell (Set.univ : Set X) n, ∃ ψ : C(closedBall (0 : Fin n → ℝ) 1, Y),
        (g.comp (SP4TauCeti.cellMap j)).HomotopicRel ψ
          {y | (y : Fin n → ℝ) ∈ sphere 0 1} ∧
        ∀ y, ψ y ∈
          (Topology.CWComplex.skeletonLT (Set.univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y) := by
    intro j
    let fball : C(closedBall (0 : Fin n → ℝ) 1, Y) := g.comp (SP4TauCeti.cellMap j)
    have hfmem : ∀ x, fball x ∈ (Set.univ : Set Y) := by intro x; trivial
    have hdim : dimH (Set.univ : Set (closedBall (0 : Fin n → ℝ) 1)) <
        ((n + 1 : ℕ) : ENNReal) := by
      simpa only [Nat.cast_add, Nat.cast_one] using closedBall_dimH_lt n
    obtain ⟨ψ, H, hHfix⟩ := OAI.UniversalFInfinity.Cellular.exists_cellular_approximation
      (C := (Set.univ : Set Y)) (K := closedBall (0 : Fin n → ℝ) 1) (n + 1)
      fball hfmem hdim
    let ψY : C(closedBall (0 : Fin n → ℝ) 1, Y) :=
      (OAI.UniversalFInfinity.Cellular.skeletonInclusion (n + 1)).comp ψ
    refine ⟨ψY, ?_, ?_⟩
    · refine ⟨{
        toFun := fun p => H p
        continuous_toFun := H.continuous
        map_zero_left := H.map_zero_left
        map_one_left := H.map_one_left
        prop' := ?_ }⟩
      intro t y hy
      have hySk : fball y ∈ (OAI.UniversalFInfinity.Cellular.Skeleton
          (Set.univ : Set Y) (n + 1)) := by
        have hyLow := hg_boundary j y hy
        exact Topology.CWComplex.skeletonLT_mono (by exact_mod_cast (Nat.le_succ n)) hyLow
      exact hHfix t y hySk
    · intro y
      exact (ψ y).property
  -- The single-dimension improvement step.
  have step : ∀ (n : ℕ) (g : C((Set.univ : Set X), Y)),
      MapsTo g {x : (Set.univ : Set X) | (x : X) ∈
          Topology.CWComplex.skeletonLT (Set.univ : Set X) n}
        (Topology.CWComplex.skeletonLT (Set.univ : Set Y) (n : ℕ∞) : Set Y) →
      ∃ g' : C((Set.univ : Set X), Y),
        g.HomotopicRel g' {x : (Set.univ : Set X) | (x : X) ∈
          Topology.CWComplex.skeletonLT (Set.univ : Set X) n} ∧
        MapsTo g' {x : (Set.univ : Set X) | (x : X) ∈
          Topology.CWComplex.skeletonLT (Set.univ : Set X) ((n + 1 : ℕ) : ℕ∞)}
          (Topology.CWComplex.skeletonLT (Set.univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y) := by
    intro n g hg
    have hg_boundary : ∀ (j : cell (Set.univ : Set X) n)
        (y : closedBall (0 : Fin n → ℝ) 1), (y : Fin n → ℝ) ∈ sphere 0 1 →
          g (SP4TauCeti.cellMap j y) ∈
            (Topology.CWComplex.skeletonLT (Set.univ : Set Y) (n : ℕ∞) : Set Y) := by
      intro j y hy
      apply hg
      change (SP4TauCeti.cellMap j y : X) ∈
        Topology.CWComplex.skeletonLT (Set.univ : Set X) n
      rw [SP4TauCeti.coe_cellMap_apply]
      exact Topology.CWComplex.cellFrontier_subset_skeletonLT n j ⟨y, hy, rfl⟩
    choose ψ hψrel hψsk using cell_compress n g hg_boundary
    obtain ⟨g', hghom, hgcell⟩ := SP4TauCeti.exists_homotopicRel_cellMap n g ψ hψrel
    refine ⟨g', hghom, ?_⟩
    intro x hx
    have hidx : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by norm_num
    have hxmem : (x : X) ∈
        (Topology.CWComplex.skeletonLT (Set.univ : Set X) n : Set X) ∪
          ⋃ j : cell (Set.univ : Set X) n, Topology.CWComplex.closedCell n j := by
      have htmp : (x : X) ∈ Topology.CWComplex.skeletonLT (Set.univ : Set X) ((n : ℕ∞) + 1) := by
        simpa [hidx] using hx
      rw [Topology.CWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ n]
      exact htmp
    simp only [mem_union, mem_iUnion] at hxmem
    rcases hxmem with hxlow | hxcell
    · have heq := ContinuousMap.HomotopicRel.fst_eq_snd hghom hxlow
      rw [← heq]
      exact Topology.CWComplex.skeletonLT_mono (by exact_mod_cast (Nat.le_succ n)) (hg hxlow)
    · obtain ⟨j, hxj⟩ := hxcell
      rw [Topology.CWComplex.closedCell, mem_image] at hxj
      obtain ⟨y, hy, hxy⟩ := hxj
      let yy : closedBall (0 : Fin n → ℝ) 1 := ⟨y, hy⟩
      have hx_eq : x = SP4TauCeti.cellMap j yy := by
        apply Subtype.ext
        simpa [yy, SP4TauCeti.coe_cellMap_apply] using hxy.symm
      rw [hx_eq, hgcell j yy]
      exact hψsk j yy
  -- Splice all the dimension steps using the (Open) infinite concatenation theorem.
  let incl : C(X, (Set.univ : Set X)) := ⟨fun x => ⟨x, by simp⟩, by fun_prop⟩
  let proj : C((Set.univ : Set X), X) := ⟨fun x => x.1, continuous_subtype_val⟩
  let f' : C((Set.univ : Set X), Y) := f.comp proj
  obtain ⟨g', hg_all, hfrel⟩ :=
    SP4TauCeti.exists_homotopicRel_forall_mapsTo_skeletonLT
      (C := (Set.univ : Set X)) (D := (∅ : Set X))
      (fun n => (Topology.CWComplex.skeletonLT (Set.univ : Set Y) (n : ℕ∞) : Set Y))
      step f' (by
        intro x hx
        simp only [Set.mem_empty_iff_false] at hx
        exact False.elim hx)
  let g : C(X, Y) := g'.comp incl
  refine ⟨g, ?_, ?_⟩
  · intro k x hx
    have hx' : (x : X) ∈ Topology.CWComplex.skeletonLT (Set.univ : Set X)
        ((k + 1 : ℕ) : ℕ∞) := by
      simpa [Topology.CWComplex.skeleton] using hx
    have hxmem : (⟨x, by simp⟩ : (Set.univ : Set X)) ∈
        {x : (Set.univ : Set X) | (x : X) ∈
          Topology.CWComplex.skeletonLT (Set.univ : Set X) ((k + 1 : ℕ) : ℕ∞)} := hx'
    have hgmem := hg_all (k + 1) hxmem
    change g' (incl x) ∈ Topology.CWComplex.skeleton (Set.univ : Set Y) k
    simpa [Topology.CWComplex.skeleton, g, incl] using hgmem
  · have hf' : f'.comp incl = f := by ext x; rfl
    have hg' : g'.comp incl = g := by ext x; rfl
    have hhom' : f'.Homotopic g' := homotopicRel_empty.mp hfrel
    have hcomp : (f'.comp incl).Homotopic (g'.comp incl) :=
      ⟨hhom'.some.compContinuousMap incl⟩
    simpa [hf', hg'] using hcomp
