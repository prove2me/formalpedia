-- Prove2me | Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
-- name    : GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:10:48.995735+00:00
-- url     : https://prove2.me/theorems/a195668d-1b6a-4d78-a49b-737653e626e9
-- title:
--   Exists Chart Forms Iff Is Form System
-- statement:
--   Definitions and structural lemmas for Exists Chart Forms Iff Is Form System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/ExistsChartFormsIffIsFormSystem.lean

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Theorems.hex_51.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_div_chartPow_95de0a7ff9a8
import Theorems.hex_f9.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_mem_chartRing_iff_3fb103c644b9
import Theorems.hex_e2.hex_13.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_mkF_11dd0b252176
import Theorems.hex_8e.hex_84.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isOfDegree_iff_3652ab92fe78

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
namespace AddBlockData
def ofObjects (D : Heights.AddBlockData P) : AddBlockData P where
  deg := D.deg
  m := D.size
  x j := funFieldEquiv P (D.elt j)
  homog j := (isOfDegree_iff P D.deg (D.elt j)).1 (D.elt_deg j)
  chart c hc j := by
    rw [← funFieldEquiv_div_chartPow, funFieldEquiv_mem_chartRing_iff]
    exact D.chart_mem c hc j
  unit c hc := by
    obtain ⟨u, hu, hsum⟩ := D.generating c hc
    refine ⟨fun j ↦ funFieldEquiv P (u j), fun j ↦ (funFieldEquiv_mem_chartRing_iff P c _).2 (hu j),
      ?_⟩
    simp only [← funFieldEquiv_div_chartPow, ← map_mul, ← map_sum, hsum, map_one]
def toObjects (D : AddBlockData P) : Heights.AddBlockData P where
  deg := D.deg
  size := D.m
  elt j := (funFieldEquiv P).symm (D.x j)
  elt_deg j := (isOfDegree_iff P D.deg _).2 (by rw [RingEquiv.apply_symm_apply]; exact D.homog j)
  chart_mem c hc j := by
    rw [← funFieldEquiv_mem_chartRing_iff, funFieldEquiv_div_chartPow, RingEquiv.apply_symm_apply]
    exact D.chart c hc j
  generating c hc := by
    obtain ⟨u, hu, hsum⟩ := D.unit c hc
    refine ⟨fun j ↦ (funFieldEquiv P).symm (u j), fun j ↦ ?_, ?_⟩
    · rw [← funFieldEquiv_mem_chartRing_iff, RingEquiv.apply_symm_apply]
      exact hu j
    · apply (funFieldEquiv P).injective
      simp only [map_sum, map_mul, funFieldEquiv_div_chartPow, RingEquiv.apply_symm_apply, map_one]
      exact hsum
end AddBlockData
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
omit [Fintype ι] in

theorem isWeightedHomogeneous_toNat {f : MvPolynomial (Coord n) ℤ} {d : ι → ℕ} {a : ι → ℤ}
    (h : ∃ δ : ι → ℕ, IsWeightedHomogeneous (coordDeg n) f δ ∧ ∀ k, (δ k : ℤ) = d k + a k) :
    IsWeightedHomogeneous (coordDeg n) f (fun k ↦ ((d k : ℤ) + a k).toNat) := by
  obtain ⟨δ, hδ, hδk⟩ := h
  have e : (fun k ↦ ((d k : ℤ) + a k).toNat) = δ := by
    funext k
    have := hδk k
    omega
  rw [e]
  exact hδ
namespace ChartForms
variable {D : AddBlockData P}
theorem isFormSystem (G : ChartForms D) : (toObjects D).IsFormSystem G.d G.g where
  pos := G.d_pos
  nonneg := G.dn_nonneg
  homog c j := by
    refine ⟨fun k ↦ ((G.d k : ℤ) + D.deg k).toNat, ?_, fun k ↦ ?_⟩
    · by_cases hc : IsLive P c
      · exact G.g_homog c hc j
      · rw [G.g_dead c hc j]
        exact isWeightedHomogeneous_zero ℤ _ _
    · have := G.dn_nonneg k
      show (((G.d k : ℤ) + D.deg k).toNat : ℤ) = G.d k + D.deg k
      omega
  value c hc j := by
    apply (funFieldEquiv P).injective
    rw [map_mul, funFieldEquiv_mkF, funFieldEquiv_mkF]
    exact (G.g_val c hc j).trans (congrArg _ (RingEquiv.apply_symm_apply _ _).symm)
  dead c hc j := G.g_dead c hc j
def ofFormSystem {D : Heights.AddBlockData P} {d : ι → ℕ}
    {g : ((k : ι) → Fin (n k + 1)) → Fin (D.size + 1) → MvPolynomial (Coord n) ℤ}
    (h : D.IsFormSystem d g) : ChartForms (ofObjects D) where
  d := d
  d_pos := h.pos
  dn_nonneg := h.nonneg
  g := g
  g_homog c _ j := isWeightedHomogeneous_toNat (h.homog c j)
  g_val c hc j := by
    show val P (g c j) = val P (chartMonomial c d) * funFieldEquiv P (D.elt j)
    rw [← funFieldEquiv_mkF, ← funFieldEquiv_mkF, ← map_mul, h.value c hc j]
  g_dead c hc j := h.dead c hc j
def ofToObjects {d : ι → ℕ}
    {g : ((k : ι) → Fin (n k + 1)) → Fin (D.m + 1) → MvPolynomial (Coord n) ℤ}
    (h : (toObjects D).IsFormSystem d g) : ChartForms D where
  d := d
  d_pos := h.pos
  dn_nonneg := h.nonneg
  g := g
  g_homog c _ j := isWeightedHomogeneous_toNat (h.homog c j)
  g_val c hc j := by
    have e := congrArg (funFieldEquiv P) (h.value c hc j)
    rw [map_mul, funFieldEquiv_mkF, funFieldEquiv_mkF] at e
    rw [e]
    exact congrArg _ (RingEquiv.apply_symm_apply _ _)
  g_dead c hc j := h.dead c hc j
end ChartForms
section Metric
variable {D : AddBlockData P}
end Metric
example (k₀ : ι) (e : ℕ) :
    (toObjects (powBlock n k₀ e)).IsFormSystem (powChartForms n k₀ e).d (powChartForms n k₀ e).g :=
  (powChartForms n k₀ e).isFormSystem
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close


