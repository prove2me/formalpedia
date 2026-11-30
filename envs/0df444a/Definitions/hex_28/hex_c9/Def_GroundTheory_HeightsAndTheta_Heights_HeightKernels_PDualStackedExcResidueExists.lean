-- Prove2me | Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:29:48.353734+00:00
-- url     : https://prove2.me/theorems/28c95c12-5fd6-5f52-b017-2eb9760150cc
-- title:
--   PDual Stacked Exc Residue Exists
-- statement:
--   Definitions and structural lemmas for PDual Stacked Exc Residue Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcResidueExists.lean

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_d7.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeModPrime
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Theorems.hex_71.hex_99.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_sub_mem_dual_949fb871b5fa
import Theorems.hex_9d.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open NumberField StackedExceptionalFirstGeometric
noncomputable section
namespace StackedExceptionalResidueExists
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {F F' : HermLattice K i}
def annIdeal (F : HermLattice K i) (φc : Fin i → K) : Ideal (𝓞 K) where
  carrier := {μ | algebraMap (𝓞 K) K μ • φc ∈ dualLattice F}
  add_mem' {a b} ha hb := by
    show algebraMap (𝓞 K) K (a + b) • φc ∈ dualLattice F
    rw [map_add, add_smul]
    exact add_mem ha hb
  zero_mem' := by
    show algebraMap (𝓞 K) K 0 • φc ∈ dualLattice F
    rw [map_zero, zero_smul]
    exact zero_mem _
  smul_mem' c x hx := by
    show algebraMap (𝓞 K) K (c * x) • φc ∈ dualLattice F
    rw [map_mul, mul_smul]
    exact smul_mem_dual F c hx
theorem mem_annIdeal {φc : Fin i → K} {μ : 𝓞 K} :
    μ ∈ annIdeal F φc ↔ algebraMap (𝓞 K) K μ • φc ∈ dualLattice F := Iff.rfl
theorem mk_eq_of {φc φ : Fin i → K} {l l' : 𝓞 K} (h : φ - algebraMap (𝓞 K) K l • φc ∈ dualLattice F)
    (h' : φ - algebraMap (𝓞 K) K l' • φc ∈ dualLattice F) :
    Ideal.Quotient.mk (annIdeal F φc) l = Ideal.Quotient.mk (annIdeal F φc) l' := by
  rw [Ideal.Quotient.eq, mem_annIdeal, map_sub, sub_smul]
  have e : algebraMap (𝓞 K) K l • φc - algebraMap (𝓞 K) K l' • φc =
      (φ - algebraMap (𝓞 K) K l' • φc) - (φ - algebraMap (𝓞 K) K l • φc) := by abel
  rw [e]
  exact sub_mem h' h
def coeff (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {φc : Fin i → K} (hc : φc ∈ dualLattice F') (hc' : φc ∉ dualLattice F) (φ : dualLattice F') : 𝓞 K :=
  (exists_sub_mem_dual hlt hcov hc hc' φ.2).choose
theorem coeff_spec (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {φc : Fin i → K} (hc : φc ∈ dualLattice F') (hc' : φc ∉ dualLattice F) (φ : dualLattice F') :
    (φ : Fin i → K) - algebraMap (𝓞 K) K (coeff hlt hcov hc hc' φ) • φc ∈ dualLattice F :=
  (exists_sub_mem_dual hlt hcov hc hc' φ.2).choose_spec
def rhoDual (hlt : F'.lattice < F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {φc : Fin i → K} (hc : φc ∈ dualLattice F') (hc' : φc ∉ dualLattice F) :
    dualLattice F' →+ 𝓞 K ⧸ annIdeal F φc where
  toFun φ := Ideal.Quotient.mk _ (coeff hlt hcov hc hc' φ)
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk (annIdeal F φc))]
    refine mk_eq_of (coeff_spec hlt hcov hc hc' 0) ?_
    rw [map_zero, zero_smul, sub_zero]
    exact zero_mem _
  map_add' φ ψ := by
    rw [← map_add]
    refine mk_eq_of (coeff_spec hlt hcov hc hc' (φ + ψ)) ?_
    have e : ((φ + ψ : dualLattice F') : Fin i → K) - algebraMap (𝓞 K) K
        (coeff hlt hcov hc hc' φ + coeff hlt hcov hc hc' ψ) • φc =
        ((φ : Fin i → K) - algebraMap (𝓞 K) K (coeff hlt hcov hc hc' φ) • φc) +
        ((ψ : Fin i → K) - algebraMap (𝓞 K) K (coeff hlt hcov hc hc' ψ) • φc) := by
      rw [Submodule.coe_add, map_add, add_smul]
      abel
    rw [e]
    exact add_mem (coeff_spec hlt hcov hc hc' φ) (coeff_spec hlt hcov hc hc' ψ)
end StackedExceptionalResidueExists
end
end GroundTheory.Heights₂.Heights


