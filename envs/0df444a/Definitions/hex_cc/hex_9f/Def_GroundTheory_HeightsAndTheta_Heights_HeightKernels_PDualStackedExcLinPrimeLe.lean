-- Prove2me | Definitions.hex_cc.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:33:19.978225+00:00
-- url     : https://prove2.me/theorems/cc9f1450-d1cf-50b8-8144-1462f2144a41
-- title:
--   PDual Stacked Exc Lin Prime Le
-- statement:
--   Definitions and structural lemmas for PDual Stacked Exc Lin Prime Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcLinPrimeLe.lean

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Theorems.hex_b8.hex_53.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_IsLinAt_sub_db7695bc9a77
import Theorems.hex_6d.hex_71.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_469d781d70ac
import Theorems.hex_f7.hex_36.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_coeff_stacked_2ebcaf23f36a
import Theorems.hex_69.hex_74.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_formCoord_smul_548684b34c2e
import Theorems.hex_6b.hex_44.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_X_6d8526629de1
import Theorems.hex_21.hex_07.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_linD_5e30934e65e2
import Theorems.hex_d9.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_mem_99236d2a2f34
import Theorems.hex_07.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_isLinAt_linD_651f125f7cf5
import Theorems.hex_30.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_quad_ae3b2d1fb0be
import Theorems.hex_9a.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_mem_dualIdeal_of_isLinAt_zero_d26033623c82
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
namespace StackedExceptionalLinearPrimeBound
open StackedExceptionalFirstGeometric
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
def linS (m : T → ℤ) : MRing (stackedBlocks T) := ∑ t, C (m t) * graphSecond t
theorem linD_add (m n : T → ℤ) : linD (m + n) = linD m + linD n := by
  simp [linD, add_mul, Finset.sum_add_distrib]
theorem linD_sub (m n : T → ℤ) : linD (m - n) = linD m - linD n := by
  simp [linD, sub_mul, Finset.sum_sub_distrib]
theorem linD_zero : linD (0 : T → ℤ) = 0 := by
  simp [linD]
theorem linD_single (c : T) : linD (Pi.single c 1 : T → ℤ) = X ⟨(), c⟩ := by
  simp [linD, Pi.single_apply]
theorem linS_add (m n : T → ℤ) : linS (m + n) = linS m + linS n := by
  simp [linS, add_mul, Finset.sum_add_distrib]
theorem linD_mem_base {F F' : HermLattice K i} {b : Module.Basis T ℤ (dualLattice F)}
    {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (n : T → ℤ)
    (hn : ∑ s, n s • (b' s : Fin i → K) ∈ dualLattice F) : fstEmb (linD n) ∈ stackedBase b' a := by
  obtain ⟨m, hm⟩ := exists_coeff_stacked hab hn
  have hlin : IsLinAt b' (linD n - linD fun s => m s * a s) 0 := by
    have := (isLinAt_linD b' n).sub (isLinAt_linD b' fun s => m s * a s)
    rwa [hm, sub_self] at this
  have hle : stackedGraph b' a ≤ stackedBase b' a := le_sup_left
  have hsp : Ideal.span (Set.range fun t => C (a t) * graphFirst t) ≤ stackedBase b' a := le_sup_right
  have h1 := hle (fstEmb_mem a (mem_dualIdeal_of_isLinAt_zero hlin))
  have h2 : fstEmb (linD fun s => m s * a s) ∈ stackedBase b' a := by
    rw [fstEmb_linD]
    refine Ideal.sum_mem _ fun s _ => ?_
    rw [C_mul, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hsp (Ideal.subset_span ⟨s, rfl⟩))
  have := Ideal.add_mem _ h1 h2
  rwa [map_sub, sub_add_cancel] at this
theorem quad_mem_graph {F' : HermLattice K i} {b' : Module.Basis T ℤ (dualLattice F')} (a : T → ℤ)
    (n₁ n₂ n₃ n₄ : T → ℤ)
    (hq : formCoord (∑ s, n₁ s • (b' s : Fin i → K)) * formCoord (∑ s, n₂ s • (b' s : Fin i → K)) =
      formCoord (∑ s, n₃ s • (b' s : Fin i → K)) * formCoord (∑ s, n₄ s • (b' s : Fin i → K))) :
    fstEmb (linD n₁) * fstEmb (linD n₂) - fstEmb (linD n₃) * fstEmb (linD n₄) ∈ stackedGraph b' a := by
  have := fstEmb_mem a (mem_dualIdeal_of_isLinAt_quad (isLinAt_linD b' n₁) (isLinAt_linD b' n₂)
    (isLinAt_linD b' n₃) (isLinAt_linD b' n₄) hq)
  rwa [map_sub, map_mul, map_mul] at this
section Prime
variable {F F' : HermLattice K i} (P : Ideal (MRing (stackedBlocks T))) [P.IsPrime]
abbrev FracP := FractionRing (MRing (stackedBlocks T) ⧸ P)
def toFrac : MRing (stackedBlocks T) →+* FracP P :=
  (algebraMap (MRing (stackedBlocks T) ⧸ P) (FracP P)).comp (Ideal.Quotient.mk P)
theorem toFrac_eq_zero {f : MRing (stackedBlocks T)} : toFrac P f = 0 ↔ f ∈ P := by
  rw [toFrac, RingHom.comp_apply, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
theorem toFrac_eq_of_sub_mem {f g : MRing (stackedBlocks T)} (h : f - g ∈ P) : toFrac P f = toFrac P g := by
  rw [← sub_eq_zero, ← map_sub, toFrac_eq_zero]
  exact h
def coef (b' : Module.Basis T ℤ (dualLattice F')) (c : T) (μ : 𝓞 K) : T → ℤ :=
  (exists_coeff b' (smul_mem_dual F' μ (b' c).2)).choose
theorem coef_spec (b' : Module.Basis T ℤ (dualLattice F')) (c : T) (μ : 𝓞 K) :
    ∑ s, coef b' c μ s • (b' s : Fin i → K) = algebraMap (𝓞 K) K μ • (b' c : Fin i → K) :=
  (exists_coeff b' (smul_mem_dual F' μ (b' c).2)).choose_spec
theorem sum_single_smul (b' : Module.Basis T ℤ (dualLattice F')) (c : T) :
    ∑ s, (Pi.single c 1 : T → ℤ) s • (b' s : Fin i → K) = b' c := by
  simp [Pi.single_apply]
def theta (b' : Module.Basis T ℤ (dualLattice F')) (c : T) (μ : 𝓞 K) : FracP P :=
  toFrac P (fstEmb (linD (coef b' c μ))) / toFrac P (graphFirst c)
variable {P}
theorem toFrac_graphFirst_ne {c : T} (hc : graphFirst c ∉ P) : toFrac P (graphFirst c) ≠ 0 :=
  fun h => hc ((toFrac_eq_zero P).mp h)
theorem theta_mul {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (hP : stackedBase b' a ≤ P) {c : T}
    (hc : graphFirst c ∉ P) (μ : 𝓞 K) (n : T → ℤ)
    (hn : ∑ s, n s • (b' s : Fin i → K) = algebraMap (𝓞 K) K μ • (b' c : Fin i → K)) :
    theta P b' c μ * toFrac P (graphFirst c) = toFrac P (fstEmb (linD n)) := by
  rw [theta, div_mul_cancel₀ _ (toFrac_graphFirst_ne hc)]
  apply toFrac_eq_of_sub_mem
  rw [← map_sub, ← linD_sub]
  apply hP
  apply linD_mem_base hab
  have : ∑ s, (coef b' c μ - n) s • (b' s : Fin i → K) = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, coef_spec, hn, sub_self]
  rw [this]
  exact zero_mem _
def thetaHom {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (hP : stackedBase b' a ≤ P) {c : T}
    (hc : graphFirst c ∉ P) : 𝓞 K →+* FracP P where
  toFun := theta P b' c
  map_one' := by
    apply mul_right_cancel₀ (toFrac_graphFirst_ne hc)
    rw [theta_mul hab hP hc 1 (Pi.single c 1) (by rw [sum_single_smul, map_one, one_smul]), one_mul,
      linD_single, fstEmb_X]
  map_mul' μ ν := by
    apply mul_right_cancel₀ (mul_ne_zero (toFrac_graphFirst_ne hc) (toFrac_graphFirst_ne hc))
    have e1 := theta_mul hab hP hc (μ * ν) _ (coef_spec b' c (μ * ν))
    have e2 := theta_mul hab hP hc μ _ (coef_spec b' c μ)
    have e3 := theta_mul hab hP hc ν _ (coef_spec b' c ν)
    have hform : formCoord (∑ s, coef b' c (μ * ν) s • (b' s : Fin i → K)) *
        formCoord (∑ s, (Pi.single c 1 : T → ℤ) s • (b' s : Fin i → K)) =
        formCoord (∑ s, coef b' c μ s • (b' s : Fin i → K)) *
          formCoord (∑ s, coef b' c ν s • (b' s : Fin i → K)) := by
      rw [coef_spec, coef_spec, coef_spec, sum_single_smul, formCoord_smul, formCoord_smul, formCoord_smul,
        map_mul, C_mul, map_mul]
      ring
    have hq := toFrac_eq_of_sub_mem P (hP ((le_sup_left : stackedGraph b' a ≤ stackedBase b' a)
      (quad_mem_graph a _ _ _ _ hform)))
    rw [map_mul, map_mul, linD_single, fstEmb_X, ← e1, ← e2, ← e3] at hq
    linear_combination hq
  map_zero' := by
    have h := theta_mul hab hP hc 0 0 (by simp)
    rw [linD_zero, map_zero, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (toFrac_graphFirst_ne hc)
  map_add' μ ν := by
    apply mul_right_cancel₀ (toFrac_graphFirst_ne hc)
    rw [theta_mul hab hP hc (μ + ν) (coef b' c μ + coef b' c ν)
        (by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, coef_spec, map_add]),
      add_mul, theta_mul hab hP hc μ _ (coef_spec b' c μ), theta_mul hab hP hc ν _ (coef_spec b' c ν),
      linD_add, map_add, map_add]
end Prime
section Second
variable {F F' : HermLattice K i} {P : Ideal (MRing (stackedBlocks T))} [P.IsPrime]
variable (P) in

def secVal (b : Module.Basis T ℤ (dualLattice F)) : dualLattice F →+ FracP P :=
  AddMonoidHom.mk' (fun ψ => toFrac P (linS fun t => b.repr ψ t)) (by
    intro ψ χ
    show toFrac P (linS _) = toFrac P (linS _) + toFrac P (linS _)
    rw [← map_add, ← linS_add]
    congr 2
    funext t
    simp)
end Second
end StackedExceptionalLinearPrimeBound
end
end GroundTheory.Heights₂.Heights


