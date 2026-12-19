-- Prove2me | Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
-- name    : CVQKD_Components_OneModeDisplacement
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:38.479056+00:00
-- url     : https://prove2.me/theorems/df5a2664-51fa-53f2-adef-7a47295a4ab4
-- title:
--   CVQKD definitions for Components / OneModeDisplacement
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OneModeDisplacement` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The one-mode displacement on the existing completed occupation space. Its Weyl phase preserves the optical Gram matrix, giving a dense-span isometric extension whose inverse is the displacement by the negative shift. Specifically, it provides `displacedCoherentCombination`, `displacedCoherentCombination_inner`, `displacedCoherentCombination_norm`, `displacement`, `displacementMap`, `displacementMap_coherent`, `displacementMap_combination`, `displacementMap_neg_comp`, `displacementMap_norm`, `displacement_coherent`, and 9 further auxiliary declarations (19 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OneModeDisplacement` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneModeDisplacement.lean#L14-L153

import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent

/-! The one-mode displacement on the existing completed occupation space.
Its Weyl phase preserves the optical Gram matrix, giving a dense-span
isometric extension whose inverse is the displacement by the negative shift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne

def oneModeCoherent (z : ℂ) : Space (Fin 1) := opticalCoherent (oneModeAmplitude z)

theorem oneModeCoherent_inner (z w : ℂ) :
    inner ℂ (oneModeCoherent z) (oneModeCoherent w) =
      Complex.exp (-((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2 + conj z * w) := by
  rw [oneModeCoherent, oneModeCoherent, opticalCoherent_inner]
  simp only [oneCopyAlice_norm_sq, PiLp.inner_apply, Fin.sum_univ_one,
    oneModeAmplitude_apply, RCLike.inner_apply]
  rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem oneMode_norm_sq_cast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

def weylPhase (m z : ℂ) : ℂ := Complex.exp ((m * conj z - conj m * z) / 2)

theorem weylPhase_gram (m z w : ℂ) :
    inner ℂ (weylPhase m z • oneModeCoherent (z + m))
      (weylPhase m w • oneModeCoherent (w + m)) =
        inner ℂ (oneModeCoherent z) (oneModeCoherent w) := by
  rw [inner_smul_left, inner_smul_right, oneModeCoherent_inner, oneModeCoherent_inner]
  simp only [weylPhase, ← Complex.exp_conj]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_sub, map_mul, map_add, starRingEnd_self_apply, map_ofNat,
    Complex.ofReal_add, oneMode_norm_sq_cast]
  ring

theorem weylPhase_neg_cancel (m z : ℂ) : weylPhase m z * weylPhase (-m) (z + m) = 1 := by
  rw [weylPhase, weylPhase, ← Complex.exp_add]
  have h : (m * conj z - conj m * z) / 2 +
      (-m * conj (z + m) - conj (-m) * (z + m)) / 2 = 0 := by
    simp only [map_add, map_neg]
    ring
  rw [h, Complex.exp_zero]

def oneModeCoherentCombination : (ℂ →₀ ℂ) →ₗ[ℂ] Space (Fin 1) :=
  Finsupp.linearCombination ℂ oneModeCoherent

def displacedCoherentCombination (m : ℂ) : (ℂ →₀ ℂ) →ₗ[ℂ] Space (Fin 1) :=
  Finsupp.linearCombination ℂ (fun z => weylPhase m z • oneModeCoherent (z + m))

theorem oneModeCoherentCombination_denseRange : DenseRange oneModeCoherentCombination := by
  have ho : (Submodule.span ℂ (Set.range oneModeCoherent))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    apply eq_zero_of_optical_inner_eq_zero
    intro α
    rw [← oneModeAmplitude_eq α]
    exact (Submodule.mem_orthogonal _ v).mp hv (oneModeCoherent (α 0))
      (Submodule.subset_span ⟨α 0, rfl⟩)
  have hd : (Submodule.span ℂ (Set.range oneModeCoherent)).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, ho]
    simp
  change Dense (Set.range oneModeCoherentCombination)
  change Dense (LinearMap.range oneModeCoherentCombination : Set (Space (Fin 1)))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  simpa only [oneModeCoherentCombination, Finsupp.range_linearCombination] using hd

theorem displacedCoherentCombination_inner (m : ℂ) (p q : ℂ →₀ ℂ) :
    inner ℂ (displacedCoherentCombination m p) (displacedCoherentCombination m q) =
      inner ℂ (oneModeCoherentCombination p) (oneModeCoherentCombination q) := by
  simp only [displacedCoherentCombination, oneModeCoherentCombination,
    Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro w _
  have h := weylPhase_gram m w z
  simp only [inner_smul_left, inner_smul_right] at h
  calc
    _ = conj (p w) * q z * (weylPhase m z *
        (conj (weylPhase m w) * inner ℂ (oneModeCoherent (w + m)) (oneModeCoherent (z + m)))) := by ring
    _ = _ := by rw [h]; ring

theorem displacedCoherentCombination_norm (m : ℂ) (p : ℂ →₀ ℂ) :
    ‖displacedCoherentCombination m p‖ = ‖oneModeCoherentCombination p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    displacedCoherentCombination_inner]

def displacementMap (m : ℂ) : Space (Fin 1) →L[ℂ] Space (Fin 1) :=
  (displacedCoherentCombination m).extendOfNorm oneModeCoherentCombination

theorem displacementMap_combination (m : ℂ) (p : ℂ →₀ ℂ) :
    displacementMap m (oneModeCoherentCombination p) = displacedCoherentCombination m p := by
  apply LinearMap.extendOfNorm_eq oneModeCoherentCombination_denseRange
  exact ⟨1, fun q => by simpa using (displacedCoherentCombination_norm m q).le⟩

theorem displacementMap_coherent (m z : ℂ) :
    displacementMap m (oneModeCoherent z) = weylPhase m z • oneModeCoherent (z + m) := by
  have h := displacementMap_combination m (Finsupp.single z 1)
  simpa only [oneModeCoherentCombination, displacedCoherentCombination,
    Finsupp.linearCombination_single, one_smul] using h

theorem displacementMap_norm (m : ℂ) (x : Space (Fin 1)) : ‖displacementMap m x‖ = ‖x‖ := by
  refine oneModeCoherentCombination_denseRange.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [displacementMap_combination, displacedCoherentCombination_norm]

theorem displacementMap_neg_comp (m : ℂ) :
    (displacementMap (-m)).comp (displacementMap m) = ContinuousLinearMap.id ℂ (Space (Fin 1)) := by
  apply operator_eq_of_opticalKernel_eq
  intro α β
  rw [← oneModeAmplitude_eq β]
  change inner ℂ (opticalCoherent α)
    (displacementMap (-m) (displacementMap m (oneModeCoherent (β 0)))) =
      inner ℂ (opticalCoherent α) (oneModeCoherent (β 0))
  rw [displacementMap_coherent, map_smul, displacementMap_coherent,
    smul_smul, weylPhase_neg_cancel]
  simp only [add_neg_cancel_right, one_smul]

/-- The actual one-mode Weyl displacement, including its inverse on the completed space. -/
def displacement (m : ℂ) : Space (Fin 1) ≃ₗᵢ[ℂ] Space (Fin 1) where
  toLinearEquiv :=
    { (displacementMap m).toLinearMap with
      invFun := displacementMap (-m)
      left_inv := fun x => by
        exact congrArg (fun T : Space (Fin 1) →L[ℂ] Space (Fin 1) => T x)
          (displacementMap_neg_comp m)
      right_inv := fun x => by
        change displacementMap m (displacementMap (-m) x) = x
        have h := congrArg (fun T : Space (Fin 1) →L[ℂ] Space (Fin 1) => T x)
          (displacementMap_neg_comp (-m))
        simpa only [neg_neg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h }
  norm_map' := displacementMap_norm m

theorem displacement_coherent (m z : ℂ) :
    displacement m (oneModeCoherent z) = weylPhase m z • oneModeCoherent (z + m) :=
  displacementMap_coherent m z

theorem displacement_symm_coherent (m z : ℂ) :
    (displacement m).symm (oneModeCoherent z) = weylPhase (-m) z • oneModeCoherent (z - m) := by
  change displacementMap (-m) (oneModeCoherent z) = _
  simpa only [sub_eq_add_neg] using displacementMap_coherent (-m) z

end CVQKD.Components


