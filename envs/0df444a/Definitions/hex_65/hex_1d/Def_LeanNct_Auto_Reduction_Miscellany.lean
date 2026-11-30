-- Prove2me | Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
-- name    : LeanNct_Auto_Reduction_Miscellany
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T03:56:07.588732+00:00
-- url     : https://prove2.me/theorems/651d7756-e3e7-56bb-8f5d-17849eecd4e2
-- title:
--   Miscellany
-- statement:
--   Definitions and structural lemmas for Miscellany, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
noncomputable def aux_oneRescaled (lambda : ℝ) (phi : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ lambda⁻¹ * phi (lambda⁻¹ * x)
noncomputable def aux_tBump (phi : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ deriv (fun u ↦ u * phi u) x
noncomputable def aux_twistedVariation {n : ℕ} (phi : ℝ → ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ≥0∞) (r : ℝ) (J : ℕ) : ℝ≥0∞ :=
  ⨆ t : {u : Fin (J + 1) → Set.Ioi (0 : ℝ) // StrictMono u},
    (∑ j : Fin J,
      (eLpNorm
        (fun x ↦ twistedAverageAtScale (t.1 j.succ) phi f x -
          twistedAverageAtScale (t.1 j.castSucc) phi f x) p volume) ^ r) ^ r⁻¹
def aux_scaleMul (lambda : ℝ) (hlambda : 0 < lambda)
    {J : ℕ} (t : {u : Fin (J + 1) → Set.Ioi (0 : ℝ) // StrictMono u}) :
    {u : Fin (J + 1) → Set.Ioi (0 : ℝ) // StrictMono u} :=
  ⟨fun j ↦ ⟨lambda * t.1 j, mul_pos hlambda (t.1 j).2⟩, by
    intro i j hij
    change lambda * (t.1 i : ℝ) < lambda * (t.1 j : ℝ)
    exact mul_lt_mul_of_pos_left (t.2 hij) hlambda⟩
def aux_normASum_E1ToReal : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
def aux_formPosFiber (d : ℕ)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (x : RealVector (d + 1)) (r : ℝ) : ℝ :=
  ∏ i : Fin (d + 1),
    F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
      (concatVector (d + 1) 1 (by omega)
        (fun _ : Fin 1 =>
          r - Auto.coordinateSum x)
        (eraseVector i x))
def aux_formPosShear (d : ℕ) :
    RealVector (d + 1) × (ℝ × ℝ) → RealVector (d + 1) × (ℝ × ℝ) :=
  fun q => (q.1, (q.2.2 + Auto.coordinateSum q.1,
    q.2.1 + Auto.coordinateSum q.1))
def aux_formPosShearInv (d : ℕ) :
    RealVector (d + 1) × (ℝ × ℝ) → RealVector (d + 1) × (ℝ × ℝ) :=
  fun q => (q.1, (q.2.2 - Auto.coordinateSum q.1,
    q.2.1 - Auto.coordinateSum q.1))
theorem aux_formPosShearInv_shear (d : ℕ)
    (q : RealVector (d + 1) × (ℝ × ℝ)) :
    aux_formPosShearInv d (aux_formPosShear d q) = q := by
  rcases q with ⟨x, a, b⟩
  simp [aux_formPosShear, aux_formPosShearInv]
theorem aux_formPosShear_shearInv (d : ℕ)
    (q : RealVector (d + 1) × (ℝ × ℝ)) :
    aux_formPosShear d (aux_formPosShearInv d q) = q := by
  rcases q with ⟨x, a, b⟩
  simp [aux_formPosShear, aux_formPosShearInv]
noncomputable def aux_formPosShearEquiv (d : ℕ) :
    RealVector (d + 1) × (ℝ × ℝ) ≃ᵐ RealVector (d + 1) × (ℝ × ℝ) where
  toFun := aux_formPosShear d
  invFun := aux_formPosShearInv d
  left_inv := aux_formPosShearInv_shear d
  right_inv := aux_formPosShear_shearInv d
  measurable_toFun := by
    convert (continuous_fst.prodMk
      (((continuous_snd.comp continuous_snd).add
        ((aux_continuous_coordinateSum (d + 1)).comp continuous_fst)).prodMk
        ((continuous_fst.comp continuous_snd).add
          ((aux_continuous_coordinateSum (d + 1)).comp continuous_fst)))).measurable using 1
    funext q
    rfl
  measurable_invFun := by
    convert (continuous_fst.prodMk
      (((continuous_snd.comp continuous_snd).sub
        ((aux_continuous_coordinateSum (d + 1)).comp continuous_fst)).prodMk
        ((continuous_fst.comp continuous_snd).sub
          ((aux_continuous_coordinateSum (d + 1)).comp continuous_fst)))).measurable using 1
    funext q
    rfl
def aux_formPosRaw (d : ℕ) (Psi : MKernel 1)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (p : (RealVector 1 × RealVector 1) × RealVector (d + 1)) : ℝ :=
  mToK 1 (by omega) Psi
      (p.1.2 - p.1.1, Auto.coordinateSum p.1.1 +
        Auto.coordinateSum p.2) *
    ∏ h : Fin 1 → Fin 2, ∏ i : Fin (d + 1),
      F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
        (prismPoint (n := d + 1) (k := 1) (by omega) (by omega) p.1 p.2 h i)
def aux_formPosTarget (d : ℕ) (Psi : MKernel 1)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (q : RealVector (d + 1) × (ℝ × ℝ)) : ℝ :=
  Psi ((fun _ : Fin 1 => q.2.1), fun _ : Fin 1 => q.2.2) *
    aux_formPosFiber d F q.1 q.2.1 * aux_formPosFiber d F q.1 q.2.2
noncomputable def C_phiJProperties : ℝ := 2 ^ 12 * C_uniPair
def aux_phiJ_profile (phi : SchwartzMap ℝ ℝ) : ℝ → ℂ :=
  FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))
def aux_phiJ_theta (phi0 phi1 : SchwartzMap ℝ ℝ) : ℝ → ℂ :=
  fun xi => aux_phiJ_profile phi0 ((2 : ℝ) ^ (-5 : ℤ) * xi) -
    aux_phiJ_profile phi1 ((2 : ℝ) ^ (5 : ℤ) * xi)
def aux_phiJ_thetaReal (phi0 phi1 : SchwartzMap ℝ ℝ) : ℝ → ℝ :=
  fun xi => (aux_phiJ_theta phi0 phi1 xi).re
def aux_phiJ_q (theta p : ℝ → ℝ) : ℝ → ℝ :=
  fun x => √(2 * theta x ^ 2 - p x)
def aux_phiJ_qComplex (q : ℝ → ℝ) : ℝ → ℂ := fun x => (q x : ℂ)
noncomputable def aux_phiJ_diagMap : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin 2 =>
      if i = 0 then
        (1 : ℝ →L[ℝ] ℝ)
      else
        (-1 : ℝ →L[ℝ] ℝ))).toLinearMap).toContinuousLinearMap
def aux_phiJ_P (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ) : ℝ → ℂ :=
  fun xi => FourierTransform.fourier
    (fun x : EuclideanSpace ℝ (Fin 2) => (Psi x : ℂ)) (WithLp.toLp 2 ![xi, -xi])
def aux_phiJ_p (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ) : ℝ → ℝ :=
  fun xi => (aux_phiJ_P Psi xi).re
end
end Auto


