-- Prove2me | Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
-- name    : CVQKD_Components_OpticalRegrouping
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:48.061172+00:00
-- url     : https://prove2.me/theorems/b202b2da-08bb-59aa-a0ea-a4b28c531331
-- title:
--   CVQKD definitions for Components / OpticalRegrouping
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OpticalRegrouping` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Ordinary optical coherent products under the original full AB/copy mode permutation, and exact coherent kernels of the actual retained Eve vector. Specifically, it provides `fullAmplitude`, `fullAmplitude_inl_one`, `fullAmplitude_inl_zero`, `fullAmplitude_inr_one`, `fullAmplitude_inr_zero`, `fullAmplitude_norm_sq`, `opticalCoeff_fullAmplitude`, `opticalCoeff_renameAmplitude`, `opticalCoeff_sumAmplitude`, `opticalCoupling_full_record`, and 6 further auxiliary declarations (16 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OpticalRegrouping` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OpticalRegrouping.lean#L17-L127

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_a6.hex_f3.Def_CVQKD_Components_OpticalKernel
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Ordinary optical coherent products under the original full AB/copy mode
permutation, and exact coherent kernels of the actual retained Eve vector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Invariant CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

section Generic
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

def renameAmplitude (e : M ≃ N) (α : Amplitudes M) : Amplitudes N :=
  WithLp.toLp 2 (fun j => α (e.symm j))

omit [DecidableEq M] [DecidableEq N] in
theorem renameAmplitude_norm_sq (e : M ≃ N) (α : Amplitudes M) :
    ‖renameAmplitude e α‖ ^ 2 = ‖α‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, renameAmplitude]
  exact e.symm.sum_comp (fun i => ‖α i‖ ^ 2)

omit [DecidableEq M] [DecidableEq N] in
theorem opticalCoeff_renameAmplitude (e : M ≃ N) (α : Amplitudes M)
    (d : Occupation M) :
    opticalCoeff (renameAmplitude e α) (Finsupp.equivMapDomain e d) =
      opticalCoeff α d := by
  rw [opticalCoeff, renameAmplitude_norm_sq, opticalCoeff]
  congr 1
  simp only [exponentialCoeff, occupationWeight_equivMapDomain,
    Finsupp.equivMapDomain_apply, renameAmplitude]
  congr 1
  exact e.symm.prod_comp (fun i => α i ^ d i)

def sumAmplitude (α : Amplitudes M) (β : Amplitudes N) : Amplitudes (M ⊕ N) :=
  WithLp.toLp 2 (Sum.elim α β)

omit [DecidableEq M] [DecidableEq N] in
theorem sumAmplitude_norm_sq (α : Amplitudes M) (β : Amplitudes N) :
    ‖sumAmplitude α β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  simp [sumAmplitude, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]

omit [DecidableEq M] [DecidableEq N] in
theorem opticalCoeff_sumAmplitude (α : Amplitudes M) (β : Amplitudes N)
    (d : Occupation M) (e : Occupation N) :
    opticalCoeff (sumAmplitude α β) (d.sumElim e) = opticalCoeff α d * opticalCoeff β e := by
  rw [opticalCoeff, sumAmplitude_norm_sq]
  simp only [opticalCoeff, exponentialCoeff,
    occupationWeight_sumElim, Complex.ofReal_mul, sumAmplitude,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finsupp.sumElim_inl, Finsupp.sumElim_inr]
  have he : Real.exp (-(‖α‖ ^ 2 + ‖β‖ ^ 2) / 2) =
      Real.exp (-‖α‖ ^ 2 / 2) * Real.exp (-‖β‖ ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, Complex.ofReal_mul]
  ring

end Generic

/-- Literal full physical amplitude with honest AB and full canonical copy. -/
def fullAmplitude (n : ℕ) (α β : Amplitudes (ABModes n)) : Amplitudes (PhysicalModes n) :=
  renameAmplitude (regroupABCopy n).symm (sumAmplitude α β)

theorem fullAmplitude_norm_sq (n : ℕ) (α β : Amplitudes (ABModes n)) :
    ‖fullAmplitude n α β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  rw [fullAmplitude, renameAmplitude_norm_sq, sumAmplitude_norm_sq]

@[simp] theorem fullAmplitude_inl_zero (n : ℕ) (α β : Amplitudes (ABModes n)) (r : Fin n) :
    fullAmplitude n α β (Sum.inl (r,0)) = α (r,0) := rfl

@[simp] theorem fullAmplitude_inl_one (n : ℕ) (α β : Amplitudes (ABModes n)) (r : Fin n) :
    fullAmplitude n α β (Sum.inl (r,1)) = β (r,1) := rfl

@[simp] theorem fullAmplitude_inr_zero (n : ℕ) (α β : Amplitudes (ABModes n)) (r : Fin n) :
    fullAmplitude n α β (Sum.inr (r,0)) = α (r,1) := rfl

@[simp] theorem fullAmplitude_inr_one (n : ℕ) (α β : Amplitudes (ABModes n)) (r : Fin n) :
    fullAmplitude n α β (Sum.inr (r,1)) = β (r,0) := rfl

theorem opticalCoeff_fullAmplitude (n : ℕ) (α β : Amplitudes (ABModes n))
    (d e : Occupation (ABModes n)) :
    opticalCoeff (fullAmplitude n α β) (pairedOccupation n d e) =
      opticalCoeff α d * opticalCoeff β e := by
  rw [fullAmplitude, pairedOccupation, opticalCoeff_renameAmplitude,
    opticalCoeff_sumAmplitude]

/-- Complete Hilbert-space product identity, coefficient by coefficient. -/
theorem physicalEveEquiv_opticalCoherent (n : ℕ) (α β : Amplitudes (ABModes n)) :
    physicalEveEquiv n (opticalCoherent (fullAmplitude n α β)) =
      eveProduct (opticalCoherent α) (opticalCoherent β) := by
  apply lp.ext
  funext d
  apply lp.ext
  funext e
  simp only [physicalEveEquiv_apply, opticalCoherent_apply, opticalCoeff_fullAmplitude,
    eveProduct_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

/-- Actual retained-Eve bra kernel before acceptance, with the unchanged Bob
record conjugation and the entire canonical copy. -/
theorem retainedVector_opticalKernel (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (z : Records n) (β : Amplitudes (ABModes n)) :
    inner ℂ (opticalCoherent β) (retainedVector n Λ z) =
      opticalGaussianAmplitude n Λ (fullAmplitude n (recordAmplitude n z.1 z.2) β) := by
  change inner ℂ (opticalCoherent β)
    ((eveKet (opticalCoherent (recordAmplitude n z.1 z.2))).adjoint
      (physicalEveEquiv n (normalizedCoherent n Λ))) = _
  rw [ContinuousLinearMap.adjoint_inner_right, eveKet_apply,
    ← physicalEveEquiv_opticalCoherent,
    (physicalEveEquiv n).inner_map_map,
    opticalCoherent_inner_normalizedCoherent n hn Λ hΛ]

/-- The explicit four-species coupling after the actual honest/copy regrouping. -/
theorem opticalCoupling_full_record (n : ℕ) (Λ : ParameterMatrix)
    (x y : Outcome n) (β : Amplitudes (ABModes n)) :
    opticalCoupling n Λ (fullAmplitude n (recordAmplitude n x y) β) =
      ∑ r : Fin n,
        (Λ 0 0 * conj (x r) * y r + Λ 0 1 * conj (x r) * conj (β (r,0)) +
          Λ 1 0 * conj (β (r,1)) * y r + Λ 1 1 * conj (β (r,1)) * conj (β (r,0))) := by
  simp only [opticalCoupling, Fin.sum_univ_two, fullAmplitude_inl_zero,
    fullAmplitude_inl_one, fullAmplitude_inr_zero, fullAmplitude_inr_one,
    recordAmplitude_zero, recordAmplitude_one, starRingEnd_self_apply, add_assoc]

end CVQKD.Components


