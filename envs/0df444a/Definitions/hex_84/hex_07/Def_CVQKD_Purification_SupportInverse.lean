-- Prove2me | Definitions.hex_84.hex_07.Def_CVQKD_Purification_SupportInverse
-- name    : CVQKD_Purification_SupportInverse
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:04:42.50749+00:00
-- url     : https://prove2.me/theorems/84075b64-147d-5461-8907-969df0141ca4
-- title:
--   CVQKD definitions for Purification / SupportInverse
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.SupportInverse` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Finite spectral support and its inverse. The scalar inverse is totalized at zero; all identities below therefore include zero and singular matrices. Specifically, it provides `canonical_support_inverse`, `complementSupport_positive`, `finite_cfc_mul`, `mul_complementSupport`, `mul_spectralSupport`, `mul_supportInverse`, `spectralSupport`, `spectralSupport_hermitian`, `spectralSupport_mul`, `spectralSupport_mul_self`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.SupportInverse` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/SupportInverse.lean#L12-L120

import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization

/-! Finite spectral support and its inverse. The scalar inverse is totalized
at zero; all identities below therefore include zero and singular matrices. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

def supportIndicator (x : ℝ) : ℝ := if x = 0 then 0 else 1

def spectralSupport (C : Matrix I I ℂ) : Matrix I I ℂ := cfc supportIndicator C

def supportInverse (C : Matrix I I ℂ) : Matrix I I ℂ := cfc (fun x : ℝ => x⁻¹) C

theorem finite_cfc_mul (f g : ℝ → ℝ) (C : Matrix I I ℂ) :
    cfc f C * cfc g C = cfc (fun x => f x * g x) C := by
  exact (cfc_mul f g C
    (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop)
    (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop)).symm

theorem spectralSupport_hermitian (C : Matrix I I ℂ) : (spectralSupport C).IsHermitian :=
  cfc_predicate _ _

theorem supportInverse_hermitian (C : Matrix I I ℂ) : (supportInverse C).IsHermitian :=
  cfc_predicate _ _

theorem spectralSupport_positive (C : Matrix I I ℂ) : (spectralSupport C).PosSemidef := by
  apply nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  intro x _
  simp only [supportIndicator]
  split_ifs <;> norm_num

theorem spectralSupport_mul_self (C : Matrix I I ℂ) :
    spectralSupport C * spectralSupport C = spectralSupport C := by
  rw [spectralSupport, finite_cfc_mul]
  apply cfc_congr
  intro x _
  simp only [supportIndicator]
  split_ifs <;> norm_num

theorem mul_supportInverse {C : Matrix I I ℂ} (hC : C.IsHermitian) :
    C * supportInverse C = spectralSupport C := by
  calc
    _ = cfc (fun x : ℝ => x) C * cfc (fun x : ℝ => x⁻¹) C := by
      rw [show cfc (fun x : ℝ => x) C = C from cfc_id' ℝ C hC]; rfl
    _ = cfc (fun x : ℝ => x * x⁻¹) C := finite_cfc_mul _ _ C
    _ = _ := by
      apply cfc_congr
      intro x _
      by_cases hx : x = 0 <;> simp [supportIndicator, hx]

theorem supportInverse_mul {C : Matrix I I ℂ} (hC : C.IsHermitian) :
    supportInverse C * C = spectralSupport C := by
  have h := congrArg Matrix.conjTranspose (mul_supportInverse hC)
  simpa only [conjTranspose_mul, (supportInverse_hermitian C).eq, hC.eq,
    (spectralSupport_hermitian C).eq] using h

theorem spectralSupport_mul {C : Matrix I I ℂ} (hC : C.IsHermitian) :
    spectralSupport C * C = C := by
  calc
    _ = cfc supportIndicator C * cfc (fun x : ℝ => x) C := by
      rw [show cfc (fun x : ℝ => x) C = C from cfc_id' ℝ C hC]; rfl
    _ = cfc (fun x : ℝ => supportIndicator x * x) C := finite_cfc_mul _ _ C
    _ = cfc (fun x : ℝ => x) C := by
      apply cfc_congr
      intro x _
      by_cases hx : x = 0 <;> simp [supportIndicator, hx]
    _ = C := cfc_id' ℝ C hC

theorem mul_spectralSupport {C : Matrix I I ℂ} (hC : C.IsHermitian) :
    C * spectralSupport C = C := by
  have h := congrArg Matrix.conjTranspose (spectralSupport_mul hC)
  simpa only [conjTranspose_mul, (spectralSupport_hermitian C).eq, hC.eq] using h

theorem complementSupport_positive {C : Matrix I I ℂ} (hC : C.IsHermitian) :
    (1 - spectralSupport C).PosSemidef := by
  have he : 1 - spectralSupport C = cfc (fun x => 1 - supportIndicator x) C := by
    rw [cfc_sub (f := fun _ : ℝ => 1) (g := supportIndicator)
      (hf := by fun_prop) (hg := by rw [continuousOn_iff_continuous_domRestrict]; fun_prop),
      show cfc (fun _ : ℝ => 1) C = 1 from cfc_const_one ℝ C hC]
    rfl
  rw [he, ← nonneg_iff_posSemidef]
  apply cfc_nonneg
  intro x _
  simp only [supportIndicator]
  split_ifs <;> norm_num

theorem mul_complementSupport {C : Matrix I I ℂ} (hC : C.IsHermitian) :
    C * (1 - spectralSupport C) = 0 := by rw [mul_sub, mul_one, mul_spectralSupport hC, sub_self]

/-- The identities required by the Choi recovery construction, including
singular r and r=0. P is its finite spectral Schmidt-support projection. -/
theorem canonical_support_inverse {r : Matrix I I ℂ} (hr : r.PosSemidef) :
    let C := canonicalMatrix r
    let D := supportInverse C
    let P := spectralSupport C
    C.IsHermitian ∧ D.IsHermitian ∧ P.IsHermitian ∧ P.PosSemidef ∧
      (1 - P).PosSemidef ∧ P * P = P ∧ C * D = P ∧ D * C = P ∧
      P * r = r ∧ D * r * D = P ∧ C * (1 - P) = 0 := by
  dsimp only
  have hC : (canonicalMatrix r).IsHermitian := (CFC.sqrt_nonneg r).posSemidef.isHermitian
  have hsq : canonicalMatrix r * canonicalMatrix r = r := CFC.sqrt_mul_sqrt_self r hr.nonneg
  refine ⟨hC, supportInverse_hermitian _, spectralSupport_hermitian _, spectralSupport_positive _,
    complementSupport_positive hC, spectralSupport_mul_self _, mul_supportInverse hC,
    supportInverse_mul hC, ?_, ?_, mul_complementSupport hC⟩
  · calc
      _ = spectralSupport (canonicalMatrix r) * (canonicalMatrix r * canonicalMatrix r) := by rw [hsq]
      _ = canonicalMatrix r * canonicalMatrix r := by rw [← mul_assoc, spectralSupport_mul hC]
      _ = r := hsq
  · calc
      _ = supportInverse (canonicalMatrix r) * (canonicalMatrix r * canonicalMatrix r) *
          supportInverse (canonicalMatrix r) := by rw [hsq]
      _ = (supportInverse (canonicalMatrix r) * canonicalMatrix r) *
          (canonicalMatrix r * supportInverse (canonicalMatrix r)) := by noncomm_ring
      _ = spectralSupport (canonicalMatrix r) := by
        rw [supportInverse_mul hC, mul_supportInverse hC, spectralSupport_mul_self]

end CVQKD.Purification


