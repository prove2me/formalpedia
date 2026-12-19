-- Prove2me | Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
-- name    : CVQKD_Fock_Summability
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:07.391153+00:00
-- url     : https://prove2.me/theorems/b6e19358-219d-5441-bc51-65d2187d6d69
-- title:
--   CVQKD definitions for Fock / Summability
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.Summability` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Hilbert-sum assembly for concrete finite occupation sectors. The square-summability and mass identities are explicit hypotheses here; they must be proved for the actual coherent-sector vectors before these assembly lemmas yield a coherent-state construction. No orthonormality is assigned to invariant pair monomials by this module. Specifically, it provides `occupationBasis`, `occupationDegreeSubspace`, `occupationDegreeSubspace_orthogonal`, `occupationProjection`, `occupationProjectionLinear`, `occupationProjectionLinear_apply`, `occupationProjection_apply`, `occupationProjection_idempotent`, `occupationProjection_selfAdjoint`, `sectorSeries`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.Summability` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Summability.lean#L17-L258

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.Sym.Card

/-! Hilbert-sum assembly for concrete finite occupation sectors.
The square-summability and mass identities are explicit hypotheses here; they
must be proved for the actual coherent-sector vectors before these assembly
lemmas yield a coherent-state construction. No orthonormality is assigned to
invariant pair monomials by this module. -/

noncomputable section
open Filter
open scoped ENNReal Topology
namespace CVQKD.Fock

variable {G : ℕ → Type*} [∀ k, NormedAddCommGroup (G k)]

/-- Assemble already constructed sector vectors using the existing Hilbert sum. -/
def sectorSeries (v : ∀ k, G k) (hv : Summable (fun k => ‖v k‖ ^ 2)) : lp G 2 :=
  ⟨v, memℓp_gen (by simpa using hv)⟩

@[simp] theorem sectorSeries_apply (v : ∀ k, G k)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) (k : ℕ) : sectorSeries v hv k = v k := rfl

/-- Norm is the sum of the actual sector norms, never a formal-monomial norm. -/
theorem sectorSeries_norm_sq (v : ∀ k, G k) (hv : Summable (fun k => ‖v k‖ ^ 2)) :
    ‖sectorSeries v hv‖ ^ 2 = ∑' k, ‖v k‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (sectorSeries v hv)

variable [∀ k, InnerProductSpace ℂ (G k)]

section OccupationCoordinates
variable {ι : Type*}

/-- The actual occupation basis is the canonical Hilbert basis of ℓ² coordinates. -/
def occupationBasis : HilbertBasis ι ℂ (lp (fun _ : ι => ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

/-- Keep exactly the indicated occupation coordinates. -/
def occupationProjectionLinear (P : ι → Prop) :
    lp (fun _ : ι => ℂ) 2 →ₗ[ℂ] lp (fun _ : ι => ℂ) 2 := by
  classical
  refine
    { toFun := fun f => ⟨fun i => if P i then f i else 0,
        (lp.memℓp f).mono' (fun i => ?_)⟩
      map_add' := ?_
      map_smul' := ?_ }
  · split_ifs <;> simp
  · intro f g
    apply lp.ext
    funext i
    change (if P i then f i + g i else 0) =
      (if P i then f i else 0) + (if P i then g i else 0)
    split_ifs <;> simp
  · intro c f
    apply lp.ext
    funext i
    change (if P i then c • f i else 0) = c • (if P i then f i else 0)
    split_ifs <;> simp

theorem occupationProjectionLinear_apply (P : ι → Prop) (f : lp (fun _ : ι => ℂ) 2)
    (i : ι) : occupationProjectionLinear P f i = @ite ℂ (P i) (Classical.propDecidable _) (f i) 0 := rfl

/-- Degree cutoffs are contractions, with no finite-dimension factor. -/
def occupationProjection (P : ι → Prop) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  (occupationProjectionLinear P).mkContinuous 1 (by
    intro f
    simpa only [one_mul] using lp.norm_mono (p := 2) (by norm_num)
      (x := occupationProjectionLinear P f) (y := f) (fun i => by
        classical
        rw [occupationProjectionLinear_apply]
        split_ifs <;> simp))

theorem occupationProjection_apply (P : ι → Prop) (f : lp (fun _ : ι => ℂ) 2)
    (i : ι) : occupationProjection P f i = @ite ℂ (P i) (Classical.propDecidable _) (f i) 0 := rfl

@[simp] theorem occupationProjection_idempotent (P : ι → Prop) (f : lp (fun _ : ι => ℂ) 2) :
    occupationProjection P (occupationProjection P f) = occupationProjection P f := by
  classical
  apply lp.ext
  funext i
  simp only [occupationProjection_apply]
  split_ifs <;> rfl

theorem occupationProjection_selfAdjoint (P : ι → Prop) (f g : lp (fun _ : ι => ℂ) 2) :
    inner ℂ (occupationProjection P f) g = inner ℂ f (occupationProjection P g) := by
  classical
  simp only [lp.inner_eq_tsum, occupationProjection_apply]
  apply tsum_congr
  intro i
  split_ifs <;> simp

/-- The exact-degree subspace in the full occupation Hilbert space. -/
def occupationDegreeSubspace (degree : ι → ℕ) (k : ℕ) :
    Submodule ℂ (lp (fun _ : ι => ℂ) 2) where
  carrier := {f | ∀ i, degree i ≠ k → f i = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg i hi; simp [hf i hi, hg i hi]
  smul_mem' := by intro c f hf i hi; simp [hf i hi]

/-- Orthogonality follows from disjoint true occupation coordinates. -/
theorem occupationDegreeSubspace_orthogonal (degree : ι → ℕ) :
    OrthogonalFamily ℂ (fun k => occupationDegreeSubspace degree k)
      (fun k => (occupationDegreeSubspace degree k).subtypeₗᵢ) := by
  intro j k hjk f g
  change inner ℂ (f.val) (g.val) = 0
  rw [lp.inner_eq_tsum]
  suffices h : ∀ i, inner ℂ (f.val i) (g.val i) = 0 by simp only [h, tsum_zero]
  intro i
  by_cases hi : degree i = j
  · have hk : degree i ≠ k := fun hk => hjk (hi.symm.trans hk)
    simp [g.property i hk]
  · simp [f.property i hi]

/-- Square-summability of actual disjoint degree vectors is enough for norm convergence. -/
theorem summable_of_occupation_degree (degree : ι → ℕ)
    (v : ℕ → lp (fun _ : ι => ℂ) 2)
    (hdegree : ∀ k i, degree i ≠ k → v k i = 0)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) : Summable v := by
  exact ((occupationDegreeSubspace_orthogonal degree).summable_iff_norm_sq_summable
    (fun k => ⟨v k, hdegree k⟩)).mpr hv

end OccupationCoordinates

end CVQKD.Fock


