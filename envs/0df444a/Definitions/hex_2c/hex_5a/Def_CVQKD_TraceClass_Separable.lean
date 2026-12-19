-- Prove2me | Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable
-- name    : CVQKD_TraceClass_Separable
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:07:20.969939+00:00
-- url     : https://prove2.me/theorems/2c5ab18e-7691-58be-b810-003324eb0141
-- title:
--   CVQKD definitions for TraceClass / Separable
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.Separable` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Countability of orthonormal Hilbert coordinates for separable state spaces. This interface is independent of optical measurement and of trace norms. Specifically, it provides `hilbertBasis_countable` (1 declaration in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.Separable` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/Separable.lean#L11-L25

import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis
import Mathlib.Topology.Bases

/-! Countability of orthonormal Hilbert coordinates for separable state spaces.
This interface is independent of optical measurement and of trace norms. -/
noncomputable section
open TopologicalSpace
namespace CVQKD.TraceClass
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A Hilbert basis of a separable Hilbert space has countable index. -/
theorem hilbertBasis_countable [SeparableSpace E] {κ : Type*} (b : HilbertBasis κ ℂ E) :
    Countable κ := by
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (b i) (1 / 2 : ℝ))
      (Metric.ball (b j) (1 / 2 : ℝ))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hn : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.norm_eq_one i,
        b.orthonormal.norm_eq_one j, b.orthonormal.inner_eq_zero hij]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun k => ⟨b k, Metric.mem_ball_self (by norm_num)⟩)

end CVQKD.TraceClass


