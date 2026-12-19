-- Prove2me | Definitions.hex_2d.hex_c3.Def_CVQKD_VirtualSymmetry_MeasuredFiniteBra
-- name    : CVQKD_VirtualSymmetry_MeasuredFiniteBra
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:38.24251+00:00
-- url     : https://prove2.me/theorems/2dc3ba4c-ae5a-5a22-a745-739cffdb937e
-- title:
--   CVQKD definitions for VirtualSymmetry / MeasuredFiniteBra
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.MeasuredFiniteBra` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact finite-coordinate contraction of the actual retained optical bra. All coefficients are literal complex conjugates of the measured vector, and the output Hilbert space may have arbitrary dimension and operator rank. Specifically, it provides `completelyPositive_positive`, `contractedVector`, `contractedVector_apply`, `finiteBra`, `finiteBra_apply`, `finiteContraction` (6 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and passive symplectic/unitary invariance layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.MeasuredFiniteBra` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/MeasuredFiniteBra.lean#L17-L119

import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_b9.hex_2d.Def_CVQKD_Purification_PhysicalOperators
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

/-! Exact finite-coordinate contraction of the actual retained optical bra.
All coefficients are literal complex conjugates of the measured vector, and
the output Hilbert space may have arbitrary dimension and operator rank. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne ContinuousLinearMap
variable {I L E : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A bra on the finite first factor, with the whole output factor retained. -/
def finiteBra (x : I → ℂ) : Blocks I E →L[ℂ] E :=
  coord () ∘L liftMatrix (fun (_ : Unit) i => conj (x i))

omit [CompleteSpace E] in
@[simp] theorem finiteBra_apply (x : I → ℂ) (v : Blocks I E) :
    finiteBra x v = ∑ i, conj (x i) • v i := by
  exact liftMatrix_apply (F := E) (fun (_ : Unit) i => conj (x i)) v ()

/-- First-factor contraction of an input-first finite matrix. -/
def finiteContraction (x : L → ℂ) (X : Matrix (L × I) (L × I) ℂ) : Matrix I I ℂ :=
  ∑ a, ∑ b, (conj (x a) * x b) • (fun i j => X (a, i) (b, j))

/-- The measured canonical-copy vector in literal occupation coordinates. -/
def contractedVector (x : I → ℂ) (C : Matrix I I ℂ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => ∑ a, conj (x a) * C a i)

@[simp] theorem contractedVector_apply (x : I → ℂ) (C : Matrix I I ℂ) (i : I) :
    contractedVector x C i = ∑ a, conj (x a) * C a i := rfl

omit [Fintype I] in
/-- Positivity at every ancillary size entails ordinary positivity for a
finite-input channel, retaining the full output Hilbert space. -/
theorem completelyPositive_positive [DecidableEq I]
    (R : Matrix I I ℂ →ₗ[ℂ] TC E) (hR : CompletelyPositive R)
    {X : Matrix I I ℂ} (hX : X.PosSemidef) : (R X).val.IsPositive := by
  have h := hR Unit (fun ab cd : Unit × I => X ab.2 cd.2) (hX.submatrix Prod.snd)
  have hb := h.conj_adjoint (coord (F := E) ())
  change (block (amplification R (fun ab cd : Unit × I => X ab.2 cd.2)) () ()).val.IsPositive at hb
  rwa [block_amplification] at hb

end CVQKD.VirtualSymmetry


