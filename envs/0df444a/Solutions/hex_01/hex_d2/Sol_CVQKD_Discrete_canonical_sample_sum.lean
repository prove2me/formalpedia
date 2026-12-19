-- Prove2me | solution 1 for CVQKD.Discrete.canonical_sample_sum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:42:08.828374+00:00
-- url     : https://prove2.me/submissions/6b2f9995-1dda-4bd5-906c-39f101bbc39f

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_4b.hex_8e.Def_CVQKD_Discrete_Recovery_Physical
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a4.hex_3a.Thm_CVQKD_Discrete_canonical_branch

noncomputable section

/-! Specialization to the physical recovery after trace-preserving photon
compression. The channel is fixed by the supported input, while the
comparison vector can be any vector of the full two-copy space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution
variable {n m l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem solution (L : Levels m →L[ℂ] Levels m) (ρ : TC (Joint n E))
    (hρ : ρ.val.IsPositive) (hk : sandwich (evePhotonCutoff K) ρ.val = ρ.val)
    (e₀ : E) (he₀ : ‖e₀‖ = 1) (r : Fin n → Fin m) (y : Outcome n) :
    ∑ j, branchState (recoveryChannel n K ρ e₀) j
      (sampleVector L ((fixedEnsemble n K).unitary j) (canonicalInput n K ρ) r y) =
      sampleState L ρ r y := by
  unfold sampleVector
  simp_rw [canonical_branch ρ hρ hk e₀ he₀]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, (fixedEnsemble n K).weight_sum,
    Complex.ofReal_one, one_smul]
  rfl
