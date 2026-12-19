-- Prove2me | solution 1 for CVQKD.Components.oneCopyEveColumn_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:58.485228+00:00
-- url     : https://prove2.me/submissions/fcb4fcbb-c062-48fe-a6a5-98bf8c99f28c

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_b6.hex_3c.Thm_CVQKD_Components_normalizedOneCopyBobVector_eveMarginal
import Theorems.hex_0f.hex_e1.Thm_CVQKD_Purification_eveBra_eveUnitary
import Theorems.hex_76.hex_bf.Thm_CVQKD_Purification_pureEveMarginal_eveUnitary
import Theorems.hex_33.hex_20.Thm_CVQKD_Purification_pureEveMarginal_hasSum

noncomputable section

/-! The actual Bob-conditioned one-copy Eve spectrum, transferred through the
countable columns of the actual normalized pure AE vector. Zero-weight columns
are removed before normalization. No equality of full kernel multiplicities
or unitary equivalence of the Alice and Eve spaces is asserted. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    HasSum (fun k => rankOneHermitian (oneCopyEveColumn Λ y k)) (bobConditional 1 Λ y) := by
  let V := displacement (conditionalDisplacement Λ y)
  let ψ := eveUnitary V.symm (normalizedOneCopyBobVector Λ y)
  have hc (k : ℕ) : ψ (oneOccupation k) = oneCopyEveColumn Λ y k := by
    rw [← eveBra_occupationKet, ← oneModeBasis_eq_ket]
    change eveBra (oneModeBasis k) (eveUnitary V.symm (normalizedOneCopyBobVector Λ y)) = _
    rw [eveBra_eveUnitary]
    rfl
  have h := oneOccupation.hasSum_iff.mpr (pureEveMarginal_hasSum ψ)
  change HasSum (fun k => rankOneHermitian (ψ (oneOccupation k))) (pureEveMarginal ψ) at h
  simp only [hc] at h
  dsimp only [ψ] at h
  rw [pureEveMarginal_eveUnitary, normalizedOneCopyBobVector_eveMarginal Λ hΛ] at h
  exact h
