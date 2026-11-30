-- Prove2me | solution 1 for GlobalTheory.LatticePeriodEtaProof.discrEta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:31:46.712318+00:00
-- url     : https://prove2.me/submissions/304527cc-3102-4900-a1b9-f37fb5927056

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_95.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Jacobi
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeDiscriminantEqWeierstrassDiscr
import Theorems.hex_f2.hex_dc.Thm_GlobalTheory_LatticePeriodEtaProof_lattice_discriminant_eq_weierstrass_discr
import Theorems.hex_60.hex_f7.Thm_GlobalTheory_LatticePeriodEtaProof_latt_eq_closure
import Theorems.hex_e8.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_jac_discr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticePeriodEtaProof
open Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement
open scoped UpperHalfPlane
namespace GlobalTheory.LatticePeriodEtaProof
theorem _root_.solution : DiscrEta := by
  intro ω₁ τ h
  rw [lattice_discriminant_eq_weierstrass_discr, latt_eq_closure]
  exact Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.jac_discr ω₁ τ h τ.2
end GlobalTheory.LatticePeriodEtaProof
