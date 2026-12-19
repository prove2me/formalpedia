-- Prove2me | solution 1 for CVQKD.Purification.passiveAction_regroup
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:57.230224+00:00
-- url     : https://prove2.me/submissions/9bab62b8-2b01-46a8-9841-4976e915b195

import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_1d.hex_bb.Def_CVQKD_Purification_TensorAction
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_de.hex_9d.Thm_CVQKD_Invariant_regroupedPassive_polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct Kronecker
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution MvPolynomial Matrix

theorem solution (n : ℕ) (U : ModeUnitary n) (x : PhysicalSpace n) :
    modeRename (regroupABCopy n) (passiveAction n U x) =
      secondQuantization (blockUnitary (abUnitary n U) (Matrix.UnitaryGroup.map_star (abUnitary n U)))
        (modeRename (regroupABCopy n) x) := by
  refine (polynomialVector_denseRange (M := PhysicalModes n)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [regroupedPassive_polynomial, modeRename_polynomial, secondQuantization_polynomial]
  rfl
