-- Prove2me | solution 1 for CVQKD.Components.oneCopyBobVector_aliceBra
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:03.150382+00:00
-- url     : https://prove2.me/submissions/d5e8e4d6-8da5-4e46-afda-a64ff1a4fd37

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_81.hex_14.Thm_CVQKD_Components_oneCopy_sequential_bra

noncomputable section

/-! The actual one-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem solution (Λ : ParameterMatrix) (x y : Outcome 1) :
    eveBra (opticalCoherent x) (oneCopyBobVector Λ y) = retainedVector 1 Λ (x,y) := by
  rw [oneCopyBobVector, oneCopy_sequential_bra, ← recordAmplitude_one_eq_pack]
  rfl
