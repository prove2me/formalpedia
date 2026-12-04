-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.irreducible_toInts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:04:29.175244+00:00
-- url     : https://prove2.me/submissions/15f3a0aa-1066-4555-9780-12532fa6a1c7

import Mathlib
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
import Definitions.hex_8f.hex_6e.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckePetersson
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_69.hex_d6.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatake

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm ValuativeRel Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Rat.HeightOneSpectrum
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
variable (p)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution : Irreducible (toInts p (GLnLocal.uniformizer (Qp p))) :=
  (MulEquiv.irreducible_iff (integersMulEquiv p)).2 (GLnLocal.irreducible_uniformizer (Qp p))
end GroundTheory.Automorphic.GL2Classical
