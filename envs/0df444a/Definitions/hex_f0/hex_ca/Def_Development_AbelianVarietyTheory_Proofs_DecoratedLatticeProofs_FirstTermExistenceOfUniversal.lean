-- Prove2me | Definitions.hex_f0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstTermExistenceOfUniversal
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstTermExistenceOfUniversal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T02:41:29.370332+00:00
-- url     : https://prove2.me/theorems/f0ca34c6-5acc-52f5-864c-28ec8d9b0023
-- title:
--   First Term Existence Of Universal
-- statement:
--   Definitions and structural lemmas for First Term Existence Of Universal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FirstTermExistenceOfUniversal.lean

import Mathlib
import Definitions.hex_a1.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__FirstTermIdentitySchrodinger_d294fa2642a8bb3e
import Definitions.hex_e6.hex_59.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_FirstTermIdentity
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsParamFunOne
import Definitions.hex_b6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilizeStatement
import Definitions.hex_9b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GoodMajorantLevelConjUnitaryAdelicMaximalCompactStatement
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactAverageSchwartzProjectionMemAdelicSchwartStatement
import Definitions.hex_84.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IkedaPartialFourierIntegralMemAdelicSchwartzStatement
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_75.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSchwartzVectorField
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RegSch.FirstTermCompare
variable {D : D7}
def trivDec (T : HSp D) : HypDec T T 0 where
  e := 0
  e' := 0
  i₀ := 1
  ee := Subsingleton.elim _ _
  e'e' := Subsingleton.elim _ _
  e'e := Subsingleton.elim _ _
  iso := by rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  i₀e := Matrix.mul_zero _
  i₀e' := Matrix.mul_zero _
  rank_add := rfl
end GlobalTheory.RegSch.FirstTermCompare
end


