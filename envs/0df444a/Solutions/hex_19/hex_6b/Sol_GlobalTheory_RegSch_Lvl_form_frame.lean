-- Prove2me | solution 1 for GlobalTheory.RegSch.Lvl.form_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:40:16.193058+00:00
-- url     : https://prove2.me/submissions/d63ab1de-0ff5-4244-94db-6df4b6f31721

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup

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
open GlobalTheory GlobalTheory.RegSch
variable {D : D7}
namespace GlobalTheory.RegSch
namespace Lvl
theorem _root_.solution {V : HSp D} (l : Lvl V) : (adj l.c.1 ⬝ (l.form ⬝ l.c.1) : Mx D V.rank V.rank) = 1 := by
  have h : ((l.c⁻¹).1 * l.c.1 : Matrix _ _ (AE D)) = 1 := l.c.inv_mul
  change Formalism.UG.cT _ l.c.1 * (Formalism.UG.cT _ (l.c⁻¹).1 * (l.c⁻¹).1 * l.c.1) = (1 : Matrix _ _ (AE D))
  rw [Matrix.mul_assoc, h, Matrix.mul_one, ← Formalism.UG.cT_mul, h, Formalism.UG.cT_one]
end Lvl
end GlobalTheory.RegSch
