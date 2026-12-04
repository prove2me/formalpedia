-- Prove2me | solution 1 for GlobalTheory.RegSch.Lvl.exists_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:51:10.6956+00:00
-- url     : https://prove2.me/submissions/cd0c335c-dd72-4304-a009-bcf676a8a7f0

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_f7.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitarySchrodinger_b1606ba69d90bc85
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Theorems.hex_a8.hex_fe.Thm_GlobalTheory_RegSch_Lvl_good_frameLat
import Theorems.hex_3e.hex_6e.Thm_GlobalTheory_Doubling_exists_isMaj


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
theorem _root_.solution (V : HSp D) : ∃ l : Lvl V, l.Good ∧ l.K = Kmax V l.c :=
  let ⟨a, ha⟩ := exists_isMaj V
  ⟨⟨frameLat V, a⟩, Lvl.good_frameLat V ha, rfl⟩
end Lvl
end GlobalTheory.RegSch
