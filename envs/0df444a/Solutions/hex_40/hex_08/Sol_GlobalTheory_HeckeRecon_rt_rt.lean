-- Prove2me | solution 1 for GlobalTheory.HeckeRecon.rt_rt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:06:34.937862+00:00
-- url     : https://prove2.me/submissions/e92a800c-61c9-4079-a241-5e3243674c0a

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_0d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeeperCongruenceConjIntoCongruenceStatement
import Definitions.hex_ed.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DoubleCosetOperatorTranslateDeeperLevelEqSmulStatement
import Definitions.hex_42.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivariantIsoOfTranslationStableGraphStatement
import Definitions.hex_78.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeDEqSum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HeckeRecon
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace GlobalTheory.HeckeRecon
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] (h h' : GAf L n) (f : GAf L n → W) :
    NG.rt L n h' (NG.rt L n h f) = NG.rt L n (h' * h) f := by
  funext g
  change f (g * h' * h) = f (g * (h' * h))
  rw [mul_assoc]
end GlobalTheory.HeckeRecon
