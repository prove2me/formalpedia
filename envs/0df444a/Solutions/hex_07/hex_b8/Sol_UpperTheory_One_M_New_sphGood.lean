-- Prove2me | solution 1 for UpperTheory.One.M.New.sphGood
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:01:13.845355+00:00
-- url     : https://prove2.me/submissions/6c61554b-a6b0-466e-a44d-98d1a1ba1ad6

import Definitions.hex_65.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SwOn
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_43.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAutomorphicSideEmptyLocal
import Definitions.hex_9d.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_GoodAUIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain
open UpperTheory.Zero.LLC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.One UpperTheory.One.M
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
open UpperTheory.One.M.New
theorem solution (_ : TrivialCondition) {π : NG.AutRep L n} {v} (h : SphAtG π v) : NoSplit L v → GoodAU π := by
  exact h.2
