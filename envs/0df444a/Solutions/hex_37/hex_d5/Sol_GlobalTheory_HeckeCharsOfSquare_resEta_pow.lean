-- Prove2me | solution 1 for GlobalTheory.HeckeCharsOfSquare.resEta_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:58:38.767497+00:00
-- url     : https://prove2.me/submissions/87ae785d-5f06-42cb-b5c0-92e40c7e770f

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeHeckeCharOfLocalComponents
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeOfOddExponentSum
import Definitions.hex_da.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridHeckeCharactersExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
noncomputable section
open GlobalTheory GlobalTheory.HeckeCharsOfSquare
variable {D : D7}
namespace GlobalTheory.HeckeCharsOfSquare
theorem _root_.solution {χ : (AE D)ˣ →* Circle} {a : ℕ} (hχ : ResEta D χ a) (k : ℕ) : ResEta D (χ ^ k) (a * k) :=
  ⟨hχ.1, fun η hη x => by rw [MonoidHom.pow_apply, hχ.2 η hη x, pow_mul]⟩
end GlobalTheory.HeckeCharsOfSquare
