-- Prove2me | Definitions.hex_24.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqMulOfValLtOne
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqMulOfValLtOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:37:02.897166+00:00
-- url     : https://prove2.me/theorems/24cd53ea-5831-540d-99c6-024908b56b57
-- title:
--   Eq Mul Of Val Lt One
-- statement:
--   Definitions and structural lemmas for Eq Mul Of Val Lt One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqMulOfValLtOne.lean

import Mathlib
import Definitions.hex_48.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointBaseLatticeCoordsIntegralLastInPrime
import Definitions.hex_60.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NeConjOfIdemSum
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocMod.SplitUnif
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end General
end GlobalTheory.LocMod.SplitUnif


