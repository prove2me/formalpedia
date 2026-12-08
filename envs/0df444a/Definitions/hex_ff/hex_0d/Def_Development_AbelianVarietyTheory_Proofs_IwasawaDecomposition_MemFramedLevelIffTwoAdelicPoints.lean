-- Prove2me | Definitions.hex_ff.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFramedLevelIffTwoAdelicPoints
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemFramedLevelIffTwoAdelicPoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T06:59:43.894408+00:00
-- url     : https://prove2.me/theorems/ff0da6de-958c-5fc1-a4af-c61fa65063f2
-- title:
--   Mem Framed Level Iff Two Adelic Points
-- statement:
--   Definitions and structural lemmas for Mem Framed Level Iff Two Adelic Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemFramedLevelIffTwoAdelicPoints.lean

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NeZeroTop
import Definitions.hex_8a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfMulJ0DecorationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TopCh GlobalTheory.Mem.ColAd Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.TopCh
section FrLev
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
  {hc : CMData F E} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
end FrLev
end GlobalTheory.Mem.Col2.TopCh
namespace GlobalTheory.Mem.Col2.TopCh
end GlobalTheory.Mem.Col2.TopCh


