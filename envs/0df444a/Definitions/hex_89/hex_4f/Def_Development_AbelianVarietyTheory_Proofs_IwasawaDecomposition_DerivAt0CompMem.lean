-- Prove2me | Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivAt0CompMem
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivAt0CompMem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:57:19.045227+00:00
-- url     : https://prove2.me/theorems/894f1934-9676-57dc-8436-a12ac35bc36a
-- title:
--   Deriv At0 Comp Mem
-- statement:
--   Definitions and structural lemmas for Deriv At0 Comp Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DerivAt0CompMem.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_ac.hex_9f.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_ZeroDimA
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
open scoped ContDiff
namespace GlobalTheory.Mem.JetChain
variable {ι : Type} [Fintype ι] {a b : ℕ}
end GlobalTheory.Mem.JetChain


