-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.Lev.Nm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:46:41.977581+00:00
-- url     : https://prove2.me/submissions/1c181c6e-22ac-4c95-9cc3-76f4c063bae4

import Definitions.hex_8f.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_UnitaryDoubleCosetIndicator
import Definitions.hex_19.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_LevelTorusLeTorus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
open UpperTheory.V.Z.Sym.Sig.Lev
variable (V : Lev k)
namespace UpperTheory.V.Z.Sym.Sig.Lev
theorem _root_.solution : (glIwa k n).Nm V.c ≤ V.J n := le_sup_right
end UpperTheory.V.Z.Sym.Sig.Lev
