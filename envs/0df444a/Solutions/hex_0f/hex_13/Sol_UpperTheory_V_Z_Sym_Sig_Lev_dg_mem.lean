-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.Lev.dg_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:53:35.576382+00:00
-- url     : https://prove2.me/submissions/5f6f076b-32d9-4852-868d-7b94bd650b1c

import Definitions.hex_8f.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_UnitaryDoubleCosetIndicator
import Definitions.hex_19.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_LevelTorusLeTorus
import Theorems.hex_47.hex_62.Thm_UpperTheory_V_Z_Sym_Sig_Lev_TH_le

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
theorem _root_.solution {s : Fin n → kˣ} (h : ∀ i, s i ∈ V.H) : dg s ∈ V.J n := V.TH_le ⟨s, fun i _ => h i, rfl⟩
end UpperTheory.V.Z.Sym.Sig.Lev
