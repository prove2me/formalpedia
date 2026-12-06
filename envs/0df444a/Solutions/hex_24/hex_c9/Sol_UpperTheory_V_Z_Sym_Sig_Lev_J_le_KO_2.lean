-- Prove2me | solution 2 for UpperTheory.V.Z.Sym.Sig.Lev.J_le_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:43:31.97898+00:00
-- url     : https://prove2.me/submissions/740dc0a6-300e-467c-b4d2-7ed2e43f0adb

import Definitions.hex_8f.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_UnitaryDoubleCosetIndicator
import Definitions.hex_19.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_LevelTorusLeTorus
import Theorems.hex_2c.hex_c4.Thm_UpperTheory_V_Z_Sym_Sig_dg_mem_KO
import Theorems.hex_d8.hex_74.Thm_UpperTheory_V_Hi_GlAx_Kc_le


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
theorem _root_.solution : V.J n ≤ KO k (Fin n) := by
  refine sup_le (sup_le (fun _ h => h.2) ?_) fun _ h => GlAx.Kc_le _ h.2
  rintro _ ⟨s, hs, rfl⟩
  exact dg_mem_KO fun i => V.H_le (hs i trivial)
end UpperTheory.V.Z.Sym.Sig.Lev
