-- Prove2me | solution 2 for UpperTheory.V.Z.Sym.Sig.Lev.Tc_le_TH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:44:52.259459+00:00
-- url     : https://prove2.me/submissions/8a1f2d71-2760-4dfe-b625-6596d548393c

import Definitions.hex_8f.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_UnitaryDoubleCosetIndicator
import Definitions.hex_19.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_LevelTorusLeTorus
import Theorems.hex_66.hex_21.Thm_UpperTheory_V_Z_Sym_Sig_dg_mem_Kc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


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
theorem _root_.solution : (glIwa k n).Tc V.c ≤ V.TH n := by
  rintro _ ⟨⟨s, -, rfl⟩, h⟩
  exact ⟨s, fun i _ => V.le (dg_mem_Kc.1 h i), rfl⟩
end UpperTheory.V.Z.Sym.Sig.Lev
