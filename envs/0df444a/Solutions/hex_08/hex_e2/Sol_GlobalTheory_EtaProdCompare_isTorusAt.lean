-- Prove2me | solution 1 for GlobalTheory.EtaProdCompare.isTorusAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:20:14.49989+00:00
-- url     : https://prove2.me/submissions/f4f44003-e3ea-46d0-b063-52a66dbc0403

import Mathlib
import Definitions.hex_8b.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArchPf
import Definitions.hex_7b.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_EtaleProductPrimes
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ParOfTraceOne
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PhiNeOne
import Definitions.hex_7e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EtaProductOfTorusBound
import Theorems.hex_56.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_torusAtIs_holds
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaProdCompare
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2 Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EtaleProductPrimes GlobalTheory.TorusFrameRigid
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {s : (Fin 1 → Vsp X.dim) → ℂ} {r1 i : ℕ} {y : ℝ}
variable {Y : PT E} {ψ : Vsp X.dim ≃ₗ[ℝ] Vsp Y.dim}
variable [IsCMField E] {r : ℕ} {Z : FD.Data E r} {x : FD.Frame Z.Ψ r}
namespace GlobalTheory.EtaProdCompare
theorem _root_.solution (A : TorusAt Z x) : IsTorusAt Z x A.T := TorusAtDataPf.torusAtIs_holds E r Z x A
end GlobalTheory.EtaProdCompare
