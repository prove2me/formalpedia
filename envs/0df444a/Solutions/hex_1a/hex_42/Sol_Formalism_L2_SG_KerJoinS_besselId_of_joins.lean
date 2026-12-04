-- Prove2me | solution 1 for Formalism.L2.SG.KerJoinS.besselId_of_joins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:45:35.978479+00:00
-- url     : https://prove2.me/submissions/21a99206-6809-44f9-a46e-989c49bfe36c

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_1f.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_KerJoinS
import Theorems.hex_f7.hex_2c.Thm_Formalism_L2_SG_KerJoinS_besS_conc
import Theorems.hex_ab.hex_6c.Thm_Formalism_L2_SG_KerJoinS_exists_Q_iota
import Theorems.hex_c6.hex_c4.Thm_Formalism_BasicNotions_Rows_Data_sec_iota


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.RowDict Formalism.L2.SG.ColDict Formalism.L2.SG.ProjRows
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KerJoinS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X} (hF : FinX Y) (I : SIso D.s (sOf hF))
  {Fm : ∀ u, Formalism.L2.Forms.Forms0 D u} (Tr : ∀ u, Transport X u (Fm u))
namespace Formalism.L2.SG.KerJoinS
theorem _root_.solution (G : GoodOp X) (j : D.what₂.EE ≃ₗᵢ[ℂ] EEC X G)
    (hRow : ∀ F, I.eHH (D.sEE F) = conjHH X G (j F)) (hCol : ColJoinS hF I Tr)
    (hK : KerJoinS X G j Tr Y.hK Y.Dt) (hB : Formalism.BasicNotions.Rows.BuDefQ D.what₂)
    (hon : (D.what₂.V0 D.what₂.mu0).map (D.what₂.iota D.what₂.mu0) = ⊤) : Formalism.MainNotions.LocalQuadraticParts.adm13 D := by
  obtain ⟨V, hK⟩ := hK
  refine ⟨V, fun u => ?_⟩
  obtain ⟨a, ha, U, hk⟩ := hK u
  obtain ⟨W, hW⟩ := hCol u
  refine ⟨a, ha, U.trans W, fun φ x => ?_⟩
  obtain ⟨q, hq, rfl⟩ := exists_Q_iota hon x
  rw [hB u φ, D.what₂.sec_iota _ q hq, hk φ q hq.1 (colS hF I u (W (U φ))) (hW (U φ)),
    LinearIsometryEquiv.trans_apply, besS_conc hF I, hRow]
  rfl
end Formalism.L2.SG.KerJoinS
