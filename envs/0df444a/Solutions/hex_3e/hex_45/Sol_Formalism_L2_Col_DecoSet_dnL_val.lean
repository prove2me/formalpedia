-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.dnL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:31:37.42962+00:00
-- url     : https://prove2.me/submissions/67dec381-29da-43c2-a785-95dc656a6726

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Theorems.hex_72.hex_cf.Thm_Formalism_L2_Col_modP_ext_of_mem
import Theorems.hex_21.hex_8f.Thm_Formalism_L2_Col_modP_ext_funAt
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
open Formalism.L2.Col.DecoSet
namespace Formalism.L2.Col.DecoSet
theorem _root_.solution (d : DecoSet E n ST SG) (P : ST) (hP : MoveHyp ST SG P) {g : Module.Dual (𝓞 E ⧸ P.1.asIdeal) (d.lk P)}
    (hg : g ≠ 0) : (d.dnL P g).1 = d.1.dn P (modP.ext P.1 (d.1.kerAt P) g) := by
  have hF := modP.ext_funAt P.1 (d.1.kerAt P) g
  have hl := (d.2.dnN_spec P hP.ne).2.2.2
  have hok : (d.1.dn P (modP.ext P.1 (d.1.kerAt P) g)).Ok := by
    refine d.2.dn P hP ?_ ?_ ?_ ?_
    · rw [hl]; exact hF.add
    · rw [hl]; exact hF.smul
    · rw [hl]; exact hF.off
    · obtain ⟨z, hz⟩ : ∃ z, g z ≠ 0 := by
        by_contra H
        push Not at H
        exact hg (LinearMap.ext H)
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact ⟨x.1, Submodule.mem_sup_left x.2, by rw [modP.ext_of_mem]; exact hz⟩
  unfold dnL DecoSet.dn
  rw [dif_pos hok]
end Formalism.L2.Col.DecoSet
