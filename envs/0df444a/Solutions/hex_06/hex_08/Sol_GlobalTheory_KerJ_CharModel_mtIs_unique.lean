-- Prove2me | solution 1 for GlobalTheory.KerJ.CharModel.mtIs_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:29.774929+00:00
-- url     : https://prove2.me/submissions/cb64b186-e825-434d-b9a0-6d67aea4d980

import Mathlib
import Definitions.hex_05.hex_03.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MtType
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfDiagMulFinPartI
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelCharactersEqReference
import Theorems.hex_d3.hex_8f.Thm_GlobalTheory_KerJ_CharModel_isFin_finPart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_KerJ_CharModel_eDt_finPart
import Theorems.hex_77.hex_39.Thm_GlobalTheory_Mem_Chr_finPartI_eq_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.CharModel
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr (finPartI finPartI_eq_self unitIdl)
variable {D : D7} {C : CharFrame D} (Dt : DtTied D C) {nch : NChoice D} (Tp : TupTied D C nch)
namespace GlobalTheory.KerJ.CharModel
theorem _root_.solution {μ : D.what₂.Tup} {mt mt' : ℕ → D.Dt →* ℂˣ} (h : MtIs Dt Tp μ mt) (h' : MtIs Dt Tp μ mt')
    (j : Fin D.R.m) : mt (j.1 + 1) = mt' (j.1 + 1) := by
  refine MonoidHom.ext fun t => ?_
  obtain ⟨a, rfl⟩ := Dt.surj t
  rw [← eDt_finPart Dt a, h j _ (isFin_finPart a), h' j _ (isFin_finPart a)]
end GlobalTheory.KerJ.CharModel
