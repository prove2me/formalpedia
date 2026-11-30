-- Prove2me | solution 1 for GlobalTheory.EtC.CotSheaf.fst_pm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:52:58.097238+00:00
-- url     : https://prove2.me/submissions/5bdd93f8-7e78-4837-8ec9-425e52fb79f0

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheaf
import Theorems.hex_e1.hex_0b.Thm_P2M_GlobalTheory_EtC_CotSheaf_map_comp__fa2230bc2f38

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CotSheaf
variable {p : ℕ}
namespace GlobalTheory.EtC.CotSheaf
theorem _root_.solution {F : Spc} {U U' V : Scheme.{0}} (f : U' ⟶ U) (y : Sx (sch.obj U' ⨯ F) p V) :
    (Sx.map prod.fst (Sx.map (prod.map (sch.map f) (𝟙 F)) y) : V ⟶ U) = (Sx.map prod.fst y : V ⟶ U') ≫ f := by
  rw [← map_comp', prod.map_fst, map_comp']
  rfl
end GlobalTheory.EtC.CotSheaf
