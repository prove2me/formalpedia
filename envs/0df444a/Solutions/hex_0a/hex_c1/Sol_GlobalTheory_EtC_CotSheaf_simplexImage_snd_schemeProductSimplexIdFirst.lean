-- Prove2me | solution 1 for GlobalTheory.EtC.CotSheaf.simplexImage_snd_schemeProductSimplexIdFirst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:00:40.952547+00:00
-- url     : https://prove2.me/submissions/a6b7efd6-907f-42f9-a993-37e84251f3ed

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleCochainPresheafIsSheaf
import Theorems.hex_f5.hex_a9.Thm_GlobalTheory_EtC_CotSheaf_snd_mkS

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
theorem _root_.solution {F : Spc} {W : Scheme.{0}} (z : Sx F p W) : Sx.map prod.snd (mk1 z) = z :=
  snd_mkS (A := sch.obj W) _ _
end GlobalTheory.EtC.CotSheaf
