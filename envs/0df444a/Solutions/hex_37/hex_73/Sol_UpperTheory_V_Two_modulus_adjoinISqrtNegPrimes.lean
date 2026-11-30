-- Prove2me | solution 1 for UpperTheory.V.Two.modulus_adjoinISqrtNegPrimes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:57:13.197981+00:00
-- url     : https://prove2.me/submissions/7de2447b-68ae-4c23-bcf8-6d94c6aaee8a

import Definitions.hex_8b.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_Mk0IdMapCongr
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_14.hex_a3.Thm_UpperTheory_V_IsConjOm_cyc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum
open scoped Pointwise
open UpperTheory UpperTheory.V
open UpperTheory.V.Two
namespace UpperTheory.V.Two
theorem _root_.solution (M : AbF) {q d : ℕ} (hq : 0 < q) (hd : 0 < d) : (base2 M q d).m = M.m * 4 * q * d := by
  simp only [base2, withI, AbF.sup, AbF.cyc, AbF.quad]
  rw [max_eq_left (by omega : 1 ≤ 4), max_eq_left (by omega : 1 ≤ q), max_eq_left (by omega : 1 ≤ d)]
end UpperTheory.V.Two
