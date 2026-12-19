-- Prove2me | Definitions.hex_b3.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_NormGal
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_NormGal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T18:38:40.119778+00:00
-- url     : https://prove2.me/theorems/b3c795a8-35b8-5618-be16-aab7f7f76fdf
-- title:
--   Norm Gal
-- statement:
--   Definitions and structural lemmas for Norm Gal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/NormGal.lean

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_52.hex_24.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PresTr
import Definitions.hex_b1.hex_43.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_KumAlg
import Definitions.hex_50.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_KumTriv
import Definitions.hex_ef.hex_12.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DvdOfNormLe
import Definitions.hex_f2.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PolyEx
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7
theorem ng_ndvd {l m : ℕ} [Fact l.Prime] (x : (ZMod (l ^ (m + 1)))ˣ) : ¬ l ∣ (x : ZMod (l ^ (m + 1))).val := by
  have h := ZMod.val_coe_unit_coprime x
  intro hd
  have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hd h) (dvd_pow_self l (by omega))
  exact (Fact.out : l.Prime).one_lt.ne' this


