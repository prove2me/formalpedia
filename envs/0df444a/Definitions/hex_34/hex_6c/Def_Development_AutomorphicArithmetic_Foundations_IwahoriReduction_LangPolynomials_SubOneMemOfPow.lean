-- Prove2me | Definitions.hex_34.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_SubOneMemOfPow
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_SubOneMemOfPow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T16:05:45.331725+00:00
-- url     : https://prove2.me/theorems/346cf84a-ecb1-53a3-9cbb-3b4f872abaec
-- title:
--   Sub One Mem Of Pow
-- statement:
--   Definitions and structural lemmas for Sub One Mem Of Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/SubOneMemOfPow.lean

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_97.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneAddXPowSubOneMem
import Definitions.hex_f5.hex_cb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowSubOneMem
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7
noncomputable def colNm (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] : PowerSeries R →* PowerSeries R :=
  letI := (phi (R := R) p hp.out.pos).toRingHom.toAlgebra
  Algebra.norm (PowerSeries R)


