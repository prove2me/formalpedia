-- Prove2me | solution 1 for UpperTheory.V.Z.Bc.sym3AutK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T12:53:48.816483+00:00
-- url     : https://prove2.me/submissions/b167be92-309c-4adf-bc91-f6bd54bfc55f

import Definitions.hex_4a.hex_02.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_NewtonThorneSym
import Definitions.hex_66.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_IsAutQ
import Definitions.hex_f0.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_GaloisRepRankTwoRealOf
import Definitions.hex_e0.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_SymmetricCubeUnits_Sym3AutKOf
import Theorems.hex_bd.hex_20.Thm_UpperTheory_V_Z_Bc_UpAll_autQ
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Base
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Bc
namespace UpperTheory.V.Z.Bc
theorem _root_.solution (h : UpAll) (ha : Lit.SymmetricCubeAutomorphyOverRationals) : Sym3AutK :=
  fun Ω _ _ _ l _ ι ρ h1 h2 h3 h4 => h.autQ (by norm_num) (ha Ω l ι ρ h1 h2 h3 h4)
end UpperTheory.V.Z.Bc
