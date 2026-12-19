-- Prove2me | solution 1 for UpperTheory.V.Z.Bc.wide_of_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T22:57:33.573769+00:00
-- url     : https://prove2.me/submissions/dcef9abd-812f-456b-be08-63a1a9abf7d1

import Definitions.hex_e0.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_SymmetricCubeUnits_Sym3AutKOf
import Definitions.hex_c4.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcPolar
import Definitions.hex_96.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_BcAtt0
import Definitions.hex_e6.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_WeakEx
import Definitions.hex_02.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_NormQuad
import Definitions.hex_63.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_CrystallineBaseChange_SelfIso
import Definitions.hex_5a.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_WideOfCyclic
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_33.hex_ea.Thm_UpperTheory_V_Af_Bc_bcAtt
import Theorems.hex_62.hex_97.Thm_UpperTheory_V_Af_Bc_irrBasic
import Theorems.hex_64.hex_dd.Thm_UpperTheory_V_Af_Bc_noTwist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Bc
open UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Published
namespace UpperTheory.V.Z.Bc
theorem _root_.solution (hP : Hypotheses₂) (hQ : QuadBaseChange) : Wide := ⟨by
  intro F E Ω _ _ _ _ _ _ _ _ _ _ _ _ l _ ι hE n hn r hr ⟨π, hreg, hatt⟩ hirr
  obtain ⟨P, hBC⟩ := (hQ F E hE n hn π).resolve_left
    fun ⟨η, hη, ht⟩ => Bc.noTwist hP F E Ω l ι hE n r π hr hatt hirr η hη ht
  have h := Bc.bcAtt F E Ω l ι n r π P hBC
  exact ⟨P, h.1 hreg, h.2 hatt ((Bc.irrBasic.1 _ Unit _ n _).2.1 hirr)⟩⟩
end UpperTheory.V.Z.Bc
