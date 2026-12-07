-- Prove2me | solution 1 for GlobalTheory.AboveL.Near.of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:16:24.435498+00:00
-- url     : https://prove2.me/submissions/c8c9353d-6c0a-4f10-a88c-55090ca1c9c2

import Mathlib
import Definitions.hex_bb.hex_19.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSumOfSelf
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Theorems.hex_2e.hex_9a.Thm_GlobalTheory_AboveL_Near_refl
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.AboveL
variable {K Ω : Type} [Field Ω] [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {A : ValuationSubring Ω}
  {v : HeightOneSpectrum (𝓞 K)} {h : IsPlaceOver A v}
namespace GlobalTheory.AboveL
namespace Near
theorem _root_.solution {x y : WD h} (e : x = y) : Near x y := e ▸ Near.refl x
end Near
end GlobalTheory.AboveL
