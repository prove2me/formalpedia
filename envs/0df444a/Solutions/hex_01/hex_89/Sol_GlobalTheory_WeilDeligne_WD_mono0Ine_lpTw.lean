-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.WD.mono0Ine_lpTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:09:09.143487+00:00
-- url     : https://prove2.me/submissions/3e4034f0-60ee-45c6-bcb3-eff426dd3b29

import Mathlib
import Definitions.hex_5f.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedGaloisRepPublished_da19d98d5139afde
import Definitions.hex_82.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSquareIntegrable_ca479af861b9c59c
import Definitions.hex_18.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedGaloisRepNarrow2
import Theorems.hex_21.hex_cf.Thm_GlobalTheory_WeilDeligne_WDRep_mono0Ine_tw
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind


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
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
open GlobalTheory.WeilDeligne.WD
namespace GlobalTheory.WeilDeligne.WD
theorem _root_.solution (x : WD h) (s : ℝ) (χ : Ine (F := E) A → ℂ) :
    mono0Ine (lpTw x s) χ ↔ mono0Ine x χ := by
  induction x using ind with
  | hP n a => rw [lpTw_mk, mono0Ine_mk, mono0Ine_mk, WDRep.mono0Ine_tw]
end GlobalTheory.WeilDeligne.WD
