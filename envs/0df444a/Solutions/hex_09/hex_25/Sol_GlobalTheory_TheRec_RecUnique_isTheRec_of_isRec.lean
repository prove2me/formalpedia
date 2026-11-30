-- Prove2me | solution 1 for GlobalTheory.TheRec.RecUnique.isTheRec_of_isRec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:18:17.19705+00:00
-- url     : https://prove2.me/submissions/88287d29-41ef-44ed-aaff-0453e0877165

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
import Theorems.hex_9a.hex_84.Thm_GlobalTheory_TheRec_RecUnique_isTheRec
import Theorems.hex_57.hex_f9.Thm_GlobalTheory_LocLanglands_IsRec_toLit
import Theorems.hex_47.hex_e9.Thm_GlobalTheory_LocLanglands_Laws_toLit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TheRec
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.TheRec
namespace RecUnique
theorem _root_.solution (H : RecUnique) {h : IsPlaceOver A w} {rc : IrrGL (w.adicCompletion E) → WD h}
    (hrc : IsRec h rc) : IsTheRec h rc :=
  H.isTheRec hrc.toLit
end RecUnique
end GlobalTheory.TheRec
