-- Prove2me | solution 1 for GlobalTheory.KerT.UK.intAt_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:17:31.355641+00:00
-- url     : https://prove2.me/submissions/92bc0238-0afa-4682-a953-412582484fe6

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_b1.hex_53.Thm_GlobalTheory_KerT_UK_mem_localization_of_smul_mem
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_71.hex_f1.Thm_GlobalTheory_CharValCompare_exists_isFr
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_aa.hex_eb.Thm_GlobalTheory_CharValCompare_ordDet_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.UK
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (AgreeOff InBox moveScal idxExp locScal)
open GlobalTheory.CharValCompare (IsFr exists_isFr ordDet_eq intAt_iff dt dt_eq dt_ne)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
omit [StarRing E]
namespace GlobalTheory.KerT.UK
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {N : Submodule (𝓞 E) (Sp E n)} {t : E} (ht : IntAt P t) {v : Sp E n}
    (h : v ∈ localization₂ P.asIdeal N) : t • v ∈ localization₂ P.asIdeal N := by
  obtain ⟨r, s, hs, e⟩ := ht
  refine mem_localization_of_smul_mem hs ?_
  rw [← algebraMap_smul E s, smul_smul, e, algebraMap_smul]
  exact Submodule.smul_mem _ r h
end GlobalTheory.KerT.UK
