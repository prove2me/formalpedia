-- Prove2me | solution 1 for GlobalTheory.KerT.UK.dn_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:34.518985+00:00
-- url     : https://prove2.me/submissions/4cf7a49c-f8e3-437c-b325-9adaa70948d6

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_21.hex_68.Thm_GlobalTheory_KerT_UK_up_N
import Theorems.hex_78.hex_94.Thm_GlobalTheory_KerT_UK_up_be
import Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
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
variable {P : ST} (hP : MoveHyp ST SG P) (hP' : MoveHyp ST SG' P) {q : 𝓞 E} (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2)
  {d : Deco E a ST SG} {d' : Deco E b ST SG'} (hd : d.Ok) (hd' : d'.Ok) {x : HomE E a b}
include hP hq hq2
namespace GlobalTheory.KerT.UK
theorem _root_.solution {d₁ d₂ : Deco E a ST SG} (hd₁ : d₁.Ok) (hd₂ : d₂.Ok) (h₁ : d₁.IsUp P q d) (h₂ : d₂.IsUp P q d)
    (r₁ : Rel d₁ d' x) (r₂ : Rel d₂ d' x) : d₁ = d₂ := by
  have hN : d₁.N = d₂.N := (up_N hP hq hq2 hd₁ h₁).trans (up_N hP hq hq2 hd₂ h₂).symm
  refine hd₁.ext_on hd₂ hN (fun Q y hy => ?_) fun w y _ => by rw [up_be h₁, up_be h₂]
  rw [← (r₁ Q y (le_locP _ _ hy)).2, ← (r₂ Q y (le_locP _ _ (hN ▸ hy))).2]
end GlobalTheory.KerT.UK
