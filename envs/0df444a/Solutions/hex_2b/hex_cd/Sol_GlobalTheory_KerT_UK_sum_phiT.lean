-- Prove2me | solution 1 for GlobalTheory.KerT.UK.sum_phiT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:14.643137+00:00
-- url     : https://prove2.me/submissions/b15a38fd-13e4-4153-a2d9-95c7170daf5a

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_49.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UkTermOfMoveStep
import Theorems.hex_d0.hex_cc.Thm_GlobalTheory_KerT_UK_phiT_eq
import Theorems.hex_cf.hex_9c.Thm_GlobalTheory_KerT_UK_up_unique
import Theorems.hex_01.hex_be.Thm_GlobalTheory_KerT_UK_dn_unique
import Theorems.hex_9e.hex_04.Thm_GlobalTheory_KerT_UK_exists_dn_of_up
import Theorems.hex_15.hex_97.Thm_GlobalTheory_KerT_UK_exists_up_of_dn
import Theorems.hex_be.hex_48.Thm_GlobalTheory_KerT_UK_sum_ite_unique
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
namespace GlobalTheory.KerT.UK
theorem _root_.solution (K : Type) [Field K] {P : ST} (hP : MoveHyp ST SG P) (hP' : MoveHyp ST SG' P) {q : 𝓞 E} (hq : q ∈ P.1.asIdeal)
    (hq2 : q ∉ P.1.asIdeal ^ 2) (d : DecoSet E a ST SG) (d' : DecoSet E b ST SG') (U : Finset (DecoSet E b ST SG'))
    (D : Finset (DecoSet E a ST SG)) (hU : ∀ d₁, d₁ ∈ U ↔ d'.1.IsUp P q d₁.1) (hD : ∀ d₀, d₀ ∈ D ↔ d₀.1.IsUp P q d.1)
    (x : HomE E a b) : ∑ d₁ ∈ U, phiT K d.1 d₁.1 x = ∑ d₀ ∈ D, phiT K d₀.1 d'.1 x := by
  classical
  simp_rw [phiT_eq]
  rw [sum_ite_unique U (fun d₁ => Rel d.1 d₁.1 x) fun u hu v hv ru rv =>
      Subtype.ext (up_unique hP' hq hq2 d.2 d'.2 ((hU u).1 hu) ((hU v).1 hv) ru rv),
    sum_ite_unique D (fun d₀ => Rel d₀.1 d'.1 x) fun u hu v hv ru rv =>
      Subtype.ext (dn_unique hP hq hq2 u.2 v.2 ((hD u).1 hu) ((hD v).1 hv) ru rv)]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨u, hu, ru⟩
    obtain ⟨d₀, h1, h2, h3⟩ := exists_dn_of_up hP hP' hq hq2 d.2 d'.2 ((hU u).1 hu) ru
    exact ⟨⟨d₀, h1⟩, (hD _).2 h2, h3⟩
  · rintro ⟨u, hu, ru⟩
    obtain ⟨d₁, h1, h2, h3⟩ := exists_up_of_dn hP hP' hq hq2 d'.2 u.2 ((hD u).1 hu) ru
    exact ⟨⟨d₁, h1⟩, (hU _).2 h2, h3⟩
end GlobalTheory.KerT.UK
