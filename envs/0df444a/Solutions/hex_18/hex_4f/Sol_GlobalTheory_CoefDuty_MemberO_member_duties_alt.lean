-- Prove2me | solution 1 for GlobalTheory.CoefDuty.MemberO.member_duties_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:45.398007+00:00
-- url     : https://prove2.me/submissions/f4afe937-c1fb-425a-a3ad-6afad84cb7f6

import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContainsAfterLocalization
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_80.hex_ce.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ForcedByAutomorphicSemisimpleData
import Definitions.hex_bf.hex_7f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ContainsWithLoc
import Theorems.hex_b1.hex_4b.Thm_GlobalTheory_CoefDuty_MemberO_contains_fixZ_alt
import Theorems.hex_0d.hex_e9.Thm_GlobalTheory_CoefDuty_MemberO_contains_big_of_built
import Theorems.hex_c8.hex_13.Thm_GlobalTheory_CoefDuty_MemberO_chosen_iff
import Theorems.hex_81.hex_f0.Thm_GlobalTheory_CoefDuty_MemberO_goodR_iff
import Theorems.hex_e3.hex_f3.Thm_GlobalTheory_CoefDuty_MemberO_live_iff
import Theorems.hex_ca.hex_7e.Thm_GlobalTheory_CoefDuty_MemberO_taken_iff
import Theorems.hex_09.hex_cd.Thm_GlobalTheory_CoefDuty_MemberO_zdecomp_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.CoefDuty
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.MemberO
namespace GlobalTheory.CoefDuty.MemberO
theorem _root_.solution : ∀ (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : _root_.GlobalTheory.HeightCounting.CharFrameHostEmbedding D cf jE) (M : MtFam D) (C : NChoice D) (tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E) (big : D.what₂.places.Pl → Finset ℂ) (L : LocAll (lay0 D)), _root_.GlobalTheory.CoefDuty.BuiltAlt A M C tup big L → ∀ i : L.X.nd.Loc, Contains (withLoc L).nd (withLoc L).naut i ↑(big (L.X.nd.w i)) ∧ Contains L.lay.fixZ.nd L.lay.fixZ.naut i ↑(big (L.X.nd.w i)) ∧ (Live (withLoc L).nd i ↔ Live L.lay.fixZ.nd i) ∧ (ZDecomp (withLoc L).nd i ↔ ZDecomp L.lay.fixZ.nd i) ∧ (∀ S, Chosen (withLoc L).nd (withLoc L).naut i S ↔ Chosen L.lay.fixZ.nd L.lay.fixZ.naut i S) ∧ ((∃ r, GoodR (withLoc L).nd i r) ↔ ∃ r, GoodR L.lay.fixZ.nd i r) ∧ ((∃ r ρ, GoodR (withLoc L).nd i r ∧ TakenWild (withLoc L).nd i r ρ) ↔ ∃ r ρ, GoodR L.lay.fixZ.nd i r ∧ TakenWild L.lay.fixZ.nd i r ρ) := fun _ _ _ _ _ _ _ _ L hL i =>
  ⟨_root_.GlobalTheory.CoefDuty.MemberO.contains_big_of_built hL i, _root_.GlobalTheory.CoefDuty.MemberO.contains_fixZ_alt hL i, live_iff L i, zdecomp_iff L i, chosen_iff L i, goodR_iff L i, taken_iff L i⟩
end GlobalTheory.CoefDuty.MemberO
