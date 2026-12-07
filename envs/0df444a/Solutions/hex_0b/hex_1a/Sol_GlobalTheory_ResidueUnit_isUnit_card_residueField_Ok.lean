-- Prove2me | solution 1 for GlobalTheory.ResidueUnit.isUnit_card_residueField_Ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:58.777594+00:00
-- url     : https://prove2.me/submissions/f68e5898-f60c-4fd8-97b5-a5b1744dd756

import Mathlib
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemThPsiOfMemSpan
import Definitions.hex_c5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitCardResidueFieldOffExceptionalPlaces
import Theorems.hex_58.hex_ae.Thm_GlobalTheory_ResidueUnit_card_residueField_coprime
import Theorems.hex_10.hex_88.Thm_GlobalTheory_ResidueUnit_natCast_mem_maximalIdeal_of_finite
import Theorems.hex_45.hex_d5.Thm_GlobalTheory_ResidueUnit_isUnit_of_coprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ResidueUnit
namespace GlobalTheory.ResidueUnit
theorem _root_.solution {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
    (i : X.Tw) (k : ℕ) (PP : Pl D.host.E) :
    PP ∉ X.S0 i → IsUnit ((Nat.card (kP PP) : ℕ) : X.Ok i k) := by
  intro hP
  have hl : ((X.l i : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal := fun h => hP (X.twistExcludedPlaces_contains_residueChar i h)
  haveI := X.Ok_fin i k
  exact isUnit_of_coprime _ _ (card_residueField_coprime PP (X.l i) (X.lPrime i).out hl)
    (natCast_mem_maximalIdeal_of_finite (O := X.O i) (X.l i) (X.O_l i))
end GlobalTheory.ResidueUnit
