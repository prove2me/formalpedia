-- Prove2me | solution 1 for GlobalTheory.CoefDuty.Model.takenAfter_of_takenWild
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:17:22.393077+00:00
-- url     : https://prove2.me/submissions/41236f7b-2fc9-4c1b-9680-bfd5d3def0dd

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Model
open GlobalTheory.CoefDuty
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable {N₀ N₁ N₂ : NData R H what₂} {A₀ : NAut N₀} {A₁ : NAut N₁} {A₂ : NAut N₂} {i₀ : N₀.Loc} {i₁ : N₁.Loc} {i₂ : N₂.Loc}
namespace GlobalTheory.CoefDuty.Model
theorem _root_.solution (N : NData R H what₂) (i : N.Loc) (rep : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
    (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (h : TakenWild N i rep ρ) : GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices.TakenAfter N i rep ρ := by
  obtain ⟨A, a1, a2, a3, a4, a5, a6, a7, TA, repA, ρA, χA, hE, hS, hC⟩ := h
  refine ⟨A, a1, a2, a3, a4, a5, a6, a7, TA, repA, ρA, χA, hE, hS, fun π hπ => ?_⟩
  obtain ⟨g0, L, eB, e1, X0, hg, hc, hr⟩ := hC π hπ
  exact ⟨g0, L, eB, e1, X0, hg.1, hc, hr⟩
end GlobalTheory.CoefDuty.Model
