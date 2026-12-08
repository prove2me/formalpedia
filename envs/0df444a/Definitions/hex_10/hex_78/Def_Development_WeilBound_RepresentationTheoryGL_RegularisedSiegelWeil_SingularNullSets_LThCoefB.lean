-- Prove2me | Definitions.hex_10.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThCoefB
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThCoefB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T06:56:25.757486+00:00
-- url     : https://prove2.me/theorems/10788b39-47de-55e7-9b13-16b48aeb5f57
-- title:
--   LTh Coef B
-- statement:
--   Definitions and structural lemmas for LTh Coef B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LThCoefB.lean

import Definitions.hex_63.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThCoefA
import Theorems.hex_18.hex_1f.Thm_GlobalTheory_ThetaTransformMeas_countable_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
namespace PositivityTheory.Rg.Rsw.L.LThCoef
variable {D : D7}
abbrev Sp (W : HSp D) (n : ℕ) : Type := {x : Matrix (Fin W.rank) (Fin n) D.host.E // x.rank = W.rank}
instance countable_sp (W : HSp D) (n : ℕ) : Countable (Sp W n) := by
  have := GlobalTheory.ThetaTransformMeas.countable_field D.host.E
  have : Countable (Matrix (Fin W.rank) (Fin n) D.host.E) :=
    inferInstanceAs (Countable (Fin W.rank → Fin n → D.host.E))
  infer_instance
variable {W : HSp D} {n : ℕ} {m : Measure (GA D W)} {𝓕 : Set (GA D W)} {Ψ : Mx D W.rank n → ℂ}
def co (W : HSp D) (m : Measure (GA D W)) (𝓕 : Set (GA D W)) (Ψ : Mx D W.rank n → ℂ)
    (y : Matrix (Fin W.rank) (Fin n) D.host.E) : ℂ :=
  ∫ h in 𝓕, Ψ (mm (mt W h⁻¹) (rat y)) ∂m
end PositivityTheory.Rg.Rsw.L.LThCoef
end


