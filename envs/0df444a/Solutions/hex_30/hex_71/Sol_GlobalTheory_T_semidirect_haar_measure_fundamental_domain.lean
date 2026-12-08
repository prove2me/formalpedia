-- Prove2me | solution 1 for GlobalTheory.T.semidirect_haar_measure_fundamental_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:03:44.081436+00:00
-- url     : https://prove2.me/submissions/63b12fa2-f044-4984-9889-cea1ba19ed57

import Mathlib
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomain
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomainStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_8f.hex_d8.Thm_GlobalTheory_Unf_semiFd_iterated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (S H : HSp D) (N : Subgroup (GA D S)) (s : GA D H →* GA D S), Continuous s → IsClosed (N : Set (GA D S)) → (∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N) → (∀ n ∈ N, ∀ n' ∈ N, ∀ h h', n * s h = n' * s h' → n = n' ∧ h = h') → (∀ n ∈ N, ∀ h, n * s h ∈ GQ S ↔ n ∈ GQ S ∧ h ∈ GQ H) → ∀ (vH : Vol H) (ν : Measure N) (𝓝 : Set N), ν.IsHaarMeasure → IsFundamentalDomain ((GQ S).subgroupOf N) 𝓝 ν → (semiMeas N s vH.μ ν).IsHaarMeasure → ∃ 𝓡 : Set (N ⊔ s.range : Subgroup (GA D S)), IsFundamentalDomain ((GQ S ⊓ (N ⊔ s.range)).subgroupOf (N ⊔ s.range)) 𝓡 (semiMeas N s vH.μ ν) ∧ ∀ f : GA D S → ℂ, Measurable f → (IntegrableOn (fun r : (N ⊔ s.range : Subgroup (GA D S)) => f r) 𝓡 (semiMeas N s vH.μ ν) ↔ AbsConv vH.μ vH.𝓕 ν 𝓝 fun h n => f (n.1 * s h)) ∧ (AbsConv vH.μ vH.𝓕 ν 𝓝 (fun h n => f (n.1 * s h)) → ∫ r in 𝓡, f (r : GA D S) ∂(semiMeas N s vH.μ ν) = ∫ h in vH.𝓕, ∫ n in 𝓝, f (n.1 * s h) ∂ν ∂vH.μ) := by
  first | exact @GlobalTheory.Unf.semiFd_iterated | exact GlobalTheory.Unf.semiFd_iterated | (intros; apply GlobalTheory.Unf.semiFd_iterated <;> assumption)
end _root_.GlobalTheory.T
