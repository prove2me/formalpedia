-- Prove2me | solution 1 for GlobalTheory.FlagAmple.BorelWeil.exists_tauEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:08:01.979491+00:00
-- url     : https://prove2.me/submissions/e8e80bf5-d71c-413f-8cf5-bd22f7dabd6f

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetDivZero
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagSteps
import Theorems.hex_24.hex_36.Thm_GlobalTheory_FlagAmple_BorelWeil_conjEmb_tauEmb_rt
import Theorems.hex_35.hex_be.Thm_GlobalTheory_FlagAmple_BorelWeil_exists_of_places

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
noncomputable section
open GlobalTheory GlobalTheory.FlagAmple GlobalTheory.FlagAmple.BorelWeil
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam GlobalTheory.ShFam.Pad
variable {D : D7} (A : Amb D)
namespace GlobalTheory.FlagAmple.BorelWeil
theorem _root_.solution (τ : D.host.E →+* ℂ) (h : τ (A.H.rt : D.host.E) = A.H.rt0) : ∃ t, DV.tauEmb D t = τ := by
  obtain ⟨t, h1 | h1⟩ := exists_of_places τ
  · exact ⟨t, h1⟩
  · exact absurd (h1 ▸ h) (conjEmb_tauEmb_rt A t)
end GlobalTheory.FlagAmple.BorelWeil
