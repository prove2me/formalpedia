-- Prove2me | solution 1 for GlobalTheory.T.eigen_metric_flag_compactification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:29:33.729838+00:00
-- url     : https://prove2.me/submissions/f5a8192a-7bf3-4391-9659-3ad99ab9f5a1

import Mathlib
import Definitions.hex_f4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricFlagCompactification
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_b0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricFlagCompactificationStatement
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_d0.hex_87.Thm_GlobalTheory_ShFam_FlagCpt_smoothOn_met_of_eigMet
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β) [SmoothOfRelativeDimension Dw.dim (genStr Z)] (F : Type) [Field F] [NumberField F] (e : F ≃+* c.F) (Y : FlagCpt Z e) (σ : F →+* ℂ) (G : EigMet Z (embOf e σ)) (T : Set (CxPts (genStr Z) (embOf e σ))), IsOpen T → G.SmoothOn (manifold Z (embOf e σ)) T → ∀ n : Pad.Letter Dw → ℤ, IsOpen (Y.down ⁻¹' T : Set (Y.Y.pts σ)) ∧ (Y.met G n).SmoothOn (Y.down ⁻¹' T) := by
  first | exact @GlobalTheory.ShFam.FlagCpt.smoothOn_met_of_eigMet | exact GlobalTheory.ShFam.FlagCpt.smoothOn_met_of_eigMet | (intros; apply GlobalTheory.ShFam.FlagCpt.smoothOn_met_of_eigMet <;> assumption)
end _root_.GlobalTheory.T
