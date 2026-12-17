-- Prove2me | solution 1 for GlobalTheory.ShFam.GalCarry.mixDual_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:10:15.194974+00:00
-- url     : https://prove2.me/submissions/83c02331-b0e0-4b2b-8891-4811cb6284ad

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedMetricAtAllRadii
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GalCarry
open Matrix GlobalTheory.GradedNorm
namespace GlobalTheory.ShFam.GalCarry
theorem _root_.solution {m m' : ℕ} (h : m = m') (s : ℝ) (M₀ M : Matrix (Fin m') (Fin m') ℂ) :
    mixDual s (M₀.submatrix (Fin.cast h) (Fin.cast h)) (M.submatrix (Fin.cast h) (Fin.cast h)) =
      (mixDual s M₀ M).submatrix (Fin.cast h) (Fin.cast h) := by
  subst h; rfl
end GlobalTheory.ShFam.GalCarry
