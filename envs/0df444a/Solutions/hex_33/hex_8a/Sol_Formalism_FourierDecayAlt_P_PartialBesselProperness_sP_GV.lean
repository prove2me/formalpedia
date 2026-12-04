-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselProperness.sP_GV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:50:14.088715+00:00
-- url     : https://prove2.me/submissions/c7e96de6-29f2-4686-bdb7-280840894e48

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Theorems.hex_ad.hex_84.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_leftFactor_mem
import Theorems.hex_d2.hex_83.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Sset_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
theorem _root_.solution (Bj : B.RealPlaceData k ρ Wp Wq) (x : PBQ.XP k p ρ) : PBQ.sP Bj x ∈ B.GV k (p + ρ) :=
  Formalism.FourierDecayAlt.P.BetaSesquilinearity.Sset_sub (leftFactor_mem Bj x)
end Formalism.FourierDecayAlt.P.PartialBesselProperness
