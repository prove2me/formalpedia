-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.natCast_mem_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:51:36.91601+00:00
-- url     : https://prove2.me/submissions/17e2256f-a582-405e-a078-135cec4f9eea

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
open Formalism.MainNotions.Gaps.LG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
variable {k : ℕ} (P : Par F E k) (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution {p : ℕ} (hp : (p : 𝓞 F) ∈ v.asIdeal) :
    ((p : ℕ) : v.adicCompletionIntegers F) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have h := (v.valuation_lt_one_iff_mem (K := F) (p : 𝓞 F)).2 hp
  rw [← Formalism.UG.P.levelaf_valued_algebraMap] at h
  have e : algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (p : 𝓞 F)) =
      (p : v.adicCompletion F) := by rw [map_natCast, map_natCast]
  replace h : Valued.v ((p : ℕ) : v.adicCompletion F) < 1 := by rw [← e]; exact h
  intro h1
  rw [show (((p : ℕ) : v.adicCompletionIntegers F) : v.adicCompletion F) = (p : v.adicCompletion F) from
    by push_cast; rfl] at h1
  exact absurd h1 h.ne
end Formalism.MainNotions.Gaps.LevGap
