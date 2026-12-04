-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.galois_theorem_third_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:55.547115+00:00
-- url     : https://prove2.me/submissions/54bcc51a-ad0b-4c12-a8f1-2eb73d20189f

import Definitions.hex_50.hex_09.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisThirdWithGenerator
import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Definitions.hex_3c.hex_a8.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealAllLiftThird
import Definitions.hex_93.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisThirdWithGenerator
import Theorems.hex_3a.hex_ed.Thm_Formalism_RepresentationBoundsCohomology_SF_primOver3_of
import Theorems.hex_b4.hex_83.Thm_Formalism_RepresentationBoundsCohomology_SF_galois_theorem_primitive_data


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2 Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution : GaloisTheoremThirdForm := by
  intro ℓ _ O _ _ _ _ X _ T d _ _ Ek Ω _ _ _ _ _ r π t ht bl χ₁ ε g₀ hyp L ϖ hϖ
  obtain ⟨eB, e₁, s, hAB, hall⟩ := galois_theorem_primitive_data ℓ O X T d Ek Ω r π t ht bl χ₁ ε g₀ hyp L ϖ hϖ
  exact ⟨eB, e₁, s, hAB, fun O' _ _ _ _ _ _ e he hspl =>
    primOver3_of ℓ O O' e Ek Ω T r π t ht bl χ₁ ε g₀ eB e₁ s (hall O' e he hspl)⟩
end Formalism.RepresentationBoundsCohomology.SF
