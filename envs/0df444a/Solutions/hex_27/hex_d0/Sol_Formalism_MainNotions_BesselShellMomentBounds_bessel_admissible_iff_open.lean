-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.bessel_admissible_iff_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:05:35.972561+00:00
-- url     : https://prove2.me/submissions/336a7f51-6f7b-4097-84ab-f7893d010dbe

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_3e.hex_43.Thm_Formalism_MainNotions_BesselShellMomentBounds_interlacing_signs_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (hL : Formalism.MainNotions.S.UnitaryLevelOperators.stLetters) (hW : Formalism.MainNotions.S.UnitaryLevelOperators.stWaveLetters) (D : D7) (Gm : GM)
    (CB Co Cd C0 CA Cg₁ Cg₂ c C₁ : ℝ) (Ks : ℕ) (E₀ Eg E₁ E₂ E₃ Cs C₃ Ch Cg Cq : ℝ) :
    admitted D Gm CB Co Cd C0 CA Cg₁ Cg₂ c C₁ Ks E₀ Eg E₁ E₂ E₃ Cs C₃ Ch Cg Cq ↔
      AdmOpen D Gm CB Co Cd C0 CA Cg₁ Cg₂ c C₁ Ks E₀ Eg E₁ E₂ E₃ Cs C₃ Ch Cg Cq := by
  constructor
  · rintro ⟨h1, h2, ⟨h3a, -⟩, ⟨-, h4b⟩, h5, h6, h7, ⟨-, h8b⟩, rest⟩
    exact ⟨h1, h2, h3a, h4b, h5, h6, h7, h8b, rest⟩
  · rintro ⟨h1, h2, h3a, h4b, h5, h6, h7, h8b, rest⟩
    exact ⟨h1, h2, ⟨h3a, interlacing_signs_real D⟩, ⟨hL, h4b⟩, h5, h6, h7, ⟨hW, h8b⟩, rest⟩
end Formalism.MainNotions.BesselShellMomentBounds
