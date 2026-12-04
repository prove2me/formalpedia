-- Prove2me | Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:22:40.114534+00:00
-- url     : https://prove2.me/theorems/0888948d-84c4-56cd-b2d7-8a786b942ff5
-- title:
--   Mass Ratio Unfolded Of Theorem Two
-- statement:
--   Definitions and structural lemmas for Mass Ratio Unfolded Of Theorem Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/MassRatioUnfoldedOfTheoremTwo.lean

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory
def MassRatioUnderVolume (D : D7) : Prop := StandardLattice.VolTie D → StandardLattice.VolumeRatio₂ D
def GenusMassUnderVolume (D : D7) : Prop := StandardLattice.VolTie D → StandardLattice.DefiniteVolumeEqMass D
variable {eps : ℝ}
end Formalism.MainNotions.RT
end


