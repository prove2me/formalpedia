-- Prove2me | Definitions.hex_b4.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_MuValFix
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_MuValFix
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:23:08.10305+00:00
-- url     : https://prove2.me/theorems/b4df748e-b5a8-5581-9007-2826b84a54ad
-- title:
--   Mu Val Fix
-- statement:
--   Definitions and structural lemmas for Mu Val Fix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MuValFix.lean

import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.Pj


