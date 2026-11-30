-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma.GamEqAt.gamAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:51:48.950462+00:00
-- url     : https://prove2.me/submissions/fdee79ab-ea0e-4582-ad89-b4c576c565ea

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_ed.hex_42.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrincipalCongruenceGamma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.L2.Pj
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma
namespace GamEqAt
theorem _root_.solution {T : Core D} {j : ℕ} {σ : T.Q.c.F →+* ℂ} (h : GamEqAt T j σ) : GamAt T j σ :=
  fun k => (h k).ge
end GamEqAt
end GlobalTheory.IndefiniteRowSideFullHecke.PrincipalCongruenceGamma
