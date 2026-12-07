-- Prove2me | Definitions.hex_61.hex_0e.Def_Development_WeilBound_ThetaLifts_SphericalLattices_UnrAtDiv
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_UnrAtDiv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:38:44.587156+00:00
-- url     : https://prove2.me/theorems/610e4496-f3bf-5505-9324-7e2b18d040b4
-- title:
--   Unr At Div
-- statement:
--   Definitions and structural lemmas for Unr At Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/UnrAtDiv.lean

import Definitions.hex_df.hex_44.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDefs
import Definitions.hex_4e.hex_c1.Def_Development_WeilBound_ThetaLifts_DoubleEigenvalues_DblEigenW
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
end PositivityTheory.Sph
end


