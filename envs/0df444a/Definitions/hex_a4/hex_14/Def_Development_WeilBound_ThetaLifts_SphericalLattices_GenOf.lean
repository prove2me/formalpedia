-- Prove2me | Definitions.hex_a4.hex_14.Def_Development_WeilBound_ThetaLifts_SphericalLattices_GenOf
-- name    : Development_WeilBound_ThetaLifts_SphericalLattices_GenOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T23:11:10.943606+00:00
-- url     : https://prove2.me/theorems/a414aa17-968d-5987-9244-246aa578e8e6
-- title:
--   Gen Of
-- statement:
--   Definitions and structural lemmas for Gen Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/GenOf.lean

import Definitions.hex_df.hex_44.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDefs
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RhoMemOfMkEq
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


