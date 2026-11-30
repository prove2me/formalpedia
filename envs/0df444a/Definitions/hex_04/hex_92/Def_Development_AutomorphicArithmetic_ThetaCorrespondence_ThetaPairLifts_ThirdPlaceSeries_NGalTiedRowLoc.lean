-- Prove2me | Definitions.hex_04.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NGalTiedRowLoc
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NGalTiedRowLoc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:08:02.025083+00:00
-- url     : https://prove2.me/theorems/04926d16-a1ee-5a6a-94cf-831529c42c2a
-- title:
--   NGal Tied Row Loc
-- statement:
--   Definitions and structural lemmas for NGal Tied Row Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/NGalTiedRowLoc.lean

import Definitions.hex_43.hex_41.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedRowLoc
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
namespace Formalism.L2
structure RowLocTiedAlt (D : D7) (lp : LPTiedPlaceholder D) (F : RowFrame D) : Prop where
  sat : ∀ (i : D.nd.Loc) (σ : D.what₂.FT) v (w : PlE D.host), NG.OverPl w v → ∀ (Dv : InertDatum D.host.E D.R.r v w),
    (∃ α, NG.SatAtS (F.rep σ).S Dv α) → ∃ α, NG.SatAtS (F.rep σ).S Dv α ∧ D.naut.satW i σ w = Finset.univ.val.map α
end Formalism.L2
end
end


