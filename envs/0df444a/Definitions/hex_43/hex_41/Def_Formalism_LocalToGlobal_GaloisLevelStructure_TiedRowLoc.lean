-- Prove2me | Definitions.hex_43.hex_41.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedRowLoc
-- name    : Formalism_LocalToGlobal_GaloisLevelStructure_TiedRowLoc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T17:25:04.47742+00:00
-- url     : https://prove2.me/theorems/4341bcf7-fab9-549f-9856-c2f71398f5cb
-- title:
--   Tied Row Loc
-- statement:
--   Definitions and structural lemmas for Tied Row Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/TiedRowLoc.lean

import Definitions.hex_28.hex_19.Def_Formalism_LocalToGlobal_GaloisLevelStructure_NGalTied
import Definitions.hex_f6.hex_c4.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsRowLoc
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
namespace Formalism.L2
structure RowFrame (D : D7) where
  rep : D.what₂.FT → NG.FinTyp D.host.E D.R.r
  inj : ∀ σ σ', (rep σ).Iso (rep σ') → σ = σ'
structure RowLocTied (D : D7) (lp : LPTiedPlaceholder D) (F : RowFrame D) : Prop where

  sat : ∀ (i : D.nd.Loc) (σ : D.what₂.FT) v (w : PlE D.host), NG.OverPl w v → ∀ (Dv : InertDatum D.host.E D.R.r v w),
    (∃ α, NG.SatAtS (F.rep σ).S Dv α) → ∃ α, NG.SatAtS (F.rep σ).S Dv α ∧ D.naut.satW i σ w = Finset.univ.val.map α
variable {D : D7} {lp : LPTiedPlaceholder D} {F : RowFrame D}
end Formalism.L2


