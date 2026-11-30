-- Prove2me | solution 1 for GlobalTheory.T.twisted_mu_part_in_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:54:42.518558+00:00
-- url     : https://prove2.me/submissions/c12aa97a-717d-4c87-bc50-a57426ba9012

import Mathlib
import Definitions.hex_3a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedMuPartInBaseChange
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_02.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedMuPartInBaseChangeStatement
import Theorems.hex_70.hex_93.Thm_GlobalTheory_MuBlock_mu_block_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, SumRepresentations.tie0 D → SumRepresentations.adm3 D → SumRepresentations.adm5 D → SumRepresentations.adm7 D → GlobalTheory.RowCopy.RowSize D → GlobalTheory.RowCopy.HeckeSplitOne D → ∀ (i : D.nd.Loc) (σ : D.what₂.FT) (P : D.naut.AV i) (Pa : List (Part D.naut.CG)), D.what₂.isot (D.nd.j i) σ ≠ ⊥ → thetaOf D.nd D.naut i σ P → IsBCV D.nd D.naut i P Pa → (⟨1, D.naut.tw (D.naut.muC i) D.naut.etaTinv, D.R.t⟩ : Part D.naut.CG) ∈ Pa := by
  first | exact @GlobalTheory.MuBlock.mu_block_mem | exact GlobalTheory.MuBlock.mu_block_mem | (intros; apply GlobalTheory.MuBlock.mu_block_mem <;> assumption)
end _root_.GlobalTheory.T
