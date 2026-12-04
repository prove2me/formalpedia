-- Prove2me | solution 1 for GlobalTheory.PendOf.Model.tameLP_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:29:40.900487+00:00
-- url     : https://prove2.me/submissions/4cdf99dd-fd16-4f3a-adf0-207fa1745658

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a4.hex_60.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOpenSubgroup
import Theorems.hex_a7.hex_3f.Thm_GlobalTheory_WeilDeligne_WD_tame_iff_inePol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.Model
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module GlobalTheory.WeilDeligne Formalism.CyclotomicNorms
variable {D : D7} (T : GlobalTheory.RowTie.WDTie D.nd D.naut)
namespace GlobalTheory.PendOf.Model
theorem _root_.solution {w : PlE D.host} (L : D.naut.LP w) : TameLP D L ↔ (T.e w L).tame := by
  rw [WD.tame_iff_inePol, T.dim]
  exact ⟨fun h σ hσ => by rw [← T.inePol w L σ (Wild_le_Ine hσ)]; exact h σ (Wild_le_Ine hσ) hσ,
    fun h σ hσ hσ' => by rw [T.inePol w L σ hσ]; exact h σ hσ'⟩
end GlobalTheory.PendOf.Model
