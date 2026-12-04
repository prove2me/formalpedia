-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KernelOfEmbedding.pvalForm_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:04:41.091721+00:00
-- url     : https://prove2.me/submissions/4d4731cb-5b99-459f-bb20-6270dc9e4364

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_31.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KernelOfEmbedding
import Definitions.hex_2c.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PvalFormExists
import Theorems.hex_2c.hex_de.Thm_Formalism_L2_SG_Pf_KernelOfEmbedding_pair_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KernelOfEmbedding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X} {hF : FinX Y} (W : WittDat X)
  (hI : SIso D.s (sOf hF))
namespace Formalism.L2.SG.Pf.KernelOfEmbedding
theorem _root_.solution (hW : WRowIso D) (hC : AmpCov Y) (hK : PairAmpConst Y) (hN : FibreCountEq hF) :
    ∃ A : AmpDat X, PvalForm W hI A := by
  have H := fun (u u' : D.what₂.Word) (p : D.s.Pair u u') => pair_form W hI hW hC hK hN u u' p
  choose c U hc hv using H
  exact ⟨{ chi := fun {u u'} p => c u u' p
           chi_norm := fun {u u'} p => hc u u' p
           piB := fun {u u'} p => cl (U u u' p)
           piB_unit := fun {u u'} p x => (U u u' p).norm_map x },
    fun {u u'} p => hv u u' p⟩
end Formalism.L2.SG.Pf.KernelOfEmbedding
