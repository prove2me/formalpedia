-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.admDZ_of_tied_labels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:59:50.47865+00:00
-- url     : https://prove2.me/submissions/11dbc17f-4243-4a28-bf40-9d467a777603

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Theorems.hex_e2.hex_87.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_ktyTie_of_spec
import Theorems.hex_5b.hex_f7.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_idem_mul_eSer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Polynomial CategoryTheory Formalism.MainNotions.PairedCharacterCondition
variable {D : D7}
namespace Formalism.MainNotions.PairedCharacterCondition.RT
theorem _root_.solution (P : Pend D) (hT : LzCompatibility P) (h : AdmDepthZeroTypes (D := D)) :
    admDZ P := by
  intro i k v PI τ hτ hsq hav
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  obtain ⟨C, O, ⟨T⟩⟩ := hT k
  have e := T.idem_eq τ
  have hz : Formalism.IrreducibleCountingLemmas.TYPES.zIdem (T.rep τ) * D.ntypes.eSer k ((P.lz k).lab τ) =
      Formalism.IrreducibleCountingLemmas.TYPES.zIdem (T.rep τ) := by
    have := idem_mul_eSer P k τ
    rwa [e] at this
  have ho : Occurs i PI k v (Formalism.IrreducibleCountingLemmas.TYPES.zIdem (T.rep τ)) := by
    have := ktyTie_of_spec P i PI k v τ hτ
    rwa [e] at this
  exact h i k v PI (T.rep τ) ((P.lz k).lab τ) (T.rep_simple τ) hz ho hsq hav
end Formalism.MainNotions.PairedCharacterCondition.RT
