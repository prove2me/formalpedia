-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.exists_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:11:59.749695+00:00
-- url     : https://prove2.me/submissions/20af3691-59c0-41c1-8315-a6c5dbc7739d

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_68.hex_a9.Thm_Formalism_MainNotions_EmbeddingTypes_mem_stdG_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
open Formalism.MainNotions.TruncatedSeriesCountingIdentities (Decl CoefExt locC)
variable {D : D7}
variable {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)}
  {hw : w ∈ placesOver D.host.E (D.nd.l i)}
variable (C : CoefExt D i w hw)
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) :
    ∃ L2 : Lattice (O := ↥(OL C.LL)) (matRep (locC C M)), IsStd C L2 := by
  have hM : mapM (algebraMap ↥(OL C.LL) ↥C.LL.1)
      (mapM (incO C) (Br.locO (D.nbr i w hw) (M.comp (decS D.nd w)))) = locC C M := by
    ext g a b
    rfl
  rw [← hM]
  exact ⟨stdLatG Subtype.val_injective _, fun v => mem_stdG_iff _ v⟩
end Formalism.MainNotions.EmbeddingTypes
