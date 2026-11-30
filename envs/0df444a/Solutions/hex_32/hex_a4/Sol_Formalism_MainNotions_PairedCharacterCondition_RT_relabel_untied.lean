-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.relabel_untied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:59.892143+00:00
-- url     : https://prove2.me/submissions/734ad70d-c067-42e6-a0e5-4b0e789c6dab

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
import Theorems.hex_2d.hex_5d.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_hcBody_of
import Theorems.hex_bc.hex_12.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_not_HCBody_relabel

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
open Formalism.IrreducibleCountingLemmas.TYPES
namespace Formalism.MainNotions.PairedCharacterCondition.RT
theorem _root_.solution {g : ℕ} [Fact g.Prime] (h2 : (2 : ZMod g) ≠ 0) (L : LzData g)
    {C : LabelConv (ZMod g)} (O : LabelMap (ZMod g) C) (hL : HCLabelO O) (hM : LabelMulO O)
    (hT : TranspO O) (hD : HCDisjointO O) : IsEmpty (LzTie O (relabel h2 L)) := ⟨fun T => not_HCBody_relabel h2 L (hcBody_of T hL hM hT hD)⟩
end Formalism.MainNotions.PairedCharacterCondition.RT
