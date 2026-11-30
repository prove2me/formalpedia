-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.lab_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:46.182375+00:00
-- url     : https://prove2.me/submissions/bac9c066-ad11-40be-a395-bbc1dc48cfa1

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting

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
theorem _root_.solution {g : ℕ} (L : LzData g) (τ : L.Irr 0) : L.lab τ = 1 := by
  first
  | exact (L.lab_spec τ).1.natDegree_eq_zero_iff_eq_one.1 (L.lab_spec τ).2.1
  | exact Polynomial.eq_one_of_monic_natDegree_zero (L.lab_spec τ).1 (L.lab_spec τ).2.1
end Formalism.MainNotions.PairedCharacterCondition.RT
