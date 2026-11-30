-- Prove2me | solution 1 for GlobalTheory.SumWCompare.tupleChar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:01:08.967359+00:00
-- url     : https://prove2.me/submissions/aa61855c-56d2-4a93-85de-36ea1aa64d41

import Mathlib
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
import Definitions.hex_a0.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodReductionModelReading
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Theorems.hex_bf.hex_10.Thm_GlobalTheory_SumWCompare_compAt_eq
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf)
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.SumWCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}
variable {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb) (pl : LevelCuspCharacters.Sq D.host ≃ ↥(GoodIdempotentBadPlaces.typePl pb))
  (red : ∀ v : LevelCuspCharacters.Sq D.host, kP (pl v).1 ≃+* ZMod (D.host.g v.1))
namespace GlobalTheory.SumWCompare
theorem _root_.solution (s : ∀ u : GoodIdempotentBadPlaces.PlAll pb, LevelCuspCharacters.SSParam (D.host.g u.1) ℂ D.R.r) :
    GoodIdempotentBadPlaces.tupleChar h s =
      LevelCuspCharacters.tupleChar (fun v : LevelCuspCharacters.Sq D.host => s ⟨v.1, plEquiv h pl red v.1 v.2⟩) ∘ groupIso pl red := by
  funext x
  letI := Fintype.ofFinite (GoodIdempotentBadPlaces.PlAll pb)
  letI := Fintype.ofFinite (LevelCuspCharacters.Sq D.host)
  symm
  refine Fintype.prod_equiv (Equiv.sigmaCongrRight (plEquiv h pl red)) _ _ fun v => ?_
  exact congrArg _ (compAt_eq h pl red x v).symm
end GlobalTheory.SumWCompare
