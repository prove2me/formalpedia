-- Prove2me | solution 1 for GlobalTheory.SymLevelDatum.entB_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:39:44.825325+00:00
-- url     : https://prove2.me/submissions/01c49311-a46d-4f53-a83b-74d40f8e4164

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
omit [NumberField E] [StarRing E]
theorem solution {N' N : ℕ} (k c' n' c n : ℕ) (ex' ex : ℕ → ℕ) (x z : HomE E N' N) (u : E) (p p' : ℕ) :
    entB q k c' n' c n ex' ex (x + u • z) p p' =
      entB q k c' n' c n ex' ex x p p' + u * entB q k c' n' c n ex' ex z p p' := by
  unfold entB atN
  split_ifs
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp
