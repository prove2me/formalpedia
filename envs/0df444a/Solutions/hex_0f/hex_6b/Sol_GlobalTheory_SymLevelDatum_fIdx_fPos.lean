-- Prove2me | solution 1 for GlobalTheory.SymLevelDatum.fIdx_fPos
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:47:03.691522+00:00
-- url     : https://prove2.me/submissions/b2114010-6714-4e80-89e4-86646bceff5c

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
theorem solution {k c n l : ℕ} (hk : k ≤ n) (hl : l < n + c) : fPos k c n l < n + c ∧ fIdx k c n (fPos k c n l) = l := by
  unfold fIdx fPos
  split_ifs <;> omega
