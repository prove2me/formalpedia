-- Prove2me | Definitions.hex_a5.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdRootsOfMonic
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdRootsOfMonic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:26:42.779674+00:00
-- url     : https://prove2.me/theorems/a54e5c33-ded2-5f9a-88c7-630679009a6f
-- title:
--   Prod Roots Of Monic
-- statement:
--   Definitions and structural lemmas for Prod Roots Of Monic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ProdRootsOfMonic.lean

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
namespace GlobalTheory.RowTie
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
def WDOfTie (T : WDTie N A) : Prop :=
  ∀ (i : N.Loc) (a : ℕ) (r : G H.E N.Om →* GL (Fin a) (Qbar (N.l i))) (w : PlE H)
    (hl : ((N.l i : ℕ) : 𝓞 H.E) ∉ w.asIdeal),
    Continuous (fun g => ((r g : GL (Fin a) (Qbar (N.l i))) :
      Matrix (Fin a) (Fin a) (Qbar (N.l i)))) →
    T.e w (A.wdOf i r w) = wdOf (N.plOm.2 w) hl (A.iotaQC i) r
end GlobalTheory.RowTie


