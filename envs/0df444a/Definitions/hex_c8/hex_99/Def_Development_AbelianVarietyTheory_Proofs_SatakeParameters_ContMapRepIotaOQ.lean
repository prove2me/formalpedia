-- Prove2me | Definitions.hex_c8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContMapRepIotaOQ
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContMapRepIotaOQ
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:11:41.52659+00:00
-- url     : https://prove2.me/theorems/c899ab37-96ee-5ee9-a3d2-e8bd9d5968bd
-- title:
--   Cont Map Rep Iota OQ
-- statement:
--   Definitions and structural lemmas for Cont Map Rep Iota OQ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContMapRepIotaOQ.lean

import Mathlib
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_c5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIotaOQOfDataStatement
import Definitions.hex_28.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInducedStatement
import Definitions.hex_db.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatchesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory.Pst GlobalTheory.WeilDeligne
namespace GlobalTheory.LocalInv
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
def PstTie (T : GlobalTheory.RowTie.WDTie N A) : Prop :=
  ∃ (P : ∀ i, LocPrime (N.l i)) (AI : ∀ i, LocAinf (N.l i) (P i)) (_ : ∀ i, Nonempty (LocTied (N.l i) (P i) (AI i)))
    (LL : ∀ i, FinExt (N.l i))
    (br : ∀ i (w : PlE H), w ∈ placesOver H.E (N.l i) →
      LocBridge (N.l i) H.E N.Om (Dec (F := H.E) (N.plOm.1 w)) ↥(OL (LL i)))
    (hj : ∀ i w hw, Induces (br i w hw)),
    ∀ (i : N.Loc) {a : ℕ} (r : G H.E N.Om →* GL (Fin a) (Qbar (N.l i))) (w : PlE H)
      (hw : w ∈ placesOver H.E (N.l i)),
      Continuous (fun g => ((r g : GL (Fin a) (Qbar (N.l i))) : Matrix (Fin a) (Fin a) (Qbar (N.l i)))) →
      A.IsdRW i r w →
      IsdRAt (P i) (br i w hw) (resDec N.plOm.1 r w) ∧
        T.e w (A.wdOf i r w) = wdAt (P i) (A.iotaQC i) (br i w hw) (N.plOm.2 w) (hj i w hw) (resDec N.plOm.1 r w)
end GlobalTheory.LocalInv


