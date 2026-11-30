-- Prove2me | solution 1 for GlobalTheory.LKCount.MassChange.coset_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:46:18.947142+00:00
-- url     : https://prove2.me/submissions/0b11f8d5-dc7a-4baf-8793-286ea0cdc4f8

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
import Definitions.hex_a6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreFiniteCard
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassMulVolumeCommensurable
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_FibreEquivalence_fibre_finite_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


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
open GlobalTheory GlobalTheory.LKCount GlobalTheory.LKCount.MassChange
open Formalism.L2.SG.Pf.StabilizerMassQuotient
variable {H : Type} [Group H]
namespace GlobalTheory.LKCount.MassChange
theorem _root_.solution (D C : Subgroup H) (h : D ≤ C) (hDC : D.relIndex C ≠ 0)
    (z : H ⧸ C) : Finite {y : H ⧸ D // Subgroup.quotientMapOfLE h y = z} ∧
      Nat.card {y : H ⧸ D // Subgroup.quotientMapOfLE h y = z} = D.relIndex C := by
  first
  | exact @_root_.GlobalTheory.FibreEquivalence.fibre_finite_card
  | exact _root_.GlobalTheory.FibreEquivalence.fibre_finite_card
  | (apply _root_.GlobalTheory.FibreEquivalence.fibre_finite_card <;> assumption)
  | (intros; apply _root_.GlobalTheory.FibreEquivalence.fibre_finite_card <;> assumption)
  | (intros; apply @_root_.GlobalTheory.FibreEquivalence.fibre_finite_card <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.FibreEquivalence.fibre_finite_card ..)
end GlobalTheory.LKCount.MassChange
