-- Prove2me | solution 1 for GlobalTheory.UPel.HT.LQ.finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:22:06.838835+00:00
-- url     : https://prove2.me/submissions/bcc72afc-c00e-4c7a-9f72-949e1781071c

import Mathlib
import Definitions.hex_94.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompPowPts
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectMapsComposeCancel
import Definitions.hex_69.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyIso
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_62.hex_1b.Thm_GlobalTheory_UU_SecMod_eq_zero_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {p : ℕ} [Fact p.Prime]
variable {D : Datum p} {N K : ℕ}
variable {R : Type} [CommRing R]
namespace GlobalTheory.UPel.HT
namespace LQ
theorem _root_.solution (hK : 0 < K) : Finite (LQ D K) := by
  have := D.finLa
  have : Module.Finite ℤ (LQ D K) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' (multSub D K)).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  refine Module.finite_of_fg_torsion _ fun x => ?_
  refine ⟨⟨(K : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hK.ne')⟩, ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    show ((K : ℤ)) • (QuotientAddGroup.mk y : LQ D K) = 0
    rw [natCast_zsmul, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact ⟨y, rfl⟩
end LQ
end GlobalTheory.UPel.HT
