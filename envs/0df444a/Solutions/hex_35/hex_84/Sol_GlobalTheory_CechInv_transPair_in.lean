-- Prove2me | solution 1 for GlobalTheory.CechInv.transPair_in
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:14:59.135814+00:00
-- url     : https://prove2.me/submissions/427411d3-cd09-40c1-9a70-63ad54c4031f

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobou
import Theorems.hex_44.hex_33.Thm_GlobalTheory_CechInv_transPair_mul
import Theorems.hex_b1.hex_32.Thm_GlobalTheory_CechInv_transPair_fst
import Theorems.hex_15.hex_9c.Thm_GlobalTheory_CechInv_transPair_snd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechInv
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A] {J : Type}
namespace GlobalTheory.CechInv
theorem _root_.solution (V : J → A.left.Opens) (P : GPt A) {v : epsR K ⟶ A} (hv : IsTangent v) {a c : J}
    (ha : P.In (V a)) (hc : ⊤ ≤ v.left ⁻¹ᵁ V c) : ⊤ ≤ transPair P v ⁻¹ᵁ pairOpen V (a, a, c) := by
  intro p _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := (ha.tr hv) (Set.mem_univ p)
    change p ∈ (P.trx v) ⁻¹ᵁ V a at this
    rw [← transPair_mul] at this
    exact this
  · have := ha (Set.mem_univ ((spMap (algebraMap P.B (DualNumber P.B))).base p))
    change p ∈ (transPair P v ≫ (fst A A).left) ⁻¹ᵁ V a
    rw [transPair_fst]
    exact this
  · change p ∈ (transPair P v ≫ (snd A A).left) ⁻¹ᵁ V c
    rw [transPair_snd]
    exact hc (Set.mem_univ _)
end GlobalTheory.CechInv
