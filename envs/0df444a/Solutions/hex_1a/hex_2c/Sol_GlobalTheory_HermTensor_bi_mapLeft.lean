-- Prove2me | solution 1 for GlobalTheory.HermTensor.bi_mapLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:51:36.907808+00:00
-- url     : https://prove2.me/submissions/1670aded-45b3-4b02-be8a-c6dd88fb1b77

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Theorems.hex_83.hex_75.Thm_GlobalTheory_HermTensor_bi_mul_left
import Theorems.hex_c7.hex_22.Thm_GlobalTheory_HermTensor_bi_mul_right
import Theorems.hex_42.hex_65.Thm_GlobalTheory_HermTensor_bi_tmul
import Theorems.hex_fd.hex_25.Thm_GlobalTheory_HermTensor_biadd_ext
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Serre GlobalTheory.CechPic GlobalTheory.HermTensorLB GlobalTheory.HomComb
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HermTensor
variable {S : Scheme.{0}} {G A T T' : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
variable {O : Type} [CommRing O] [StarRing O] {M : Type} [AddCommGroup M] [Module O M]
  {a : OAct O G} {b : OAct O A} (t : IsTensor A b G a M) (P : Summand O M) (h : HermForm O M)
variable {L : LB G.left} (hL : L.IsLB) (hΘ : ∃ s : LB.Gen (Theta G L), s.IsGen) (hadj : IsAdj a L)
include hΘ hadj
namespace GlobalTheory.HermTensor
theorem _root_.solution {A' : Over S} [GrpObj A'] [IsCommMonObj A'] {b' : OAct O A'} {M' : Type} [AddCommGroup M']
    [Module O M'] (t' : IsTensor A' b' G a M') (P' : Summand O M') (h' : HermForm O M') (f : M' →ₗ[O] M)
    (hf : h'.IsIsometry h f) (x z : T ⟶ A') :
    bi t' P' h' (cls L hL) x z = bi t P h (cls L hL) (x ≫ t'.mapLeft t f) (z ≫ t'.mapLeft t f) :=
  biadd_ext t' _ (fun x z => bi t P h (cls L hL) (x ≫ t'.mapLeft t f) (z ≫ t'.mapLeft t f))
    (bi_mul_left t' P' h' hL hΘ) (bi_mul_right t' P' h' hL hΘ)
    (fun x y z => by rw [MonObj.mul_comp, bi_mul_left t P h hL hΘ])
    (fun x y z => by rw [MonObj.mul_comp, bi_mul_right t P h hL hΘ])
    (fun m n x z => by
      rw [Category.assoc, Category.assoc, IsTensor.tmul_mapLeft, IsTensor.tmul_mapLeft, bi_tmul t P h hL hΘ hadj,
        bi_tmul t' P' h' hL hΘ hadj, hf]) x z
end GlobalTheory.HermTensor
