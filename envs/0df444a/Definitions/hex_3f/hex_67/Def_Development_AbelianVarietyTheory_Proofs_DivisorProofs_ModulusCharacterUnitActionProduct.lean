-- Prove2me | Definitions.hex_3f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterUnitActionProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusCharacterUnitActionProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:08:28.465423+00:00
-- url     : https://prove2.me/theorems/3f677e1a-fb35-5c8c-8d09-d812e1061841
-- title:
--   Modulus Character Unit Action Product
-- statement:
--   Definitions and structural lemmas for Modulus Character Unit Action Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModulusCharacterUnitActionProduct.lean

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwist
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZeroStatement
import Definitions.hex_44.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicPropertiesStatement
import Definitions.hex_7f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyOneCechCocycleOfPullbackZeroStatement
import Definitions.hex_da.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainCoboundaryOfClassZeroStatement
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYonedaStatement
import Definitions.hex_e4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroLaurentSurjectiveStatement
import Theorems.hex_26.hex_45.Thm_GlobalTheory_EtC_FreeHom_ext
import Theorems.hex_3d.hex_97.Thm_GlobalTheory_EtC_GmPhiNat_laurentMap_C
import Theorems.hex_0d.hex_03.Thm_GlobalTheory_EtC_GmPhiNat_laurentMap_T
import Theorems.hex_2f.hex_9e.Thm_GlobalTheory_EtC_GmStep_laurentMap_T
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Simplicial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.EtC.KerLaurent
theorem laurent_ext {R S : Type} [CommRing R] [CommRing S] {φ ψ : LaurentPolynomial R →+* S}
    (hC : ∀ a, φ (LaurentPolynomial.C a) = ψ (LaurentPolynomial.C a))
    (hT : φ (LaurentPolynomial.T 1) = ψ (LaurentPolynomial.T 1)) : φ = ψ := by
  have h1 : LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1) = (1 : LaurentPolynomial R) := by
    rw [← LaurentPolynomial.T_add]; simp
  have hTm : φ (LaurentPolynomial.T (-1)) = ψ (LaurentPolynomial.T (-1)) := by
    have a := congrArg φ h1
    have b := congrArg ψ h1
    rw [map_mul, map_one] at a b
    rw [hT] at a
    calc φ (LaurentPolynomial.T (-1)) = φ (LaurentPolynomial.T (-1)) * (ψ (LaurentPolynomial.T 1) * ψ (LaurentPolynomial.T (-1))) := by
          rw [b, mul_one]
      _ = (ψ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1))) * ψ (LaurentPolynomial.T (-1)) := by ring
      _ = ψ (LaurentPolynomial.T (-1)) := by rw [a, one_mul]
  have hTn : ∀ n : ℤ, φ (LaurentPolynomial.T n) = ψ (LaurentPolynomial.T n) := by
    intro n
    induction n using Int.induction_on with
    | zero => rw [LaurentPolynomial.T_zero, map_one, map_one]
    | succ k ih => rw [LaurentPolynomial.T_add, map_mul, map_mul, ih, hT]
    | pred k ih => rw [sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, map_mul, ih, hTm]
  refine RingHom.ext fun p => ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | C_mul_T n a => rw [map_mul, map_mul, hC, hTn]
def ev1 (R : Type) [CommRing R] : LaurentPolynomial R →+* R := LaurentPolynomial.eval₂ (RingHom.id R) 1
def flat (R : Type) [CommRing R] : LaurentPolynomial R →+* LaurentPolynomial R :=
  (LaurentPolynomial.C : R →+* LaurentPolynomial R).comp (ev1 R)
theorem laurentPolynomialEvalAtOne_C (R : Type) [CommRing R] (a : R) : ev1 R (LaurentPolynomial.C a) = a := by
  simp [ev1, LaurentPolynomial.eval₂_C]
theorem eval_one_T (R : Type) [CommRing R] (n : ℤ) : ev1 R (LaurentPolynomial.T n) = 1 := by
  simp [ev1, LaurentPolynomial.eval₂_T]
theorem laurentPolynomialEvalAtOne_comp_mapRingHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (ev1 S).comp (laurentMap f) = f.comp (ev1 R) := by
  refine laurent_ext (fun a => ?_) ?_
  · have h := RingHom.congr_fun (GmPhiNat.laurentMap_C f) a
    simp only [RingHom.comp_apply] at h ⊢
    rw [h, laurentPolynomialEvalAtOne_C, laurentPolynomialEvalAtOne_C]
  · simp only [RingHom.comp_apply]
    rw [GmPhiNat.laurentMap_T, eval_one_T, eval_one_T, map_one]
variable (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A']
abbrev fB : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom (algebraMap A A'))
abbrev fT : Spec (CommRingCat.of (LaurentPolynomial A')) ⟶ Spec (CommRingCat.of (LaurentPolynomial A)) :=
  Spec.map (CommRingCat.ofHom (laurentMap (algebraMap A A')))
def constArr : Arrow.mk (yoneda.map (fT A A')) ⟶ Arrow.mk (yoneda.map (fB A A')) :=
  Arrow.homMk (yoneda.map (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : A' →+* LaurentPolynomial A'))))
    (yoneda.map (Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : A →+* LaurentPolynomial A)))) (by
      simp only [Arrow.mk_hom, ← Functor.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [GmPhiNat.laurentMap_C])
def oneArr : Arrow.mk (yoneda.map (fB A A')) ⟶ Arrow.mk (yoneda.map (fT A A')) :=
  Arrow.homMk (yoneda.map (Spec.map (CommRingCat.ofHom (ev1 A')))) (yoneda.map (Spec.map (CommRingCat.ofHom (ev1 A)))) (by
      simp only [Arrow.mk_hom, ← Functor.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [laurentPolynomialEvalAtOne_comp_mapRingHom])
def cP : cech (fT A A') ⟶ cech (fB A A') := Arrow.mapCechNerve (constArr A A')
def cS : cech (fB A A') ⟶ cech (fT A A') := Arrow.mapCechNerve (oneArr A A')
abbrev inc : Fin (1 + 1) → (A' →+* A' ⊗[A] A') :=
  ![Algebra.TensorProduct.includeLeftRingHom, (Algebra.TensorProduct.includeRight : A' →ₐ[A] A' ⊗[A] A').toRingHom]
end GlobalTheory.EtC.KerLaurent
namespace GlobalTheory.EtC.KerLaurent
variable (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A']
end GlobalTheory.EtC.KerLaurent


