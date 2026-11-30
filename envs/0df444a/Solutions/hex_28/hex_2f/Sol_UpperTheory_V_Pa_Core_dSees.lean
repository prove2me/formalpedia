-- Prove2me | solution 1 for UpperTheory.V.Pa.Core.dSees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:28:36.18791+00:00
-- url     : https://prove2.me/submissions/6d6215b0-8be8-4e05-bd7a-7e0a7090a6e4

import Definitions.hex_cc.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_SpecializationMapCompUniversalSection
import Definitions.hex_2d.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ExistsOpenNormalSubgroupKillsOfGroupDetLawIsCont
import Definitions.hex_dd.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DkerOfKills
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_c0.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AnnihilatorBaseChange_LamEqOfKer
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_07.hex_72.Thm_UpperTheory_V_CA_d_gmap
import Theorems.hex_ec.hex_83.Thm_UpperTheory_V_CA_d_ker
import Theorems.hex_14.hex_d0.Thm_UpperTheory_V_CA_d_toDet
import Theorems.hex_a4.hex_74.Thm_UpperTheory_V_CA_exists_openNormalSubgroup_kills_of_groupDetLaw_isCont
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct
private theorem lam_eq_of_ker {n : ℕ} {A E : Type} [CommRing A] [Ring E] [Algebra A E] (D : Det n A E)
    {x y : E} (h : x - y ∈ D.ker) (i : ℕ) : D.lam i x = D.lam i y := by
  have hchi : D.chi x = D.chi y := by
    have h2 := ((UpperTheory.V.CA.d_ker D (x - y)).2.1.1 h) (Polynomial A) (-1)
      (Polynomial.X ⊗ₜ[A] (1 : E) - 1 ⊗ₜ[A] y)
    unfold Det.chi
    rw [← h2]
    congr 1
    rw [TensorProduct.neg_tmul, TensorProduct.tmul_sub]
    abel
  unfold Det.lam
  rw [hchi]
private theorem sub_mem_ker {n : ℕ} {A G : Type} [CommRing A] [Group G] (D : GDet n A G) (V : Subgroup G)
    [V.Normal] (hV : ∀ h ∈ V, D.Kills (MonoidAlgebra.single h 1 - 1)) (x : MonoidAlgebra A G) :
    x - MonoidAlgebra.mapDomain (fun q : G ⧸ V => q.out)
      (MonoidAlgebra.mapDomainRingHom A (QuotientGroup.mk' V) x) ∈ D.toDet.ker := by
  have hker : ∀ h ∈ V, MonoidAlgebra.single h (1 : A) - 1 ∈ D.toDet.ker := fun h hh =>
    (UpperTheory.V.CA.d_ker D.toDet _).1.2 ((UpperTheory.V.CA.d_toDet D _).2.2.2.2 (hV h hh))
  rw [MonoidAlgebra.mapDomainRingHom_apply]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add]
    have := D.toDet.ker.add_mem ha hb
    convert this using 1
    abel
  | single g r =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single]
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul V g
    have hv' : (QuotientGroup.mk' V g).out = g * v := hv
    rw [hv']
    have heq : MonoidAlgebra.single g r - MonoidAlgebra.single (g * (v : G)) r
        = -(MonoidAlgebra.single g r * (MonoidAlgebra.single (v : G) (1 : A) - 1)) := by
      rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_one]
      abel
    rw [heq]
    exact D.toDet.ker.neg_mem (D.toDet.ker.mul_mem_left _ _ (hker _ v.2))
end

set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Core
open scoped TensorProduct
namespace UpperTheory.V.Pa.Core
theorem _root_.solution :
    ∀ (n : ℕ) (R G : Type) [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (D : GDet n R G) (I : Ideal R), D.IsCont I → ∀ N : ℕ, ∃ V : OpenNormalSubgroup G, Sees D V.toSubgroup (I ^ N) := by
  intro n R G _ _ _ _ _ _ D I hD N
  obtain ⟨V, hV⟩ := UpperTheory.V.CA.exists_openNormalSubgroup_kills_of_groupDetLaw_isCont D I hD N
  refine ⟨V, ?_⟩
  intro i x y hxy
  set f := Ideal.Quotient.mk (I ^ N)
  set D' := D.map f
  have hcomm : ∀ z : MonoidAlgebra R G,
      MonoidAlgebra.mapDomainRingHom (R ⧸ I ^ N) (QuotientGroup.mk' V.toSubgroup)
          (MonoidAlgebra.mapRingHom G f z) =
        MonoidAlgebra.mapRingHom (G ⧸ V.toSubgroup) f
          (MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' V.toSubgroup) z) := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g r => simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  have key : ∀ z : MonoidAlgebra R G, D'.lam i (MonoidAlgebra.mapRingHom G f z) =
      D'.lam i (MonoidAlgebra.mapDomain (fun q : G ⧸ V.toSubgroup => q.out)
        (MonoidAlgebra.mapDomainRingHom (R ⧸ I ^ N) (QuotientGroup.mk' V.toSubgroup)
          (MonoidAlgebra.mapRingHom G f z))) := by
    intro z
    rw [← (UpperTheory.V.CA.d_toDet D' _).2.1 i, ← (UpperTheory.V.CA.d_toDet D' _).2.1 i]
    exact lam_eq_of_ker D'.toDet (sub_mem_ker D' V.toSubgroup hV _) i
  have h1 := key x
  have h2 := key y
  rw [hcomm x, hxy, ← hcomm y, ← h2] at h1
  rw [((UpperTheory.V.CA.d_gmap D).2.2.1 f x).2 i, ((UpperTheory.V.CA.d_gmap D).2.2.1 f y).2 i] at h1
  exact Ideal.Quotient.eq.1 h1
end UpperTheory.V.Pa.Core
