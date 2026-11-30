-- Prove2me | solution 1 for GlobalTheory.StrictHensel.sections_of_henselian_sepClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:56:39.492562+00:00
-- url     : https://prove2.me/submissions/5398ef62-f958-4320-9436-78c21fbf3afb

import Mathlib
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselianStatement
import Definitions.hex_27.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictlyHenselianIff
import Theorems.hex_5f.hex_03.Thm_GlobalTheory_T_bijective_residue_comp_etale_henselian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.StrictHensel
namespace GlobalTheory.StrictHensel
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)]
    (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] (q : Ideal A) [q.IsPrime]
    (hq : q.comap (algebraMap R A) = maximalIdeal R) :
    ∃ s : A →ₐ[R] R, (maximalIdeal R).comap s.toRingHom = q := by
  let S := Localization.AtPrime q
  haveI : IsLocalHom (algebraMap R S) := ⟨fun r hr => by
    rw [IsScalarTower.algebraMap_apply R A S, IsLocalization.AtPrime.isUnit_to_map_iff S q] at hr
    exact (notMem_maximalIdeal).mp fun h => hr (by
      have : r ∈ q.comap (algebraMap R A) := hq ▸ h
      exact this)⟩
  haveI : Algebra.FormallyUnramified R S := Algebra.FormallyUnramified.comp R A S
  haveI : Algebra.EssFiniteType R S := Algebra.EssFiniteType.comp R A S
  have hsurj := IsSepClosed.algebraMap_surjective (ResidueField R) (ResidueField S)
  let e : ResidueField R ≃ₐ[ResidueField R] ResidueField S :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) ⟨fun a b h => (algebraMap (ResidueField R) (ResidueField S)).injective h, hsurj⟩
  let φ : A →ₐ[R] ResidueField R := ((e.symm.restrictScalars R).toAlgHom).comp
    ((IsScalarTower.toAlgHom R S (ResidueField S)).comp (IsScalarTower.toAlgHom R A S))
  obtain ⟨s, hs⟩ := (GlobalTheory.T.bijective_residue_comp_etale_henselian R A R).2 φ
  refine ⟨s, ?_⟩
  ext x
  have hx := congrArg (fun ψ : A →ₐ[R] ResidueField R => ψ x) hs
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at hx
  rw [Ideal.mem_comap, ← residue_eq_zero_iff, ← ResidueField.algebraMap_eq]
  change algebraMap R (ResidueField R) (s x) = 0 ↔ x ∈ q
  rw [hx]
  simp only [φ, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe,
    IsScalarTower.coe_toAlgHom', ResidueField.algebraMap_eq]
  change e.symm (residue S (algebraMap A S x)) = 0 ↔ x ∈ q
  rw [map_eq_zero_iff _ e.symm.injective, residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff S q]
end GlobalTheory.StrictHensel
