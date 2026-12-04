-- Prove2me | solution 1 for GlobalTheory.GeoLevel.char_finUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:40:33.367508+00:00
-- url     : https://prove2.me/submissions/6f3510df-3b56-4e1b-a856-7f4808eee6db

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Theorems.hex_2d.hex_75.Thm_GlobalTheory_GeoLevel_valued_sub_le
import Theorems.hex_ac.hex_93.Thm_GlobalTheory_GeoLevel_loc_eq_of_tame
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_73.hex_32.Thm_GlobalTheory_CharLocProd_char_eq_prod_locK
import Theorems.hex_de.hex_8c.Thm_GlobalTheory_HostAdeleIso_exists_finiteAdele_equiv
import Theorems.hex_73.hex_df.Thm_GlobalTheory_PlaceIdem_exists_isPlIdem
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_finiteIdele_exists_local_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR.Lev
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7}
namespace GlobalTheory.GeoLevel
theorem _root_.solution {c : (AE D)ˣ →* Circle} {χ : HChar D.host.E} (hc : ChrEq c χ) (ht : ∀ P, χ.TameAt P)
    (Pg : Finset (Pl D.host.E)) (ch : ∀ P : Pl D.host.E, (kP P)ˣ →* ℂˣ) (hres : ∀ P ∈ Pg, IsRes χ P (ch P))
    {x : (AE D)ˣ} (hx : FinUnit x) (X : Formalism.L2.Herm.intAf D.host.F D.host.E) (hX : unswap D X = finPart D (x : AE D))
    (u : ∀ P : Pg, (kP P.1)ˣ) (hu : ∀ P : Pg, (u P : kP P.1) = resS D.host.F P.1 X)
    (hoff : ∀ P ∉ Pg, χ.UnrAt P ∨ resS D.host.F P X = 1) :
    ((c x : Circle) : ℂ) = ∏ P : Pg, ((ch P.1 (u P) : ℂˣ) : ℂ) := by
  classical
  obtain ⟨ι, h1, h2, h3⟩ := GlobalTheory.HostAdeleIso.exists_finiteAdele_equiv D
  obtain ⟨N, hN, hprod⟩ := GlobalTheory.CharLocProd.char_eq_prod_locK D ι h1 h2 (GlobalTheory.PlaceIdem.exists_isPlIdem D ι h1 h2 h3) c χ hc
  have hM : 0 < ∏ P ∈ Pg, Ideal.absNorm P.asIdeal :=
    Finset.prod_pos fun P _ => Nat.pos_of_ne_zero fun h => P.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨S, k, hS, hS'⟩ := GlobalTheory.finiteIdele_exists_local_approx D.host.E _ (Nat.mul_pos hN hM)
    (Units.map ((ι : _ →+* _).comp (finPart D)).toMonoidHom x)
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hv : ∀ P : HeightOneSpectrum (𝓞 D.host.E), Valued.v (ι (finPart D (x : AE D)) P) = 1 := by
    intro P
    have a := (h2 _).1 hx2 P
    have b := (h2 _).1 hx3 P
    have e : ι (finPart D (x : AE D)) * ι (finPart D ((x⁻¹ : (AE D)ˣ) : AE D)) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    have e' : Valued.v (ι (finPart D (x : AE D)) P) * Valued.v (ι (finPart D ((x⁻¹ : (AE D)ˣ) : AE D)) P) = 1 := by
      rw [← map_mul]
      have : ι (finPart D (x : AE D)) P * ι (finPart D ((x⁻¹ : (AE D)ˣ) : AE D)) P = 1 :=
        congrArg (fun z : FiniteAdeleRing (𝓞 D.host.E) D.host.E => z P) e
      rw [this, map_one]
    refine le_antisymm a ?_
    calc (1 : WithZero (Multiplicative ℤ)) = _ := e'.symm
      _ ≤ Valued.v (ι (finPart D (x : AE D)) P) * 1 := mul_le_mul_right b _
      _ = _ := mul_one _
  have hsub : Pg ⊆ S := fun P hP => by
    by_contra h
    refine (hS' P h).2 ?_
    rw [Nat.cast_mul, ← Finset.mul_prod_erase _ _ hP, Nat.cast_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _))
  have key := hprod x hx1 S k (fun P hP => ⟨(hS P hP).1, (hS P hP).2.1.trans (by
      refine mul_le_mul_left ?_ _
      rw [Nat.cast_mul, map_mul]
      refine mul_le_of_le_one_right' ?_
      rw [← map_natCast (algebraMap (𝓞 D.host.E) D.host.E)]
      exact P.valuation_le_one _)⟩)
    (fun P hP => ⟨(hS' P hP).1, fun h => (hS' P hP).2 (by rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ h)⟩)
  have loc : ∀ P ∈ S, IsUnitAt P (atFin P (k P)) ∧ ∀ (a : 𝓞 D.host.E) (k' : D.host.Eˣ), (k' : D.host.E) = a →
      resS D.host.F P X = Ideal.Quotient.mk _ a → χ.locK P k' = χ.locK P (k P) := fun P hP => by
    obtain ⟨a, -, b⟩ := hS P hP
    have a' : Valued.v (ι (finPart D (x : AE D)) P) = P.valuation D.host.E (k P : D.host.E) := a
    have b' : Valued.v (ι (finPart D (x : AE D)) P - algebraMap D.host.E _ (k P : D.host.E)) ≤
        WithZero.exp (-1 : ℤ) * P.valuation D.host.E (k P : D.host.E) := b
    rw [hv P] at a'
    rw [← a', mul_one] at b'
    have hun : IsUnitAt P (atFin P (k P)) := by
      show Valued.v (((k P : D.host.E)) : P.adicCompletion D.host.E) = _
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', ← a']
    refine ⟨hun, fun a k' hk' ha => loc_eq_of_tame (ht P) hun ?_⟩
    have h4 := valued_sub_le ι h1 h2 P X a ha
    rw [hX, ← hk'] at h4
    have h5 := Valuation.map_sub_le _ h4 b'
    rwa [sub_sub_sub_cancel_left] at h5
  rw [key, ← Finset.prod_subset hsub, ← Finset.prod_coe_sort Pg]
  · refine Finset.prod_congr rfl fun P _ => congrArg _ ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u P : kP P.1)
    have h0 : (a : D.host.E) ≠ 0 := fun h => by
      have : a = 0 := RingOfIntegers.coe_injective h
      exact (u P).ne_zero (by rw [← ha, this, map_zero])
    rw [hres P.1 P.2 a (Units.mk0 _ h0) (u P) rfl ha.symm]
    exact ((loc P.1 (hsub P.2)).2 a _ rfl ((hu P).symm.trans ha.symm)).symm
  · intro P hP hP'
    rcases hoff P hP' with h | h
    · exact congrArg Units.val (h _ (loc P hP).1)
    · rw [← (loc P hP).2 1 1 rfl h, map_one, Units.val_one]
end GlobalTheory.GeoLevel
