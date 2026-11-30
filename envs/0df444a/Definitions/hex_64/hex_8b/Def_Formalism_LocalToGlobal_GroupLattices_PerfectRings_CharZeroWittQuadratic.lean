-- Prove2me | Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
-- name    : Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:09:13.599929+00:00
-- url     : https://prove2.me/theorems/648bbaff-7e6a-509d-bb06-2cb3bb944186
-- title:
--   Char Zero Witt Quadratic
-- statement:
--   Definitions and structural lemmas for Char Zero Witt Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/CharZeroWittQuadratic.lean

import Definitions.hex_55.hex_25.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_GoodRingWittExtension
import Definitions.hex_4a.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IsLocalRingOfComplete
import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSubPlacesConst
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_8d.hex_13.Thm_Formalism_L2_G_IntCl_complete
import Theorems.hex_9f.hex_26.Thm_Formalism_L2_G_IntCl_frac
import Theorems.hex_23.hex_d1.Thm_Formalism_L2_G_Quad_algebraMap_injective
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_a8.Thm_P2M_Formalism_BasicNotions_Examples__GatR_isAdicComplete_e5d83f2ed8a2
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G
open Formalism.MainNotions.G Formalism.BasicNotions.Examples₂ IsLocalRing IntermediateField
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
instance charZero_witt_quadratic : CharZero (W2 p n) := by
  obtain ⟨q, hq⟩ := CharP.exists (W2 p n)
  rcases CharP.char_is_prime_or_zero (W2 p n) q with h | h
  · exfalso
    have h0 : ((q : ℕ) : W2 p n) = 0 := CharP.cast_eq_zero _ q
    have h1 : ((q : ℕ) : F2 p n) = 0 := by
      have := congrArg (WittVector.constantCoeff (p := p) (R := F2 p n)) h0
      rwa [map_natCast, map_zero] at this
    have h2 : p ∣ q := (CharP.cast_eq_zero_iff (F2 p n) p q).1 h1
    have h3 : p = q := (Nat.prime_dvd_prime_iff_eq hp.out h).1 h2
    exact (WittVector.irreducible p (k := F2 p n)).ne_zero (h3 ▸ h0)
  · subst h
    exact CharP.charP_to_charZero _
instance instCharZeroOO : CharZero (OO p n) := charZero_of_injective_algebraMap (Quad.algebraMap_injective _)
instance instCharZeroKO : CharZero (KO p n) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (OO p n) (KO p n))
theorem completeOO : IsAdicComplete (maximalIdeal (OO p n)) (OO p n) :=
  GatR.isAdicComplete (WittVector.irreducible p) inferInstance
section Fin
variable (L : Type) [Field L] [Algebra (KO p n) L] [FiniteDimensional (KO p n) L] [Algebra (OO p n) L]
  [IsScalarTower (OO p n) (KO p n) L]
abbrev OL : Type := integralClosure (OO p n) L
instance instDvrOL : IsDiscreteValuationRing (OL p n L) := IntCl.isDVR (OO p n) (KO p n) L (completeOO p n)
def extOf : ExtOf (OO p n) (KO p n) (OL p n L) L where
  φ := algebraMap _ _
  φK := algebraMap _ _
  comm := fun x => (IsScalarTower.algebraMap_apply (OO p n) (KO p n) L x).symm
  fin := RingHom.finite_algebraMap.2 (IntCl.finite (OO p n) (KO p n) L)
  frac := IntCl.frac (OO p n) (KO p n) L
  complete := IntCl.complete (OO p n) (KO p n) L (completeOO p n)
end Fin
section NF
abbrev Om : Type := AlgebraicClosure (KO p n)
variable {p n} {LL : Type} [Field LL] [NumberField LL] (τ : LL →+* Om p n)
def Lt : IntermediateField (KO p n) (Om p n) := adjoin (KO p n) (Set.range τ)
theorem range_le_simple (θ : LL) (hθ : ℚ⟮θ⟯ = ⊤) (x : LL) : τ x ∈ (KO p n)⟮τ θ⟯ := by

  let T : Subfield LL := ((KO p n)⟮τ θ⟯).toSubfield.comap τ
  have hQ : ∀ q : ℚ, algebraMap ℚ LL q ∈ T := fun q => by
    simp [T, Subfield.mem_comap, eq_ratCast, map_ratCast, SubfieldClass.ratCast_mem]
  have key : ℚ⟮θ⟯ ≤ T.toIntermediateField hQ := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self _ _
  have hx : x ∈ ℚ⟮θ⟯ := by rw [hθ]; exact IntermediateField.mem_top
  exact key hx
instance instFinLt : FiniteDimensional (KO p n) (Lt τ) := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ LL
  have hle : Lt τ ≤ (KO p n)⟮τ θ⟯ := by
    unfold Lt
    rw [adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact range_le_simple τ θ hθ x
  have : FiniteDimensional (KO p n) (KO p n)⟮τ θ⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  exact FiniteDimensional.of_injective (inclusion hle).toLinearMap (inclusion_injective hle)
def embL : LL →+* Lt τ := τ.codRestrict (Lt τ) (fun x => subset_adjoin _ _ ⟨x, rfl⟩)
abbrev Ot : Type := OL p n (Lt τ)
def extOt : ExtOf (OO p n) (KO p n) (Ot τ) (Lt τ) := extOf p n (Lt τ)
end NF
section Place
open NumberField IsDedekindDomain
variable {p n} {LL : Type} [Field LL] [NumberField LL] (τ : LL →+* Om p n)
theorem embL_integral (x : 𝓞 LL) :
    ((embL τ).comp (algebraMap (𝓞 LL) LL)) x ∈ integralClosure (OO p n) (Lt τ) := by
  rw [mem_integralClosure_iff]
  have h : IsIntegral ℤ (algebraMap (𝓞 LL) LL x) := RingOfIntegers.isIntegral_coe x
  exact (h.map (((embL τ).comp (RingHom.id LL)).toIntAlgHom)).tower_top
def embO : 𝓞 LL →+* Ot τ :=
  ((embL τ).comp (algebraMap (𝓞 LL) LL)).codRestrict (integralClosure (OO p n) (Lt τ)) (embL_integral τ)
def placeIdeal : Ideal (𝓞 LL) := (maximalIdeal (Ot τ)).comap (embO τ)
instance : (placeIdeal τ).IsPrime := Ideal.comap_isPrime _ _
theorem wU_mem_max : wU p n ∈ maximalIdeal (OO p n) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu

  have h0 : IsUnit (Quad.toRes (p : W2 p n) (wU p n)) := hu.map _
  rw [Quad.toRes_apply] at h0
  have hre : (wU p n).re = 0 := rfl
  rw [hre, map_zero, isUnit_zero_iff] at h0
  have h1 : (1 : W2 p n) ∈ Ideal.span {(p : W2 p n)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
    exact h0.symm
  rw [Ideal.mem_span_singleton] at h1
  have hpu : IsUnit (p : W2 p n) := isUnit_of_dvd_one h1
  have h2 : IsUnit ((p : W2 p n).coeff 0) := hpu.map (WittVector.constantCoeff (p := p) (R := F2 p n))
  rw [WittVector.coeff_p_zero] at h2
  exact not_isUnit_zero h2
theorem under_max (L : Type) [Field L] [Algebra (KO p n) L] [FiniteDimensional (KO p n) L] [Algebra (OO p n) L]
    [IsScalarTower (OO p n) (KO p n) L] :
    (maximalIdeal (OL p n L)).comap (algebraMap (OO p n) (OL p n L)) = maximalIdeal (OO p n) :=
  IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (maximalIdeal _))
theorem p_mem_max (L : Type) [Field L] [Algebra (KO p n) L] [FiniteDimensional (KO p n) L] [Algebra (OO p n) L]
    [IsScalarTower (OO p n) (KO p n) L] : (p : OL p n L) ∈ maximalIdeal (OL p n L) := by
  have hw2 : wU p n * wU p n = (p : OO p n) := by
    ext <;> simp [wU]
  have h1 : (p : OO p n) ∈ maximalIdeal (OO p n) := hw2 ▸ Ideal.mul_mem_left _ _ wU_mem_max
  rw [← under_max L, Ideal.mem_comap, map_natCast] at h1
  exact h1
theorem p_mem_placeIdeal : (p : 𝓞 LL) ∈ placeIdeal τ := by
  show embO τ (p : 𝓞 LL) ∈ maximalIdeal (Ot τ)
  rw [map_natCast]
  exact p_mem_max (Lt τ)
def placeOf : HeightOneSpectrum (𝓞 LL) where
  asIdeal := placeIdeal τ
  isPrime := inferInstance
  ne_bot := by
    intro h
    have := p_mem_placeIdeal τ
    rw [h, Ideal.mem_bot] at this
    exact hp.out.ne_zero (by exact_mod_cast this)
end Place
end Formalism.L2.G


