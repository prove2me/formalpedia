-- Prove2me | Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:29:02.141238+00:00
-- url     : https://prove2.me/theorems/a58d682d-699a-4ad7-bdcd-317475fd2273
-- title:
--   Exists Parameter Conditions
-- statement:
--   Definitions and structural lemmas for Exists Parameter Conditions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExistsParameterConditions.lean

import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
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
namespace Formalism.L2.Pj
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem g_mod (D : D7) (k : Fin 2) : D.host.g k % 4 = 1 ∧ D.host.g k % D.host.d = 1 := by
  have hc := D.ntypes.g_cond k
  have hd : D.host.d % 16 = 7 := D.host.hyp.2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [← Nat.mod_mod_of_dvd (D.host.g k)
      (show 4 ∣ D.host.QS * D.host.q * D.host.d from
        ((show 4 ∣ 2 ^ (D.R.e + 2) from ⟨2 ^ D.R.e, by ring⟩).trans D.host.tower_dvd).mul_right _ |>.mul_right _), hc]
  · rw [← Nat.mod_mod_of_dvd (D.host.g k)
      (show D.host.d ∣ D.host.QS * D.host.q * D.host.d from Dvd.intro_left _ rfl), hc]
    exact Nat.mod_eq_of_lt (by omega)
theorem g_ne_two (D : D7) (k : Fin 2) : D.host.g k ≠ 2 := by
  intro h
  have h4 := (g_mod D k).1
  rw [h] at h4
  norm_num at h4
theorem g_jacobi (D : D7) (k : Fin 2) : jacobiSym (-(D.host.d : ℤ)) (D.host.g k) = 1 := by
  obtain ⟨h4, hd1⟩ := g_mod D k
  have hd : D.host.d % 16 = 7 := D.host.hyp.2.2.2.1
  have hgo : Odd (D.host.g k) := Nat.odd_iff.mpr (by omega)
  have hdo : Odd D.host.d := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ hgo, ZMod.χ₄_nat_one_mod_four h4, one_mul,
    jacobiSym.quadratic_reciprocity_one_mod_four' hdo h4, jacobiSym.mod_left]
  have h1 : ((D.host.g k : ℤ) % (D.host.d : ℤ)) = 1 := by
    rw [← Int.natCast_mod, hd1]
    rfl
  rw [h1, jacobiSym.one_left]
def SplitPDelta (D : D7) : Prop :=
  jacobiSym (-(D.host.d : ℤ)) D.host.pde = 1 ∧ jacobiSym (-(D.host.d : ℤ)) D.host.pde' = 1
theorem splitG (D : D7) : ∀ p ∈ [D.host.g 0, D.host.g 1], SplitOK D p := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨D.host.g_prime 0, g_ne_two D 0, g_jacobi D 0⟩
  · exact ⟨D.host.g_prime 1, g_ne_two D 1, g_jacobi D 1⟩
def levelG (D : D7) {hU} : Level (hostOf D hU) :=
  levelOfPs D [D.host.g 0, D.host.g 1] (fun p hp => ⟨(splitG D p hp).1, (splitG D p hp).2.1⟩) (by simp)
    (MbProd_of D _ (splitG D)) (MbCop_of D _ (splitG D))
theorem levelG_M (D : D7) (hU) :
    (levelG D (hU := hU)).M = D.host.g 0 * D.host.g 1 ∧ (levelG D (hU := hU)).A = 1 := by
  constructor <;> simp [levelG, levelOfPs]
def FO (D : D7) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range D.what₂.phiO)
theorem phiO_mem_FO (D : D7) (y : D.what₂.O) : D.what₂.phiO y ∈ FO D :=
  IntermediateField.subset_adjoin ℚ _ ⟨y, rfl⟩
theorem FO_le (D : D7) : FO D ≤ (D.what₂.embLL.toRatAlgHom).fieldRange := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨y, rfl⟩
  exact AlgHom.mem_fieldRange.mpr ⟨D.what₂.OtoLL y, rfl⟩
instance FO_fin (D : D7) : FiniteDimensional ℚ (FO D) := by
  have : FiniteDimensional ℚ (D.what₂.embLL.toRatAlgHom).fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField D.what₂.embLL.toRatAlgHom).toLinearEquiv
  exact FiniteDimensional.of_injective (IntermediateField.inclusion (FO_le D)).toLinearMap
    (IntermediateField.inclusion_injective (FO_le D))
theorem phi0_mem_coeff_field (D : D7) (a : D.host.E) : D.host.φ₀ a ∈ FO D := by
  have hO : ∀ x : 𝓞 D.host.E, D.host.φ₀ (x : D.host.E) ∈ FO D := by
    intro x
    obtain ⟨y, hy⟩ := D.O_contains x
    have h1 : D.host.φ₀ (x : D.host.E) = D.what₂.phiO y := by
      rw [← D.embE_φ₀, RingHom.comp_apply, ← hy]
      rfl
    rw [h1]
    exact phiO_mem_FO D y
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 D.host.E) a
  rw [map_div₀]
  exact div_mem (hO x) (hO y)
theorem conj_mem_FO (D : D7) (τ : D.host.E →+* ℂ) (a : D.host.E) : τ a ∈ FO D := by
  have hG : IsGalois ℚ D.host.E := D.host.hostE_isGalois
  have key : ∀ (E' : IntermediateField ℚ ℂ) (_ : Normal ℚ E') (f : E' →ₐ[ℚ] ℂ), f.fieldRange = E' :=
    fun E' hN f => @AlgHom.fieldRange_of_normal ℚ ℂ _ _ _ E' hN f
  let φ : D.host.E →ₐ[ℚ] ℂ := D.host.φ₀.toRatAlgHom
  let e : D.host.E ≃ₐ[ℚ] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  let f : φ.fieldRange →ₐ[ℚ] ℂ := τ.toRatAlgHom.comp e.symm.toAlgHom
  have hf : f.fieldRange = φ.fieldRange := key φ.fieldRange (by have := hG; exact Normal.of_algEquiv e) f
  have hmem : τ a ∈ φ.fieldRange := by
    rw [← hf]
    exact ⟨e a, by simp [f]⟩
  obtain ⟨b, hb⟩ := hmem
  rw [← hb]
  exact phi0_mem_coeff_field D b
theorem zeta_one : zeta 1 = 1 := by
  unfold zeta
  simp
def OZeta (D : D7) : Prop := ∃ y : D.what₂.O, D.what₂.phiO y = zeta (D.host.g 0 * D.host.g 1)
def coeffFieldOfRecord (D : D7) {hU} (hz : OZeta D) : Coeff (levelG D (hU := hU)) where
  F := FO D
  fin := inferInstance
  conj τ a := conj_mem_FO D τ a
  zeta_mem := by
    obtain ⟨y, hy⟩ := hz
    have : (levelG D (hU := hU)).M' = D.host.g 0 * D.host.g 1 := by
      simp [Level.M', levelG, levelOfPs]
    rw [this, ← hy]
    exact phiO_mem_FO D y
  le := by
    rw [KA, IntermediateField.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨phi0_mem_coeff_field D D.host.sqrtMinusD, ?_⟩
    have : (levelG D (hU := hU)).A = 1 := (levelG_M D hU).2
    rw [this, zeta_one]
    exact one_mem _
def OFull (D : D7) : Prop :=
  Function.Injective D.what₂.OtoLL ∧ ∀ z ∈ FO D, IsIntegral ℤ z → z ∈ Set.range D.what₂.phiO
theorem phiO_isIntegral (D : D7) (y : D.what₂.O) : IsIntegral ℤ (D.what₂.phiO y) :=
  (D.O_int y).map D.what₂.embLL.toIntAlgHom
theorem isIntegral_FO (D : D7) {x : FO D} : IsIntegral ℤ (x : ℂ) ↔ IsIntegral ℤ x :=
  isIntegral_algHom_iff (FO D).val.toRingHom.toIntAlgHom Subtype.val_injective
def toOF (D : D7) : D.what₂.O →+* 𝓞 (FO D) where
  toFun y := ⟨⟨D.what₂.phiO y, phiO_mem_FO D y⟩, (isIntegral_FO D).1 (phiO_isIntegral D y)⟩
  map_one' := RingOfIntegers.ext (Subtype.ext (map_one D.what₂.phiO))
  map_mul' x y := RingOfIntegers.ext (Subtype.ext (map_mul D.what₂.phiO x y))
  map_zero' := RingOfIntegers.ext (Subtype.ext (map_zero D.what₂.phiO))
  map_add' x y := RingOfIntegers.ext (Subtype.ext (map_add D.what₂.phiO x y))
theorem toOF_bij (D : D7) (hF : OFull D) : Function.Bijective (toOF D) := by
  refine ⟨fun x y hxy => hF.1 (D.what₂.embLL.injective ?_), fun z => ?_⟩
  · have hc := congrArg (fun w : 𝓞 (FO D) => ((w : FO D) : ℂ)) hxy
    exact hc
  · obtain ⟨y, hy⟩ := hF.2 ((z : FO D) : ℂ) (z : FO D).2 ((isIntegral_FO D).2 (RingOfIntegers.isIntegral_coe z))
    exact ⟨y, RingOfIntegers.ext (Subtype.ext hy)⟩
def eOf (D : D7) (hF : OFull D) : 𝓞 (FO D) ≃+* D.what₂.O :=
  (RingEquiv.ofBijective (toOF D) (toOF_bij D hF)).symm
open Classical in

def epsW (D : D7) (j : ℕ) : ℤˣ := if ∃ hI : DatInt D j, DomFor D j (intForm (efQ D j) hI) then 1 else -1
theorem inR_one (D : D7) : InR D 1 := by
  unfold InR
  exact ⟨le_refl 1, le_trans (by norm_num) D.R.two_le_m⟩
open Classical in

def datumAtLift (D : D7) (hU) (hDat : ∀ j, InR D j → ∃ hI : DatInt D j, DatLaws D j hI) (j : ℕ) :
    Datum (hostOf D hU) :=
  if h : InR D j then datumOf D j (hDat j h).choose (hDat j h).choose_spec
  else datumOf D 1 (hDat 1 (inR_one D)).choose (hDat 1 (inR_one D)).choose_spec
end Formalism.L2.Pj


