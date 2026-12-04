-- Prove2me | solution 1 for GlobalTheory.Mem.Top.TwChar.exists_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:55:28.832582+00:00
-- url     : https://prove2.me/submissions/e0b7eb67-3048-40d6-9463-ca48e2efd23b

import Mathlib
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmbientBaseHeq
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_ff.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToMapSurj
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceIndexMemFirstPairOfCompatibleChoice
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_f2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationPowSubPowLt
import Definitions.hex_0e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemSqOfRamificationIdx
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_8e.hex_fe.Thm_GlobalTheory_HeckeGal_IsLAdicOf_pow_eq_one
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_62.hex_bd.Thm_GlobalTheory_PtTie_IsSymAct_pow_eq_one
import Theorems.hex_6e.hex_6d.Thm_GlobalTheory_PtTie_IsTransPull_pow_eq_one
import Theorems.hex_4f.hex_20.Thm_GlobalTheory_RingCls_pow_eq_one
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField IsDedekindDomain
open Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.GalToHecke
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.TwChar
attribute [local instance 10000] torsionFree_field
variable {O : Type} [CommRing O] [IsDomain O] {n : ℕ}
variable {Γ : Type} [Group Γ]
variable (ι : rootsOfUnity n O ≃* rootsOfUnity n ℂ) (ψ : Γ →* Oˣ) (h : ∀ g, ψ g ∈ rootsOfUnity n O)
namespace GlobalTheory.Mem.Top.TwChar
theorem _root_.solution [NeZero n] {ζ : O} (hζ : IsPrimitiveRoot ζ n) {L M : Type} [Field L] [Field M] (ε : L →+* ℂ)
    (hL : ∀ z : ℂ, z ^ n = 1 → ∃ x, ε x = z) (e : L →+* M) (j : O →+* M) (hj : Function.Injective j) :
    ∃ a : ℕ, a.Coprime n ∧ ∀ (u : rootsOfUnity n O) (x : L), ε x = ((ι u : ℂˣ) : ℂ) → e x = j (((u : Oˣ) ^ a : Oˣ) : O) := by
  let u0 : rootsOfUnity n O := hζ.toRootsOfUnity
  have h0 : IsPrimitiveRoot u0 n := by
    rw [← IsPrimitiveRoot.coe_submonoidClass_iff, ← IsPrimitiveRoot.coe_units_iff]
    exact hζ
  have h1 : IsPrimitiveRoot (((ι u0 : rootsOfUnity n ℂ) : ℂˣ) : ℂ) n := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.coe_submonoidClass_iff]
    exact h0.map_of_injective ι.injective
  obtain ⟨x0, hx0⟩ := hL _ h1.pow_eq_one
  have h2 : IsPrimitiveRoot (e x0) n := (IsPrimitiveRoot.of_map_of_injective (hx0 ▸ h1) ε.injective).map_of_injective e.injective
  have h3 : IsPrimitiveRoot (j ζ) n := hζ.map_of_injective hj
  obtain ⟨a, -, ha⟩ := h3.eq_pow_of_pow_eq_one h2.pow_eq_one
  refine ⟨a, (h3.pow_iff_coprime (NeZero.pos n) a).1 (ha ▸ h2), fun u x hx => ?_⟩
  obtain ⟨b, -, hb⟩ := hζ.eq_pow_of_pow_eq_one (ξ := ((u : Oˣ) : O)) (by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 u.2, Units.val_one])
  have hu : u = u0 ^ b := Subtype.ext (Units.ext hb.symm)
  have hx' : x = x0 ^ b := ε.injective (by rw [hx, map_pow, hx0, hu, map_pow]; rfl)
  rw [hx', map_pow, ← ha, Units.val_pow_eq_pow_val, ← hb, map_pow, map_pow, ← pow_mul, ← pow_mul, mul_comm]
end GlobalTheory.Mem.Top.TwChar
