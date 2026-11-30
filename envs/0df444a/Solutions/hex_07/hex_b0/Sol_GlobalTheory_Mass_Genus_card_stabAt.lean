-- Prove2me | solution 1 for GlobalTheory.Mass.Genus.card_stabAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:52:43.570684+00:00
-- url     : https://prove2.me/submissions/e93d5a43-ef7d-4f0f-bb65-e7f5cbf351f3

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryMassLatticeEqGenusMass
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_Mass_Genus_conj_mem_stab_iff
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_Mass_Genus_bc_injective
import Theorems.hex_1d.hex_24.Thm_GlobalTheory_Mass_Genus_card_stabAt_of_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_22.hex_ec.Thm_Formalism_UG_Final_HermBridgeSurj
import Theorems.hex_f1.hex_44.Thm_Formalism_UG_P_rational_points_le_holds
import Theorems.hex_50.hex_b3.Thm_Formalism_UG_P_unitary_isometry_lattice_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.UG.CS
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Genus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
local notation "𝓛" => latS (F := F) (FiniteAdeleRing (𝓞 F) F) 𝒮
variable {σ : E →ₐ[F] E} (hs : ∀ e, (σ : E →+* E) ((σ : E →+* E) e) = e) {J : Matrix (Fin n) (Fin n) E}
  {Λ : Submodule (𝓞 E) (Fin n → E)}
local notation "Γ" => Subgroup.subgroupOf (ratPts σ J 𝔸) (UPts σ J 𝔸)
local notation "𝒦" => Subgroup.subgroupOf (levelAfL σ J Λ) (UPts σ J 𝔸)
namespace GlobalTheory.Mass.Genus
theorem _root_.solution (hΛ : Module.Finite (𝓞 E) Λ) (hsp : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (g : UPts σ J 𝔸) :
    letI := starOfInv (σ : E →+* E) hs
    Nat.card (stabAt Γ 𝒦 g) =
      Nat.card (Formalism.ThetaLiftIndependence.autL (formJ (σ : E →+* E) hs J 1) (globLat (g : GL (Fin n) 𝒜) Λ)) := by
  letI := starOfInv (σ : E →+* E) hs
  refine (card_stabAt_of_injective (bc ιA) bc_injective (UJ (σ : E →+* E) J) (UPts σ J 𝔸) (stabGL (𝓛 Λ))
    (fun γ hγ => rational_points_le_holds F E (Fin n) σ J 𝔸 ⟨γ, hγ, rfl⟩) g).trans ?_
  refine Nat.card_eq_of_bijective (fun γ => ⟨glEquiv γ.1,
    (unitary_isometry_lattice_holds E _ hs (Fin n) J 1 one_ne_zero (map_one _) _).1 γ.2.1,
    (conj_mem_stab_iff hΛ hsp _ _).1 γ.2.2⟩) ⟨fun x y e => ?_, ?_⟩
  · have e1 : glEquiv x.1 = glEquiv y.1 := congrArg Subtype.val e
    exact Subtype.ext (Matrix.GeneralLinearGroup.toLin.injective
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv E (Fin n → E)).injective e1))
  · rintro ⟨u, hu, h⟩
    obtain ⟨γ, rfl⟩ := Formalism.UG.Final.HermBridgeSurj E (Fin n) _ u hu
    exact ⟨⟨γ, (unitary_isometry_lattice_holds E _ hs (Fin n) J 1 one_ne_zero (map_one _) _).2 hu,
      (conj_mem_stab_iff hΛ hsp _ _).2 h⟩, rfl⟩
end GlobalTheory.Mass.Genus
