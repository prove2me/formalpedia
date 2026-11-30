-- Prove2me | solution 1 for GlobalTheory.Mass.Genus.globLat_mem_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:22.366292+00:00
-- url     : https://prove2.me/submissions/6da472a4-b298-4560-8239-71bc42f45736

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryMassLatticeEqGenusMass
import Theorems.hex_38.hex_77.Thm_GlobalTheory_Mass_Genus_mem_gmap
import Theorems.hex_91.hex_91.Thm_GlobalTheory_Mass_Genus_exists_place
import Theorems.hex_e3.hex_4a.Thm_GlobalTheory_Mass_Genus_eps_glob
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a7.hex_ec.Thm_Formalism_UG_P_csEquiv_bc_mulVec
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds
import Theorems.hex_50.hex_b3.Thm_Formalism_UG_P_unitary_isometry_lattice_holds
import Theorems.hex_35.hex_88.Thm_GlobalTheory_GenusCong_eps_mem_latS_iff
import Theorems.hex_25.hex_ec.Thm_GlobalTheory_LocDict_mem_loc_iff
import Theorems.hex_82.hex_76.Thm_GlobalTheory_Mass_OnePlace_weak_approx_at
import Theorems.hex_f3.hex_fb.Thm_GlobalTheory_NormSum_RepAt_exists_place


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
namespace GlobalTheory.Mass.Genus
theorem _root_.solution (hfix : ∀ e : E, σ e = e → ∃ a : F, algebraMap F E a = e) (hne : ∃ z, σ z ≠ z)
    (hJ : IsHerm (σ : E →+* E) J) (hdet : J.det ≠ 0) (hΛ : Module.Finite (𝓞 E) Λ)
    (hsp : Submodule.span E (Λ : Set (Fin n → E)) = ⊤) (g : GL (Fin n) 𝒜) (hg : g ∈ UPts σ J 𝔸) :
    letI := starOfInv (σ : E →+* E) hs
    globLat g Λ ∈ Formalism.HermitianLatticesTheory.genus (formJ (σ : E →+* E) hs J 1) Λ := by
  letI := starOfInv (σ : E →+* E) hs
  have hL := global_lattice_isLattice_holds F E (Fin n) Λ hΛ hsp g
  refine ⟨hL, fun p hp => ?_⟩
  obtain ⟨v, hv⟩ := exists_place (F := F) p hp
  obtain ⟨D, hD, hc⟩ := GlobalTheory.GenusCong.eps_mem_latS_iff F E n Λ hΛ hsp v
  obtain ⟨γ, hγ, X, hX, e⟩ := GlobalTheory.Mass.OnePlace.weak_approx_at F E σ hs hne n J hJ hdet v D hD g hg
  refine ⟨glEquiv γ⁻¹, (unitary_isometry_lattice_holds E _ hs (Fin n) J 1 one_ne_zero (map_one _) _).1 (inv_mem hγ), ?_⟩
  ext x
  rw [mem_gmap, inv_inv, GlobalTheory.LocDict.mem_loc_iff F E σ hs hfix n Λ hΛ hsp v p hp.isPrime hv,
    GlobalTheory.LocDict.mem_loc_iff F E σ hs hfix n _ (Module.Finite.iff_fg.2 hL.fg) hL.span_eq_top v p hp.isPrime hv,
    eps_glob hΛ hsp, hc _ X hX e ((g⁻¹).1 *ᵥ _), Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right,
    csEquiv_bc_mulVec]
end GlobalTheory.Mass.Genus
