-- Prove2me | Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
-- name    : GroundTheory_PAdicHodge_BdRInvariants
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:26:18.049601+00:00
-- url     : https://prove2.me/theorems/0f843f3f-7b30-515c-b191-1da5a210a35a
-- title:
--   Bd RInvariants
-- statement:
--   Definitions and structural lemmas for Bd RInvariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Theorems.hex_73.hex_55.Thm_GroundTheory_PAdicHodge_gal_smul_algClToBdR
import Theorems.hex_e5.hex_af.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_bDeRham
import Theorems.hex_db.hex_17.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_bdR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing TensorProduct Module
namespace GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
section Algebra
variable (p) in

def algClToBdRField : PadicAlgCl p →+* 𝔹dR := (algebraMap 𝔹 𝔹dR).comp (algClToBdR p).toRingHom
instance algebraAlgClBDeRham : Algebra (PadicAlgCl p) 𝔹dR := (algClToBdRField p).toAlgebra
instance algebraPadicBDeRham : Algebra ℚ_[p] 𝔹dR :=
  ((algebraMap 𝔹 𝔹dR).comp (algebraMap ℚ_[p] 𝔹)).toAlgebra
theorem algebraMap_padic_bDeRham (q : ℚ_[p]) :
    algebraMap ℚ_[p] 𝔹dR q = algebraMap 𝔹 𝔹dR (algebraMap ℚ_[p] 𝔹 q) := rfl
instance isScalarTower_padic_bDeRhamPlus_bDeRham : IsScalarTower ℚ_[p] 𝔹 𝔹dR :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
instance isScalarTower_padic_algCl_bDeRham : IsScalarTower ℚ_[p] (PadicAlgCl p) 𝔹dR :=
  IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap 𝔹 𝔹dR (algebraMap ℚ_[p] 𝔹 q) =
      algebraMap 𝔹 𝔹dR (algClToBdR p (algebraMap ℚ_[p] (PadicAlgCl p) q))
    rw [AlgHom.commutes]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
theorem algebraMap_intermediateField_bDeRham (k : K) :
    algebraMap K 𝔹dR k = algebraMap 𝔹 𝔹dR (algClToBdR p k) := rfl
instance isScalarTower_padic_intermediateField_bDeRham : IsScalarTower ℚ_[p] K 𝔹dR :=
  IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap 𝔹 𝔹dR (algebraMap ℚ_[p] 𝔹 q) =
      algebraMap 𝔹 𝔹dR (algClToBdR p (algebraMap ℚ_[p] (PadicAlgCl p) q))
    rw [AlgHom.commutes]
variable {K}
theorem gal_smul_algebraMap_intermediateField_bDeRham (σ : Gal(PadicAlgCl p/K)) (k : K) :
    σ • algebraMap K 𝔹dR k = algebraMap K 𝔹dR k := by
  rw [algebraMap_intermediateField_bDeRham, gal_smul_algebraMap_bDeRham, gal_smul_algClToBdR]
  congr 2
  exact AlgEquiv.commutes σ k
theorem gal_smul_algebraMap_padic_bDeRham (σ : Gal(PadicAlgCl p/K)) (q : ℚ_[p]) :
    σ • algebraMap ℚ_[p] 𝔹dR q = algebraMap ℚ_[p] 𝔹dR q := by
  rw [algebraMap_padic_bDeRham, gal_smul_algebraMap_bDeRham, gal_smul_algebraMap_bdR]
instance smulCommClass_gal_intermediateField_bDeRham :
    SMulCommClass Gal(PadicAlgCl p/K) K 𝔹dR where
  smul_comm σ k x := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', gal_smul_algebraMap_intermediateField_bDeRham]
instance smulCommClass_gal_padic_bDeRham : SMulCommClass Gal(PadicAlgCl p/K) ℚ_[p] 𝔹dR where
  smul_comm σ q x := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', gal_smul_algebraMap_padic_bDeRham]
end Algebra
section Level
end Level
section Invariants
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable [FiniteDimensional ℚ_[p] K]
end Invariants
section DeRham
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : Representation ℚ_[p] Gal(PadicAlgCl p/K) V)
abbrev DdR : Submodule K (𝔹dR ⊗[ℚ_[p]] V) := DBK Gal(PadicAlgCl p/K) ℚ_[p] K 𝔹dR ρ
def IsDeRham : Prop := IsAdmissible 𝔹dR ρ
variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V]
end DeRham
section Filtration
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (V : Type*) [AddCommGroup V]
  [Module ℚ_[p] V]
def filTensor (i : ℤ) : Submodule K (𝔹dR ⊗[ℚ_[p]] V) :=
  Submodule.span K {x | ∃ b ∈ Fil i, ∃ v : V, x = b ⊗ₜ v}
variable {K V}
variable [FiniteDimensional ℚ_[p] V]
variable (ρ : Representation ℚ_[p] Gal(PadicAlgCl p/K) V)
variable (K) in

def filDdR (i : ℤ) : Submodule K (𝔹dR ⊗[ℚ_[p]] V) := DdR K ρ ⊓ filTensor K V i
variable [FiniteDimensional ℚ_[p] K]
end Filtration
end GroundTheory.PAdicHodge


