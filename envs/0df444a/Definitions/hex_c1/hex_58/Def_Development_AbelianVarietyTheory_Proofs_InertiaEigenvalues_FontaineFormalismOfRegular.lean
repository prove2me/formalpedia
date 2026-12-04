-- Prove2me | Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:58:03.359639+00:00
-- url     : https://prove2.me/theorems/c158bfc4-1666-501d-9d4d-a0762a82d3d0
-- title:
--   Fontaine Formalism Of Regular
-- statement:
--   Definitions and structural lemmas for Fontaine Formalism Of Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FontaineFormalismOfRegular.lean

import Mathlib
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismTensorEquiv
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_ee.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndepOnOfFixed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.FontCmp
open scoped Formalism.Per
namespace GlobalTheory.RegularRing
section Generic
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
def FracInv : Prop :=
  ∀ b b' : B, b ≠ 0 → (∀ g, b * PD.actB g b' = PD.actB g b * b') → ∃ c : K₀, b' = algebraMap K₀ B c * b
def LineUnit : Prop :=
  ∀ b : B, b ≠ 0 → (∀ g, ∃ x : Qp, PD.actB g b = algebraMap Qp B x * b) → IsUnit b
variable {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
def sig (ρ : Representation LL G V) (g : G) : B ⊗[Qp] V →ₗ[Qp] B ⊗[Qp] V :=
  TensorProduct.map (((PD.actB g).toAlgHom.toLinearMap).restrictScalars Qp) ((ρ g).restrictScalars Qp)
def swapD (ρ : Representation LL G V) : ↥(DcrisK₀ PD ρ) ≃ₗ[Qp] ↥(Dcris PD ρ) where
  toFun x := ⟨TensorProduct.comm Qp B V x, x.2⟩
  invFun y := ⟨(TensorProduct.comm Qp B V).symm y, by
    change TensorProduct.comm Qp B V _ ∈ Dcris PD ρ
    rw [LinearEquiv.apply_symm_apply]; exact y.2⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul (TensorProduct.comm Qp B V) c _)
  left_inv x := Subtype.ext ((TensorProduct.comm Qp B V).symm_apply_apply _)
  right_inv y := Subtype.ext ((TensorProduct.comm Qp B V).apply_symm_apply _)
variable [IsDomain B]
variable (LL) [FiniteDimensional Qp LL]
end Generic
section Tied
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {T : LocTied l P AI} {C : GlobalTheory.Per.Core l}
end Tied
end GlobalTheory.RegularRing


