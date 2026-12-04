-- Prove2me | Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockCharactersCrystallineOfRules
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockCharactersCrystallineOfRules
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:20:46.219195+00:00
-- url     : https://prove2.me/theorems/b8ea841c-b8de-5a26-ace0-ba45b393781d
-- title:
--   Block Characters Crystalline Of Rules
-- statement:
--   Definitions and structural lemmas for Block Characters Crystalline Of Rules, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockCharactersCrystallineOfRules.lean

import Mathlib
import Definitions.hex_a1.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockCharactersCrystalline
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationOverSumChar
import Definitions.hex_e9.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineSubrepresentation
import Definitions.hex_e1.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCyclotomic
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiCrysOfConstituent
import Definitions.hex_1b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineInequalityDcrisFiniteConcreteRings
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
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
namespace GlobalTheory.BlockCrys
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke Module TensorProduct
section Generic
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
end Generic
section Bridge
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  [IsAlgClosure E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O]
  [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O) (P : LocPrime l)
end Bridge
section Regular
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {n : ℕ}
def coordAct (A : G → Matrix (Fin n) (Fin n) Qp) (g : G) : (Fin n → B) →+ (Fin n → B) where
  toFun x := ((A g).map (algebraMap Qp B)).mulVec fun i => PD.actB g (x i)
  map_zero' := by
    have : (fun i : Fin n => PD.actB g ((0 : Fin n → B) i)) = 0 := funext fun _ => map_zero _
    rw [this, Matrix.mulVec_zero]
  map_add' x y := by
    rw [← Matrix.mulVec_add]
    congr 1
    funext i
    exact map_add _ _ _
theorem coordAct_smul (A : G → Matrix (Fin n) (Fin n) Qp) (g : G) (b : B) (x : Fin n → B) :
    coordAct PD A g (b • x) = PD.actB g b • coordAct PD A g x := by
  change ((A g).map (algebraMap Qp B)).mulVec _ = _ • ((A g).map (algebraMap Qp B)).mulVec _
  rw [← Matrix.mulVec_smul]
  congr 1
  funext i
  exact map_mul _ _ _
def coordInv (A : G → Matrix (Fin n) (Fin n) Qp) : Submodule K₀ (Fin n → B) where
  carrier := {x | ∀ g, coordAct PD A g x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c x hx g := by
    rw [← algebraMap_smul B c x, coordAct_smul, hx g, AlgEquiv.commutes]
variable [IsDomain B]
  (hreg : ∀ b b' : B, b ≠ 0 → (∀ g, b * PD.actB g b' = PD.actB g b * b') →
    ∃ c : K₀, b' = algebraMap K₀ B c * b)
  (hunit : ∀ b : B, b ≠ 0 → (∀ g, ∃ x : Qp, PD.actB g b = x • b) → IsUnit b)
end Regular
section Tied
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
end Tied
section Place
variable (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E))
  (hw : w ∈ placesOver D.host.E (D.nd.l i))
end Place
def SubDualRules : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), GlobalTheory.Per.IsStd P AI →
    CrystallineSubrepresentation.LocSubCrys l P ∧ CrystallineSubrepresentation.LocDualCrys l P
def Splitting_at (D : D7) : Prop :=
  ∀ i : D.nd.Loc, BlockCharactersCrystallineNonGaloisCusps.NoLevelPrime D i → (∃ a, PrimeTypeWeightPartitions.IsWeight D i a) ∧
    ∀ π ∈ D.nd.Z i, ∃ r ρ, IsHeckeGalois D.nd i π r ∧ RepresentationOverSumChar.SplitsAs D.nd i r ρ
end GlobalTheory.BlockCrys


