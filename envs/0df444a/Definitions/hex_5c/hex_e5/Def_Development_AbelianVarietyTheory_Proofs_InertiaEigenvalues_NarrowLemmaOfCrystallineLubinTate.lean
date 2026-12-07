-- Prove2me | Definitions.hex_5c.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NarrowLemmaOfCrystallineLubinTate
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NarrowLemmaOfCrystallineLubinTate
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:05:45.574972+00:00
-- url     : https://prove2.me/theorems/5ce5f96d-c711-58e1-840b-86a5e084cfd9
-- title:
--   Narrow Lemma Of Crystalline Lubin Tate
-- statement:
--   Definitions and structural lemmas for Narrow Lemma Of Crystalline Lubin Tate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NarrowLemmaOfCrystallineLubinTate.lean

import Mathlib
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_LTCrys
import Definitions.hex_25.hex_41.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EqNegOneOfJumpAt
import Definitions.hex_d0.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ConradLocalTied
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_fd.hex_be.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__AlgebraicCharacterWD_071add0eb4a887ba
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLubinTateChar
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZero
import Definitions.hex_6e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsCrystallineJumpsOfIsIsoMatrixGaloisRepresentat
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_7d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInvAndHodgeTateJumpsNeg
import Definitions.hex_9f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumOfIsCrys
import Definitions.hex_8b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingsRegularPhiSurjectiveFil
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_6b.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsAlgebraicVectorSpanningSubspace
import Definitions.hex_e6.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AinfActionTiltFixedOfFrobeniusRelation
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne TensorProduct CompanionTheory.PRW.ACWD
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.PY.LocAlgCrys
section Local
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K L : FinExt l}
variable (L) in

def gal (g : GQ l) : ↥L.1 ⊗[ℚ_[l]] P.R.B →ₐ[↥L.1] ↥L.1 ⊗[ℚ_[l]] P.R.B :=
  Algebra.TensorProduct.map (AlgHom.id ↥L.1 ↥L.1) (P.actQ g : P.R.B →ₐ[ℚ_[l]] P.R.B)
variable (L) in

def phi (f : ℕ) : ↥L.1 ⊗[ℚ_[l]] P.R.B →ₐ[↥L.1] ↥L.1 ⊗[ℚ_[l]] P.R.B :=
  Algebra.TensorProduct.map (AlgHom.id ↥L.1 ↥L.1) (P.φB ^ f)
def Gen (f : ℕ) (χ : ↥(GK K) →* (↥L.1)ˣ) (c : (↥L.1)ˣ) : Prop :=
  Ideal.span {x | x ∈ Dcris (P.PD K) (Formalism.WeaklyAdmissibleFiltrations.charRep χ) ∧ phi P L f x = (c : ↥L.1) • x} = ⊤
def Eig (f : ℕ) (χ : ↥(GK K) →* (↥L.1)ˣ) (c : (↥L.1)ˣ) : Prop :=
  ∀ x ∈ Dcris (P.PD K) (Formalism.WeaklyAdmissibleFiltrations.charRep χ), phi P L f x = (c : ↥L.1) • x
variable {P} {f : ℕ} {χ χ' : ↥(GK K) →* (↥L.1)ˣ} {c c' : (↥L.1)ˣ}
variable (P) in

def Good (f : ℕ) (χ : ↥(GK K) →* (↥L.1)ˣ) (a : (↥K.1 →ₐ[ℚ_[l]] ↥L.1) → ℤ) (c : (↥L.1)ˣ) : Prop :=
  IsCrys (P.PD K) (Formalism.WeaklyAdmissibleFiltrations.charRep χ) ∧
    (∀ τ b, multV (P.PD K) (Formalism.WeaklyAdmissibleFiltrations.charRep χ) τ b = if b = a τ then 1 else 0) ∧ Eig P f χ c
variable {AI : LocAinf l P} (T : LocTied l P AI) (h1 : Eig P f (1 : ↥(GK K) →* (↥L.1)ˣ) 1)
  {a a' : (↥K.1 →ₐ[ℚ_[l]] ↥L.1) → ℤ}
include T h1
end Local
section Bridge
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
  (P : LocPrime l) {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O)
  {L L' : FinExt l} (hL : L.1 ≤ L'.1)
def tr : (Fin 1 → ↥L.1) ⊗[ℚ_[l]] P.R.B →ₗ[ℚ_[l]] ↥L'.1 ⊗[ℚ_[l]] P.R.B :=
  LinearMap.rTensor P.R.B ((IntermediateField.inclusion hL).toLinearMap ∘ₗ LinearMap.proj 0)
variable (ψ : ↥(Dec (F := E) A) →* GL (Fin 1) ↥L.1) (χ : ↥(GK Bw.Kw) →* (↥L'.1)ˣ)
  (hχ : ∀ g, (((χ g : (↥L'.1)ˣ) : ↥L'.1) : Qbar l) = ent ψ (Bw.e.symm g))
include hχ
end Bridge
end GlobalTheory.PY.LocAlgCrys
end


