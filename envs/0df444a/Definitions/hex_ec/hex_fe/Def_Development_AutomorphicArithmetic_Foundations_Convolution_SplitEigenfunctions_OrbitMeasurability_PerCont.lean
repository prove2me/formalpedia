-- Prove2me | Definitions.hex_ec.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerCont
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_OrbitMeasurability_PerCont
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:58:02.983828+00:00
-- url     : https://prove2.me/theorems/ecfe25fd-fd67-51a6-8384-5d65a9684e2a
-- title:
--   Per Cont
-- statement:
--   Definitions and structural lemmas for Per Cont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/OrbitMeasurability/PerCont.lean

import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_35.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_CuspRegions_CarrierEq
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff
open scoped Classical
open scoped ENNReal
namespace UpperTheory.ConvolutionTheory.RankTwoDescent.Cp
section Objects
variable {E : Type} [Field E] [NumberField E]
abbrev Orb (δ : ℚ) : Type := ↥{ξ : Fin 4 → ℚ | qr δ ξ = qr δ X0}
instance (δ : ℚ) : MeasurableSpace (Orb δ) := ⊤
variable (E) in

abbrev Y (δ : ℚ) : Type := ↥(IdeleGroup.normOneSubgroup E) × G1 E × Orb δ
def mY (δ : ℚ) (N : MeasE E) : Measure (Y E δ) :=
  ((normOneMeasure E).restrict (normOneFundamentalDomain E)).prod ((N.μ.restrict N.D).prod Measure.count)
def el (D : Dat ℚ E) (y : Y E D.δ) : GL (Fin 2) (A E) := gl y.2.1 * sZ D (y.1 : IdeleGroup E)
def pY (D : Dat ℚ E) (y : Y E D.δ) : V4 ℚ := D.act (el D y)⁻¹ (rp y.2.2.1)
end Objects
def AbsUnf : Prop := ∀ (G H ι : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H] [Countable ι] [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι] (μ : Measure G) (ν : Measure H) [μ.IsHaarMeasure] [ν.IsHaarMeasure] [μ.IsMulRightInvariant]
  [ν.IsMulRightInvariant] (j : H →* G) (Γ' : Subgroup G) (Γ : Subgroup H) [Countable Γ'] [Countable Γ] (DG : Set G) (DH : Set H)
  (r : ι → G) (φ c : G → ℂ), Continuous j → Function.Injective j → IsFundamentalDomain Γ' DG μ → IsFundamentalDomain Γ DH ν →
  ν DH < ⊤ → (∀ i, r i ∈ Γ') → (∀ δ ∈ Γ, j δ ∈ Γ') → (∀ γ ∈ Γ', ∃! i, ∃ δ ∈ Γ, γ = r i * j δ) →
  Measurable φ → (∀ γ ∈ Γ', ∀ x, φ (γ * x) = φ x) → (∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B) → Measurable c → Integrable c μ →
  (∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) → ∫⁻ p : G × ι, ‖(∫ g, c (j g * ((r p.2)⁻¹ * p.1)) ∂ν) * φ p.1‖ₑ ∂((μ.restrict DG).prod Measure.count) ≤
    ENNReal.ofReal B * ν DH * ∫⁻ y, ‖c y‖ₑ ∂μ) ∧
  ∫ p : G × ι, (∫ g, c (j g * ((r p.2)⁻¹ * p.1)) ∂ν) * φ p.1 ∂((μ.restrict DG).prod Measure.count) =
    ∫ y, c y * ∫ g in DH, φ (j g * y) ∂ν ∂μ
def ZDom : Prop := ∀ (E : Type) [Field E] [NumberField E], normOneMeasure E (normOneFundamentalDomain E) < ⊤ ∧
  MeasurableSet (normOneFundamentalDomain E) ∧ ∃ C : Set (A E)ˣ, IsCompact C ∧ ∀ z ∈ normOneFundamentalDomain E, ((z : IdeleGroup E) : (A E)ˣ) ∈ C
def Reps : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (D : Dat ℚ E), ∃ (j : G1 ℚ →* G1 E) (r : Orb D.δ → G1 E),
  (∀ g, gl (j g) = em E (gl g)) ∧ Continuous j ∧ Function.Injective j ∧ (∀ i, r i ∈ Gam E ∧ rp i.1 = D.act (gl (r i)) (rp X0)) ∧
  (∀ δ ∈ Gam ℚ, j δ ∈ Gam E) ∧ ∀ γ ∈ Gam E, ∃! i, ∃ δ ∈ Gam ℚ, γ = r i * j δ
def BddE : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (P : CuspSub E 2), ∀ φ ∈ P.V,
  ∀ C : Set (GL (Fin 2) (A E)), IsCompact C → ∃ B : ℝ, ∀ h : G1 E, ∀ k ∈ C, ‖φ.1 (gl h * k)‖ ≤ B
def YInt : Prop := All fun _ _ _ _ D _ _ N P => ∀ φ ∈ P.V, Measurable (pY D) ∧ Measurable (fun y => φ.1 (el D y)) ∧
  ∀ K, IsCompact K → ∃ n, Integrable (fun y => (wt K n (pY D y) : ℂ) * φ.1 (el D y)) (mY D.δ N)
def YEq : Prop := All fun _ _ _ _ D W _ N P => ∀ φ ∈ P.V, ∀ ph ∈ Fock D.δ,
  fOn W N {ξ | qr D.δ ξ = qr D.δ X0} ph φ.1 1 = ∫ y, ph.1 (pY D y) * φ.1 (el D y) ∂mY D.δ N
def ZOne : Prop := All fun E _ _ _ D _ M N P => ∀ φ ∈ P.V, ∀ (j : G1 ℚ →* G1 E), (∀ g, gl (j g) = em E (gl g)) →
  ∀ c : G1 E → ℂ, Continuous c → HasCompactSupport c → ∀ Ψ : V4 ℚ → ℂ,
    (∀ h : G1 E, Ψ (D.act (gl h)⁻¹ (rp X0)) = ∫ g, c (j g * h) ∂M.μ) → ∀ z : ↥(IdeleGroup.normOneSubgroup E),
    (∀ B : ℝ, (∀ h : G1 E, ‖φ.1 (gl h * sZ D (z : IdeleGroup E))‖ ≤ B) →
      ∫⁻ p : G1 E × Orb D.δ, ‖Ψ (pY D (z, p)) * φ.1 (el D (z, p))‖ₑ ∂((N.μ.restrict N.D).prod Measure.count) ≤
        ENNReal.ofReal B * M.μ M.D * ∫⁻ y, ‖c y‖ₑ ∂N.μ) ∧
    ∫ p : G1 E × Orb D.δ, Ψ (pY D (z, p)) * φ.1 (el D (z, p)) ∂((N.μ.restrict N.D).prod Measure.count) =
      ∫ y, c y * (SLP M fun x => φ.1 (x * sZ D (z : IdeleGroup E) * gl y)) ∂N.μ
def ZAll : Prop := All fun E _ _ _ D _ M N P => ∀ φ ∈ P.V, ∀ (j : G1 ℚ →* G1 E), (∀ g, gl (j g) = em E (gl g)) →
  ∀ c : G1 E → ℂ, Continuous c → HasCompactSupport c → ∀ Ψ : V4 ℚ → ℂ, Measurable Ψ →
    (∀ h : G1 E, Ψ (D.act (gl h)⁻¹ (rp X0)) = ∫ g, c (j g * h) ∂M.μ) →
    Integrable (fun y => Ψ (pY D y) * φ.1 (el D y)) (mY D.δ N) ∧
    ∫ y, Ψ (pY D y) * φ.1 (el D y) ∂mY D.δ N = ∫ y, c y * (UPer D M fun x => φ.1 (x * gl y)) ∂N.μ
def PerCont : Prop := All fun E _ _ _ D _ M _ P => ∀ φ ∈ P.V, Continuous fun h : G1 E => UPer D M fun x => φ.1 (x * gl h)
structure Bd (F : GL (Fin 2) (A ℚ) → ℂ) : Prop where
  cont : Continuous F
  left : LRat F
  bdd : ∃ B : ℝ, ∀ x, ‖F x‖ ≤ B
  cen : ∀ s x, F (GroundTheory.Automorphic.Reduction.centralSection ℚ 2 s * x) = F x
def Ext : Prop := ∀ u : G1 ℚ → ℂ, CuspFn u → ∃ F : GL (Fin 2) (A ℚ) → ℂ, Bd F ∧ (∀ g, ∀ t ∈ UU, F (gl g * dM t) = u g) ∧
  ∀ x, ∫ b in fundamentalSet ℚ, F (gl (nU b) * x) ∂(adeleMeasure ℚ) = 0
def PairL : Prop := ∀ (μ : Measure (GroundTheory.Automorphic.Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure] (F : GL (Fin 2) (A ℚ) → ℂ), Bd F → F ≠ 0 →
  (∀ x, ∫ b in fundamentalSet ℚ, F (gl (nU b) * x) ∂(adeleMeasure ℚ) = 0) →
  ∃ π : TR.CuspSub ℚ 2, PosInv π ∧ ∃ f ∈ π.V,
    ∫ y, f.1 ((Quotient.out y : GroundTheory.Automorphic.Reduction.normOneGL ℚ 2) : GL (Fin 2) (A ℚ)) *
      F ((Quotient.out y : GroundTheory.Automorphic.Reduction.normOneGL ℚ 2) : GL (Fin 2) (A ℚ))
      ∂GroundTheory.Automorphic.RightCosetSpace.quotientMeasure (GroundTheory.Automorphic.Reduction.rationalGLOne ℚ 2) μ ≠ 0
def Fibre : Prop := ∀ (M : Meas ℚ) (μ : Measure (GroundTheory.Automorphic.Reduction.normOneGL ℚ 2)) [μ.IsHaarMeasure] (Φ : GL (Fin 2) (A ℚ) → ℂ),
  Bd Φ → (∀ t ∈ UU, ∫ g in M.D, Φ (gl g * dM t) ∂M.μ = 0) →
    ∫ y, Φ ((Quotient.out y : GroundTheory.Automorphic.Reduction.normOneGL ℚ 2) : GL (Fin 2) (A ℚ))
      ∂GroundTheory.Automorphic.RightCosetSpace.quotientMeasure (GroundTheory.Automorphic.Reduction.rationalGLOne ℚ 2) μ = 0
def FormBd : Prop := ∀ π : TR.CuspSub ℚ 2, PosInv π → ∀ f ∈ π.V, Bd f.1 ∧ ∀ t ∈ UU, ∃ f' ∈ π.V, ∀ x, f'.1 x = f.1 (x * dM t)
end UpperTheory.ConvolutionTheory.RankTwoDescent.Cp


