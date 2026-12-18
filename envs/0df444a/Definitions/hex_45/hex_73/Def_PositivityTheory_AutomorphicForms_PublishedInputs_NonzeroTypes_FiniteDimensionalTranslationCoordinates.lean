-- Prove2me | Definitions.hex_45.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_FiniteDimensionalTranslationCoordinates
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_FiniteDimensionalTranslationCoordinates
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T09:50:53.357933+00:00
-- url     : https://prove2.me/theorems/45734015-8389-586a-93e2-a73a3cba8e04
-- title:
--   Finite Dimensional Translation Coordinates
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Translation Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/FiniteDimensionalTranslationCoordinates.lean

import Definitions.hex_54.hex_84.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_KIface
import Definitions.hex_ef.hex_45.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CIface
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.UnitaryBC UpperTheory.V.Af
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix UpperTheory.TNZ
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.NonzeroTypeTheory
def Need_CMain : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (G : Grp k n)
    (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) k) V), IsSmooth ρ → ρ.IsIrreducible →
    (∃ x : V, x ≠ 0 ∧ ∀ g ∈ G.JSet, ρ g x = G.lam g • x) → IsTwSphProd ρ G.d G.hd G.μ
def Need_CProps : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (G : Grp k n),
    G.JSet ⊆ KO k (Fin n) ∧ (1 : GL (Fin n) k) ∈ G.JSet ∧
    (∀ g ∈ G.JSet, ∀ g' ∈ G.JSet, g * g' ∈ G.JSet ∧ G.lam (g * g') = G.lam g * G.lam g') ∧
    (∀ g ∈ G.JSet, g⁻¹ ∈ G.JSet) ∧ (∀ g ∈ G.JSet, G.lam g ≠ 0) ∧
    IsOpen (KC k n G.lev) ∧ (1 : GL (Fin n) k) ∈ KC k n G.lev ∧ KC k n G.lev ⊆ G.JSet ∧ (∀ g ∈ KC k n G.lev, G.lam g = 1) ∧
    (∀ φ ∈ G.V0sp, ∀ k' : ↥(KO k (Fin n)), rightReg ℂ ↥(KO k (Fin n)) ℂ k' φ ∈ G.V0sp) ∧ FiniteDimensional ℂ G.V0sp ∧
    G.v0 ∈ G.V0sp ∧ G.v0 ≠ 0 ∧
    ∀ j : ↥(KO k (Fin n)), (j : GL (Fin n) k) ∈ G.JSet → rightReg ℂ ↥(KO k (Fin n)) ℂ j G.v0 = G.lam j • G.v0
def Need_Grp : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (μ : Fin n → kˣ →* ℂˣ), (∀ i, IsSmoothChar (μ i)) →
    ∃ (G : Grp k n) (σ : Fin n ≃ Fin n), ∀ i, res (G.chi i) = res (μ (σ i))
def ArtinTransferDecompositionCharacter : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (a : Weil h →* (w.adicCompletion E)ˣ), IsLocalArtin h a →
    ∀ (n : ℕ) (χ : Fin n → Dec (F := E) A →* ℂˣ), (∀ i, IsOpen ((χ i).ker : Set (Dec (F := E) A))) →
      ∃ μ : Fin n → (w.adicCompletion E)ˣ →* ℂˣ, (∀ i, IsSmoothChar (μ i)) ∧
        ∀ i (σ : Weil h), χ i (Subgroup.inclusion (Weil_le_Dec h) σ) = μ i (a σ)
def LocalArtinCharacterProduct : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (a : Weil h →* (w.adicCompletion E)ˣ), IsLocalArtin h a →
    ∀ (n : ℕ) (χ : Fin n → Dec (F := E) A →* ℂˣ) (ho : ∀ i, IsOpen ((χ i).ker : Set (Dec (F := E) A)))
      (μ : Fin n → (w.adicCompletion E)ˣ →* ℂˣ), (∀ i (σ : Weil h), χ i (Subgroup.inclusion (Weil_le_Dec h) σ) = μ i (a σ)) →
      ∀ (G : Grp (w.adicCompletion E) n) (σ : Fin n ≃ Fin n), (∀ i, res (G.chi i) = res (μ (σ i))) →
        ∀ s : ↥(Ine (F := E) A), (xOf h χ ho).charPol (ineIncl h s) =
          ∏ b, (X - C (((G.μ b (a (ineIncl h s))) : ℂˣ) : ℂ)) ^ G.d b
def FiniteDimensionalTranslationCoordinates : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K] (W : Submodule ℂ (K → ℂ)), FiniteDimensional ℂ W →
    (∀ φ ∈ W, ∀ k : K, rightReg ℂ K ℂ k φ ∈ W) → (∀ φ ∈ W, IsOpen {k : K | rightReg ℂ K ℂ k φ = φ}) →
    ∃ (m : ℕ) (V0 : Representation ℂ K (Fin m → ℂ)) (e : (Fin m → ℂ) →ₗ[ℂ] (K → ℂ)),
      Function.Injective e ∧ LinearMap.range e = W ∧ (∀ k v, e (V0 k v) = rightReg ℂ K ℂ k (e v)) ∧ IsSmooth V0
def TwistedSphericalRepresentative : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) k) V) (h1 : IsSmooth ρ) (h2 : ρ.IsIrreducible)
    (s : ℕ) (d : Fin s → ℕ) (hd : ∑ a, d a = n) (η : Fin s → kˣ →* ℂˣ),
    IsTwSphProd (IrrGL.of ρ h1 h2).rep d hd η ↔ IsTwSphProd ρ d hd η
def DistinctOnUnitsDistinctOnInertia : Prop :=
  ArtinInertiaProp →
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (a : Weil h →* (w.adicCompletion E)ˣ), IsLocalArtin h a →
    ∀ (n : ℕ) (G : Grp (w.adicCompletion E) n) (b c : Fin G.s), b ≠ c →
      ∃ t : ↥(Ine (F := E) A), G.μ b (a (ineIncl h t)) ≠ G.μ c (a (ineIncl h t))
def SmoothVectorsFixedByCongruence : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (G : Grp k n),
    IsOpen (KC k n G.lev) → (1 : GL (Fin n) k) ∈ KC k n G.lev →
    ∀ φ ∈ G.V0sp, IsOpen {k' : ↥(KO k (Fin n)) | rightReg ℂ ↥(KO k (Fin n)) ℂ k' φ = φ}
end UpperTheory.NonzeroTypeTheory


