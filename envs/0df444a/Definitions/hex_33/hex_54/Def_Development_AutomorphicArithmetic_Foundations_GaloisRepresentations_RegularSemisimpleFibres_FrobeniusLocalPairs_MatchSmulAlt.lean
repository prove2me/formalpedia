-- Prove2me | Definitions.hex_33.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_MatchSmulAlt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_MatchSmulAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:37:18.232926+00:00
-- url     : https://prove2.me/theorems/33544cbb-c9cb-5b39-bb5e-7629a199e9a6
-- title:
--   Match Smul Alt
-- statement:
--   Definitions and structural lemmas for Match Smul Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/MatchSmulAlt.lean

import Definitions.hex_da.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_GeoTransport
import Definitions.hex_93.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_MatchCut
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_b9.hex_f8.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_SB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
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
open MeasureTheory NumberField IsDedekindDomain ValuativeRel Matrix GroundTheory.Global GroundTheory.Global.SemiLocal
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open GlobalTheory.SmGL hiding iwahori
open PositivityTheory.Rg.Tf.Geo (incFin galFin)
open UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
namespace UpperTheory.Gal.InertialTypesAlt.L
section Defs
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ}
def Near (r : ValueGroupWithZero E) (s : Fin n → Eˣ) : Prop := ∀ i, valuation E ((s i : E) - 1) ≤ r
def elemSet (r : ValueGroupWithZero E) (A : Set (Fin n → Eˣ)) : Set (GL (Fin n) E) :=
  {g | ∃ a ∈ ball n r, ∃ b ∈ ball n r, ∃ s ∈ A, g = a * diagT E (Fin n) s * b}
def sgT (σ : E ≃+* E) (u : Fin n → Eˣ) : Fin n → Eˣ := fun i => Units.map (σ : E →* E) (u i)
def Rel (σ : E ≃+* E) (r : ValueGroupWithZero E) (u ρ : Fin n → Eˣ) : Prop := ∃ p s, sgT σ p = p ∧ Near r s ∧ u = ρ * p * s
variable (k : Type) [Field k] [Algebra k E]
def nrmT (t : Fin n → Eˣ) : Fin n → kˣ := fun i => Units.map (Algebra.norm k : E →* k) (t i)
def nrmSet (r : ValueGroupWithZero E) (t : Fin n → Eˣ) : Set (Fin n → kˣ) := {x | ∃ u, Near r u ∧ x = nrmT k (t * u)}
end Defs
def SuppE : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (σ : E ≃+* E) (q : ℕ), Cyc σ q →
    ∀ r : ValueGroupWithZero E, 0 < r → r < 1 → ∀ A : Set (Fin n → Eˣ), (∀ t ∈ A, Strict t) →
    (∀ δ g : GL (Fin n) E, g⁻¹ * δ * sg σ g ∈ elemSet r A → ∃ y, ∃ t ∈ A, ∃ s, Near r s ∧ Strict (t * s) ∧
      y⁻¹ * δ * sg σ y = diagT E (Fin n) (t * s)) ∧
    ∀ (δ y : GL (Fin n) E) (d : Fin n → Eˣ), Strict d → y⁻¹ * δ * sg σ y = diagT E (Fin n) d → ∀ g,
      g⁻¹ * δ * sg σ g ∈ elemSet r A ↔ ∃ u, (∃ t ∈ A, Near r (d * sgT σ u / u / t)) ∧ ∃ κ ∈ ball n r, g = y * diagT E (Fin n) u * κ
def CosetSum : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G), μ.IsHaarMeasure → ∀ K H : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) →
    IsClosed (H : Set G) → (∀ a ∈ H, ∀ b ∈ H, Commute a b) → ∀ ν : Measure H, ν.IsHaarMeasure →
    ∀ (ι : Type) (R : Finset ι) (x : ι → G) (V : Set H) (S : Set G), (∀ i ∈ R, ∀ h : H, h ∈ V ↔ (x i)⁻¹ * h * x i ∈ K) →
      (∀ g, g ∈ S ↔ ∃ i ∈ R, ∃ h ∈ H, ∃ κ ∈ K, g = h * x i * κ) →
      (∀ i ∈ R, ∀ j ∈ R, (∃ h ∈ H, ∃ κ ∈ K, x i = h * x j * κ) → i = j) →
      quotIntegral μ H ν (S.indicator 1) = (((R.card : ℝ) * μ.real K / ν.real V : ℝ) : ℂ)
def OneField : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (σ : E ≃+* E) (q : ℕ), Cyc σ q →
    ∀ r : ValueGroupWithZero E, 0 < r → r < 1 → ∀ [MeasurableSpace (GL (Fin n) E)] [BorelSpace (GL (Fin n) E)] (μ : Measure (GL (Fin n) E)), μ.IsHaarMeasure →
    ∀ A : Set (Fin n → Eˣ), (∀ t ∈ A, Strict t) → ∀ (δ y : GL (Fin n) E) (d : Fin n → Eˣ), Strict d →
      y⁻¹ * δ * sg σ y = diagT E (Fin n) d → ∀ H : Subgroup (GL (Fin n) E), (∀ c, c ∈ H ↔ c⁻¹ * δ * sg σ c = δ) →
    ∀ ν : Measure H, ν.IsHaarMeasure → ∀ R : Finset (Fin n → Eˣ),
      (∀ u, (∃ t ∈ A, Near r (d * sgT σ u / u / t)) ↔ ∃ ρ ∈ R, Rel σ r u ρ) → (∀ ρ ∈ R, ∀ ρ' ∈ R, Rel σ r ρ ρ' → ρ = ρ') →
      quotIntegral μ H ν (fun g => (elemSet r A).indicator 1 (g⁻¹ * δ * sg σ g)) =
        (((R.card : ℝ) * μ.real (ball n r) / ν.real {h : H | y⁻¹ * h * y ∈ ball n r} : ℝ) : ℂ)
def Reps : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (σ : E ≃+* E) (q : ℕ), Cyc σ q →
    ∀ r : ValueGroupWithZero E, 0 < r → r < 1 → ∃ R : Finset (Fin n → Eˣ), R.Nonempty ∧ (∀ u, Near r (sgT σ u / u) ↔ ∃ ρ ∈ R, Rel σ r u ρ) ∧
      (∀ ρ ∈ R, ∀ ρ' ∈ R, Rel σ r ρ ρ' → ρ = ρ') ∧ (∀ a b : Fin n → Eˣ, Near r a → Near r b → Near r (a * b) ∧ Near r a⁻¹) ∧
      ∀ z u ρ : Fin n → Eˣ, Rel σ r (z * u) (z * ρ) ↔ Rel σ r u ρ
def NormOpen : Prop :=
  ∀ (k E : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E] (σ : E ≃ₐ[k] E), (∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) → ∀ r : ValueGroupWithZero E, 0 < r → r < 1 → ∃ r₀ : ValueGroupWithZero k, 0 < r₀ ∧ r₀ < 1 ∧
      ∀ x : kˣ, valuation k ((x : k) - 1) ≤ r₀ → valuation E (algebraMap k E x - 1) ≤ r ∧
        ∃ u : Eˣ, valuation E ((u : E) - 1) ≤ r ∧ (x : k) = Algebra.norm k (u : E)
def NormDiag : Prop :=
  ∀ (k E : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E] (σ : E ≃ₐ[k] E), (∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) → ∀ n : ℕ, (∀ d : Fin n → Eˣ, normGL σ (diagT E (Fin n) d) = incl (diagT k (Fin n) (nrmT k d)) ∧ (Strict d → Strict (nrmT k d)) ∧
        (Strict d → IsRegSemisimple (diagT k (Fin n) (nrmT k d)))) ∧
      (∀ (r : ValueGroupWithZero E) (d t : Fin n → Eˣ),
        (∃ u, Near r (d * sgT (σ : E ≃+* E) u / u / t)) ↔ nrmT k d ∈ nrmSet k r t) ∧
      ∀ r : ValueGroupWithZero E, r < 1 → ∀ t : Fin n → Eˣ, Strict t → (∀ x ∈ nrmSet k r t, Strict x) ∧ IsCompact (nrmSet k r t)
def Align : Prop :=
  ∀ (k E : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E] (σ : E ≃ₐ[k] E), (∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) → ∀ (n : ℕ) (δ h y : GL (Fin n) E) (γ : GL (Fin n) k) (d : Fin n → Eˣ), Strict d → normGL σ δ = h * incl γ * h⁻¹ →
      y⁻¹ * δ * sigmaGL σ y = diagT E (Fin n) d → ∃ y' : GL (Fin n) k, y'⁻¹ * γ * y' = diagT k (Fin n) (nrmT k d) ∧
        ∀ t ∈ Subgroup.centralizer {γ}, y⁻¹ * (h * incl t * h⁻¹) * y = incl (y'⁻¹ * t * y')
def VolRatio : Prop :=
  ∀ (k E : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E] (σ : E ≃ₐ[k] E), (∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) → ∀ (n : ℕ) [MeasurableSpace (GL (Fin n) k)] [BorelSpace (GL (Fin n) k)] (r : ValueGroupWithZero E) (r' : ValueGroupWithZero k),
      0 < r → r < 1 → 0 < r' → r' < 1 → (∀ x : kˣ, valuation k ((x : k) - 1) ≤ r' → valuation E (algebraMap k E x - 1) ≤ r) →
      ∃ j : ℝ, 0 < j ∧ ∀ (γ y : GL (Fin n) k) (x : Fin n → kˣ), Strict x → y⁻¹ * γ * y = diagT k (Fin n) x →
        ∀ ν : Measure (Subgroup.centralizer {γ}), ν.IsHaarMeasure →
          ν.real {t | (incl (y⁻¹ * (t : GL (Fin n) k) * y) : GL (Fin n) E) ∈ ball n r} =
            j * ν.real {t | y⁻¹ * (t : GL (Fin n) k) * y ∈ ball n r'}
def ElemTest : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (r : ValueGroupWithZero E),
    0 < r → r < 1 → ∀ A : Set (Fin n → Eˣ), IsCompact A → IsOpen (elemSet r A) ∧ IsCompact (elemSet r A) ∧
      UpperTheory.ConvolutionTheory.C.Test ((elemSet r A).indicator (1 : GL (Fin n) E → ℂ)) ∧
      (elemSet r A).indicator (1 : GL (Fin n) E → ℂ) ∈ SB (GL (Fin n) E) ∧
      ∀ g ∈ elemSet r A, ∃ t ∈ A, ∃ x : Eˣ, valuation E ((x : E) - 1) ≤ r ∧ GeneralLinearGroup.det g = (∏ i, t i) * x
def ElemLoc : Prop :=
  ∀ (k E : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E] (σ : E ≃ₐ[k] E), (∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) → ∀ (n : ℕ) [MeasurableSpace (GL (Fin n) E)] [BorelSpace (GL (Fin n) E)] [MeasurableSpace (GL (Fin n) k)] [BorelSpace (GL (Fin n) k)]
      (μE : Measure (GL (Fin n) E)) (μk : Measure (GL (Fin n) k)), μE.IsHaarMeasure → μk.IsHaarMeasure →
    ∀ r : ValueGroupWithZero E, 0 < r → r < 1 → ∃ r₀ : ValueGroupWithZero k, 0 < r₀ ∧ r₀ < 1 ∧ ∀ r' ≤ r₀, 0 < r' →
      (∀ x : kˣ, valuation k ((x : k) - 1) ≤ r' → ∃ u : Eˣ, valuation E ((u : E) - 1) ≤ r ∧ (x : k) = Algebra.norm k (u : E)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t : Fin n → Eˣ, Strict t →
        Match σ μE μk ((elemSet r {t}).indicator 1) ((c : ℂ) • (elemSet r' (nrmSet k r t)).indicator 1)
def NormLoc : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime →
    ∀ (v : UpperTheory.ConvolutionTheory.Pl F) (w : PlacesOver E v), (∀ w' : PlacesOver E v, w' = w) →
    ∀ [Algebra (v.adicCompletion F) (w.1.adicCompletion E)] [ValuativeExtension (v.adicCompletion F) (w.1.adicCompletion E)]
      [FiniteDimensional (v.adicCompletion F) (w.1.adicCompletion E)] [IsGalois (v.adicCompletion F) (w.1.adicCompletion E)],
      (∀ x, completionMap v w.1 x = algebraMap _ (w.1.adicCompletion E) x) →
      ∀ η : Formalism.L2.Host.HChar F, IsNormChar E η → ∀ u : (w.1.adicCompletion E)ˣ,
        η.loc v (Units.map (Algebra.norm (v.adicCompletion F) : w.1.adicCompletion E →* v.adicCompletion F) u) = 1
def MatchSmul : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ) (v : UpperTheory.ConvolutionTheory.Pl F) (c : ℂ),
    c ≠ 0 → ∀ (φ : GL (Fin n) (CompletionsOver E v) → ℂ) (f : GL (Fin n) (v.adicCompletion F) → ℂ),
      UpperTheory.ConvolutionTheory.GM.MatchAt σ v 1 φ (c • f) → UpperTheory.ConvolutionTheory.GM.MatchAt σ v c φ f
def ElemPair : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime →
    ∀ (v : UpperTheory.ConvolutionTheory.Pl F) (w : PlacesOver E v), (∀ w' : PlacesOver E v, w' = w) →
    ∀ [Algebra (v.adicCompletion F) (w.1.adicCompletion E)] [ValuativeExtension (v.adicCompletion F) (w.1.adicCompletion E)]
      [FiniteDimensional (v.adicCompletion F) (w.1.adicCompletion E)] [IsGalois (v.adicCompletion F) (w.1.adicCompletion E)],
      (∀ x, completionMap v w.1 x = algebraMap _ (w.1.adicCompletion E) x) →
    ∀ (n : ℕ) (r : ValueGroupWithZero (w.1.adicCompletion E)), 0 < r → r < 1 →
      ∃ r₀ : ValueGroupWithZero (v.adicCompletion F), 0 < r₀ ∧ r₀ < 1 ∧ ∀ r' ≤ r₀, 0 < r' →
      (∀ x : (v.adicCompletion F)ˣ, valuation _ ((x : v.adicCompletion F) - 1) ≤ r' → ∃ u : (w.1.adicCompletion E)ˣ,
        valuation _ ((u : w.1.adicCompletion E) - 1) ≤ r ∧ (x : v.adicCompletion F) = Algebra.norm _ (u : w.1.adicCompletion E)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t : Fin n → (w.1.adicCompletion E)ˣ, Strict t →
        UpperTheory.ConvolutionTheory.C.Test ((elemSet r {t}).indicator (1 : GL (Fin n) (w.1.adicCompletion E) → ℂ)) ∧
        UpperTheory.ConvolutionTheory.C.Test ((elemSet r' (nrmSet (v.adicCompletion F) r t)).indicator (1 : GL (Fin n) (v.adicCompletion F) → ℂ)) ∧
        UpperTheory.ConvolutionTheory.GM.MatchAt σ v c (fun g => (elemSet r {t}).indicator 1 (UpperTheory.ConvolutionTheory.GM.cmp w g))
          ((elemSet r' (nrmSet (v.adicCompletion F) r t)).indicator 1) ∧
        ∀ g ∈ elemSet r' (nrmSet (v.adicCompletion F) r t), g ∈ G.normSet E n v
end UpperTheory.Gal.InertialTypesAlt.L


