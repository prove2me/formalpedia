-- Prove2me | Definitions.hex_f5.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_EqOneOfMemLev
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TwistedAutomorphicForms_EqOneOfMemLev
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T13:08:45.698017+00:00
-- url     : https://prove2.me/theorems/f5f779e1-8c78-5d51-a045-aad1c921a08c
-- title:
--   Eq One Of Mem Lev
-- statement:
--   Definitions and structural lemmas for Eq One Of Mem Lev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TwistedAutomorphicForms/EqOneOfMemLev.lean

import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_67.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatHeckeCharacterTrivialCongruentUnits
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFFiniteIdeleUpToExtension
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_b4.hex_2e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_HeckeCharacterChoice_ExtAlg
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_b4.hex_66.Thm_Formalism_L2_SG_Pf_NcVal_TrW_mul_mem
import Theorems.hex_03.hex_e1.Thm_Formalism_L2_SG_Pf_NcVal_TrW_one_mem
import Theorems.hex_41.hex_26.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_mul_mem
import Theorems.hex_c5.hex_be.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_one_mem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_00.hex_df.Thm_Formalism_UG_Final_SplitIso
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_15.hex_2e.Thm_GlobalTheory_ClassMin_map_add_le
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_7f.hex_c4.Thm_P2M_Formalism_L2_SG_Pf_LatDictZ_Z5_inv_mem__9e66ed3d663d
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_fe.hex_c6.Thm_PI_ScRefExists_ApP_inv_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_14.hex_0f.Thm_WlocSk_Grp_inv_mem
import Theorems.hex_1a.hex_c9.Thm_WlocSk_Grp_mul_inv
import Theorems.hex_ef.hex_df.Thm_WlocSk_Grp_mul_mem
import Theorems.hex_c0.hex_26.Thm_WlocSk_Grp_one_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap adeleMap finiteCompletionMap)
open GlobalTheory.Mem.Chr (unitIdl)
namespace UpperTheory.V.Af.Tw
def lev (K : Type) [Field K] [NumberField K] (N : ℕ) : Subgroup (Ideles K) where
  carrier := {a | a ∈ GlobalTheory.Mem.Chr.unitIdl K ∧ ∀ v : HeightOneSpectrum (𝓞 K),
    Valued.v ((a : AdeleRing (𝓞 K) K).2 v - 1) ≤ Valued.v (N : v.adicCompletion K)}
  one_mem' := ⟨one_mem _, fun v => by
    show Valued.v ((1 : v.adicCompletion K) - 1) ≤ _
    rw [sub_self, map_zero]
    exact zero_le⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun v => by
    show Valued.v ((a : AdeleRing (𝓞 K) K).2 v * (b : AdeleRing (𝓞 K) K).2 v - 1) ≤ _
    have e : (a : AdeleRing (𝓞 K) K).2 v * (b : AdeleRing (𝓞 K) K).2 v - 1 =
        (a : AdeleRing (𝓞 K) K).2 v * ((b : AdeleRing (𝓞 K) K).2 v - 1) + ((a : AdeleRing (𝓞 K) K).2 v - 1) := by ring
    rw [e]
    refine Valuation.map_add_le _ ?_ (ha.2 v)
    rw [map_mul, ha.1 v, one_mul]
    exact hb.2 v⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun v => by
    have h : (a : AdeleRing (𝓞 K) K).2 v * ((a⁻¹ : Ideles K) : AdeleRing (𝓞 K) K).2 v = 1 :=
      congrArg (fun z : AdeleRing (𝓞 K) K => z.2 v) a.mul_inv
    have e : (a : AdeleRing (𝓞 K) K).2 v * (((a⁻¹ : Ideles K) : AdeleRing (𝓞 K) K).2 v - 1) =
        -((a : AdeleRing (𝓞 K) K).2 v - 1) := by linear_combination h
    have h2 := congrArg (Valued.v : Valuation (v.adicCompletion K) _) e
    rw [map_mul, ha.1 v, one_mul, Valuation.map_neg] at h2
    rw [h2]
    exact ha.2 v⟩
def Unr {F : Type} (L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 F) = v → (w.under (𝓞 F)).asIdeal.ramificationIdx' w.asIdeal = 1
def IsType (F : Type) {L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (l : ℕ)
    (Φ : Set (HeightOneSpectrum (𝓞 L))) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 L), ((l : ℕ) : 𝓞 L) ∈ w.asIdeal →
    ∃ w' : HeightOneSpectrum (𝓞 L), w' ≠ w ∧ w'.under (𝓞 F) = w.under (𝓞 F) ∧ (w ∈ Φ ↔ w' ∉ Φ)
def Glue : Prop :=
  ∀ (I J K B : Type) [CommGroup I] [CommGroup J] [CommGroup K] [CommGroup B], KStar.Choice.IsDiv B →
    ∀ (i : J →* I) (d : K →* I) (c : I →* I) (σ : K →* K) (U V : Subgroup I) (N : J →* B) (g : I →* B) (n M l : ℕ),
      0 < M → l.Prime → (∀ a, c (i a) = i a) → (∀ x, c (d x) = d (σ x)) → (∀ u ∈ U, c u ∈ U) →
      (∀ a, i a ∈ U → g (i a) = N a) → (∀ x, σ x = x → ∃ a, i a = d x ∧ N a = 1) →
      (∀ x, d (σ x / x) ∈ U → (σ x / x) ^ n = 1) → (∀ x, d (σ x / x) ∈ V → σ x = x) → (∀ u ∈ U, u ^ M ∈ V) →
      ∃ ψ θ : I →* B, (∀ a, ψ (i a) = N a) ∧ (∀ x, ψ (d x) = 1) ∧ (∀ u ∈ U, ψ u = g u * θ (u / c u)) ∧
        (∀ u ∈ V, θ u = 1) ∧ ∃ k : ℕ, 0 < k ∧ (n.Coprime l → k.Coprime l) ∧ ∀ u ∈ U, θ u ^ k = 1
def LevPow : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), N ≠ 0 → ∃ M : ℕ, 0 < M ∧ ∀ u ∈ unitIdl K, u ^ M ∈ lev K N
def Kron : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ n : ℕ,
    (∀ l : ℕ, l.Prime → (¬ ∃ ζ : K, IsPrimitiveRoot ζ l) → n.Coprime l) ∧
    ∀ y : Kˣ, diagUnits K y ∈ unitIdl K → (∀ φ : K →+* ℂ, ‖φ y‖ = 1) → y ^ n = 1
def SplitIso : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L], Module.finrank F L = 2 →
    ∀ w w' : HeightOneSpectrum (𝓞 L), w' ≠ w → w'.under (𝓞 F) = w.under (𝓞 F) →
      ∃ r : w.adicCompletion L →+* (w.under (𝓞 F)).adicCompletion F, Continuous r ∧
        ∀ x, r (finiteCompletionMap F L w x) = x
def PhiPart : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L], Module.finrank F L = 2 →
    ∀ (l : ℕ), l ≠ 0 → ∀ Φ : Set (HeightOneSpectrum (𝓞 L)), IsType F l Φ →
      ∃ p : Ideles L →* Ideles F, Continuous p ∧
        (∀ (a : Ideles F) (v : HeightOneSpectrum (𝓞 F)), ((l : ℕ) : 𝓞 F) ∈ v.asIdeal →
          (p (ideleMap F L a)).val.2 v = a.val.2 v) ∧
        (∀ (x : Ideles L) (v : HeightOneSpectrum (𝓞 F)), ((l : ℕ) : 𝓞 F) ∉ v.asIdeal → (p x).val.2 v = 1) ∧
        ∀ x : Ideles L, (∀ w : HeightOneSpectrum (𝓞 L), ((l : ℕ) : 𝓞 L) ∈ w.asIdeal → w ∈ Φ → x.val.2 w = 1) → p x = 1
def AwayTriv : Prop :=
  ∀ (F B : Type) [Field F] [NumberField F] [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    (N : Ideles F →* B) (S : Set (HeightOneSpectrum (𝓞 F))), Continuous N → (∀ z : Ideles F, z.val.2 = 1 → N z = 1) →
    (∀ v, v ∉ S → ∀ x, IsUnitAt v x → N (localIdele F v x) = 1) →
    ∀ b : Ideles F, (∀ v, v ∉ S → Valued.v (b.val.2 v) = 1) → (∀ v ∈ S, b.val.2 v = 1) → N b = 1
def IdeleExt : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [IsCMField L] [Algebra F L], IsTotallyReal F →
    Module.finrank F L = 2 → ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ Φ : Set (HeightOneSpectrum (𝓞 L)), IsType F l Φ →
    ∀ N : Ideles F →* (Qbar l)ˣ, Continuous N → (∀ k, N (diagUnits F k) = 1) → (∀ z : Ideles F, z.val.2 = 1 → N z = 1) →
      (∀ v : HeightOneSpectrum (𝓞 F), ((l : ℕ) : 𝓞 F) ∉ v.asIdeal → ∀ x, IsUnitAt v x → N (localIdele F v x) = 1) →
      ∃ ψ : Ideles L →* (Qbar l)ˣ, Continuous ψ ∧ (∀ a, ψ (ideleMap F L a) = N a) ∧ (∀ k, ψ (diagUnits L k) = 1) ∧
        (∀ z : Ideles L, z.val.2 = 1 → ψ z = 1) ∧
        ∃ k : ℕ, 0 < k ∧ ((¬ ∃ ζ : L, IsPrimitiveRoot ζ l) → k.Coprime l) ∧
          ∀ (w : HeightOneSpectrum (𝓞 L)) (x : (w.adicCompletion L)ˣ), IsUnitAt w x →
            (((l : ℕ) : 𝓞 L) ∉ w.asIdeal → ψ (localIdele L w x) = 1) ∧ (w ∉ Φ → ψ (localIdele L w x) ^ k = 1)
def InfTriv : Prop :=
  ∀ (F Ω B : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] [T2Space B] (art : Ideles F →* Gab F Ω), IsGlobalArtin art → ∀ ν : G F Ω →* B, Continuous ν →
    (∀ c, IsConjEl c → ν c = 1) → ∀ (z : Ideles F) (σ : G F Ω), z.val.2 = 1 → art z = toAb F Ω σ → ν σ = 1
def Descend : Prop :=
  ∀ (F Ω B : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] [T2Space B] (art : Ideles F →* Gab F Ω), IsGlobalArtin art → ∀ ψ : Ideles F →* B, Continuous ψ →
    (∀ k, ψ (diagUnits F k) = 1) → (∀ z : Ideles F, z.val.2 = 1 → ψ z = 1) →
    ∃ κ : G F Ω →* B, Continuous κ ∧ ∀ (x : Ideles F) (σ : G F Ω), art x = toAb F Ω σ → κ σ = ψ x
def UniExp : Prop :=
  ∀ (F Ω B : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [CommGroup B] [TopologicalSpace B]
    [IsTopologicalGroup B] [T2Space B] (art : Ideles F →* Gab F Ω), IsGlobalArtin art → ∀ (l : ℕ), l ≠ 0 →
    ∀ χ : G F Ω →* B, Continuous χ →
    (∀ (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω), IsPlaceOver A v → ((l : ℕ) : 𝓞 F) ∈ v.asIdeal →
      ∃ k : ℕ, k.Coprime l ∧ ∀ s ∈ Ine (F := F) A, χ s ^ k = 1) →
    ∃ k : ℕ, k.Coprime l ∧ ∀ (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω), IsPlaceOver A v →
      ((l : ℕ) : 𝓞 F) ∈ v.asIdeal → ∀ s ∈ Ine (F := F) A, χ s ^ k = 1
def ResOpen : Prop :=
  ∀ (F L Ω : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F L Ω] [IsAlgClosure F Ω] [IsAlgClosure L Ω],
    Topology.IsOpenEmbedding (resG F L Ω) ∧ (resG F L Ω).range.index = Module.finrank F L
def VerGroup : Prop :=
  ∀ (H Γ B : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] (r : H →* Γ), Topology.IsOpenEmbedding r → r.range.index = 2 →
    ∀ κ : H →* B, Continuous κ → ∃ ν : Γ →* B, Continuous ν ∧ ∀ g : Γ, g ∉ r.range →
      (∀ s s' : H, r s' = g * r s * g⁻¹ → κ s * κ s' = ν (r s)) ∧ ∀ t : H, r t = g * g → κ t = ν g
def ConjPlace : Prop :=
  ∀ (F L Ω : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F L Ω] [IsAlgClosure F Ω] [IsAlgClosure L Ω], Module.finrank F L = 2 →
    ∀ g : G F Ω, g ∉ (resG F L Ω).range → ∀ (w w' : HeightOneSpectrum (𝓞 L)) (A : ValuationSubring Ω), IsPlaceOver A w →
      w' ≠ w → w'.under (𝓞 F) = w.under (𝓞 F) → ∃ A' : ValuationSubring Ω, IsPlaceOver A' w' ∧
        ∀ s s' : G L Ω, resG F L Ω s' = g * resG F L Ω s * g⁻¹ →
          (s ∈ Ine (F := L) A → s' ∈ Ine (F := L) A') ∧ ∀ q : ℕ, IsFrob A q s → IsFrob A' q s'
def UnrAE : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, Unr L v
def LocProd : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (v : HeightOneSpectrum (𝓞 F))
    (x : (v.adicCompletion F)ˣ), ∃ y : ∀ w : HeightOneSpectrum (𝓞 L), (w.adicCompletion L)ˣ,
      ideleMap F L (localIdele F v x) = ∏ w ∈ aboveF (L := L) F v, localIdele L w (y w) ∧
      (Unr L v → IsUnifAt v x → ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 F) = v → IsUnifAt w (y w))
def FrobSplit : Prop :=
  ∀ (F L Ω : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F L Ω] [IsAlgClosure F Ω] [IsAlgClosure L Ω], Module.finrank F L = 2 →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω), Unr L v → IsPlaceOver A v →
      ∀ s : G L Ω, IsFrob A (normV v) (resG F L Ω s) → ∃ w w' : HeightOneSpectrum (𝓞 L), w' ≠ w ∧
        (∀ u : HeightOneSpectrum (𝓞 L), u.under (𝓞 F) = v ↔ u = w ∨ u = w') ∧ IsPlaceOver A w ∧
        normV w = normV v ∧ normV w' = normV v
def FrobInert : Prop :=
  ∀ (F L Ω : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F L Ω] [IsAlgClosure F Ω] [IsAlgClosure L Ω], Module.finrank F L = 2 →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω), Unr L v → IsPlaceOver A v →
      ∀ σ : G F Ω, IsFrob A (normV v) σ → σ ∉ (resG F L Ω).range → ∃ w : HeightOneSpectrum (𝓞 L),
        (∀ u : HeightOneSpectrum (𝓞 L), u.under (𝓞 F) = v ↔ u = w) ∧ IsPlaceOver A w ∧
        ∀ t : G L Ω, resG F L Ω t = σ * σ → IsFrob A (normV w) t
def VerArt : Prop :=
  ∀ (F L Ω B : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω] [Algebra F L] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F L Ω] [IsAlgClosure F Ω] [IsAlgClosure L Ω] [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [T2Space B], Module.finrank F L = 2 → ∀ (art : Ideles F →* Gab F Ω) (artL : Ideles L →* Gab L Ω), IsGlobalArtin art →
    IsGlobalArtin artL → ∀ (κ : G L Ω →* B) (ν : G F Ω →* B), Continuous κ → Continuous ν →
    (∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∀ (w : HeightOneSpectrum (𝓞 L)) (A : ValuationSubring Ω),
      w.under (𝓞 F) = v → IsPlaceOver A w → ∀ s ∈ Ine (F := L) A, κ s = 1) →
    (∀ (a : Ideles F) (σ : G F Ω) (τ : G L Ω), art a = toAb F Ω σ → artL (ideleMap F L a) = toAb L Ω τ → κ τ = ν σ) →
    VerEq κ ν
end UpperTheory.V.Af.Tw


