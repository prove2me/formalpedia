-- Prove2me | Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:05:25.483352+00:00
-- url     : https://prove2.me/theorems/cebeaf38-4603-544e-aaf9-f29025d61ae2
-- title:
--   Iwahori Compatibility Of Chains
-- statement:
--   Definitions and structural lemmas for Iwahori Compatibility Of Chains, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/IwahoriCompatibilityOfChains.lean

import Mathlib
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_c9.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableTrivChar
import Definitions.hex_a1.hex_be.Def_ReciprocityTheory_NeutralLocalFields_GrunwaldWang
import Definitions.hex_c5.hex_b1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_NormVEqPowResF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Pf1.CLGD.K
structure CMExt (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] where
  M : Type
  [fld : Field M]
  [nf : NumberField M]
  [cm : IsCMField M]
  [alg : Algebra E M]
  [algO : Algebra M Ω]
  [tower : IsScalarTower E M Ω]
  [cl : IsAlgClosure M Ω]
attribute [instance] CMExt.fld CMExt.nf CMExt.cm CMExt.alg CMExt.algO CMExt.tower CMExt.cl
def CMExt.self (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] : CMExt E Ω :=
  { M := E }
section
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
def SmoothSub {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w} (V : Subgroup (Weil h)) : Prop :=
  ∃ O : Subgroup (G E Ω), IsOpen (O : Set (G E Ω)) ∧ ∀ σ : Weil h, deg σ = 0 → (σ : G E Ω) ∈ O → σ ∈ V
inductive Chain {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) : Subgroup (Weil h) → Prop
  | top : Chain h ⊤
  | step {U V : Subgroup (Weil h)} : Chain h U → V ≤ U → (V.subgroupOf U).Normal → (V.relIndex U).Prime → SmoothSub V → Chain h V
structure GoodSub (H : Subgroup (G E Ω)) : Prop where
  normal : H.Normal
  isOpen : IsOpen (H : Set (G E Ω))
  cyc : ∃ g : G E Ω, H ⊔ Subgroup.zpowers g = ⊤
  cm : ∀ L : IntermediateField E Ω, H ≤ L.fixingSubgroup → IsCMField L
def TrCond {l a : ℕ} [Fact l.Prime] (r : G E Ω →* GL (Fin a) (Qbar l)) (H : Subgroup (G E Ω)) : Prop :=
  ∀ H₁ H₂ : Subgroup (G E Ω), H ≤ H₁ → H₁ < H₂ → ∃ g ∈ H₂, g ∉ H₁ ∧ (r g : Matrix (Fin a) (Fin a) (Qbar l)).trace ≠ 0
end
section
variable {E : Type} (Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {a : ℕ}
structure IsLift (X : CMExt E Ω) (π : CuspSub E a) (P : CuspSub X.M a) : Prop where
  csd : P.IsCsd
  reg : (CG.mk P).IsRegAlg
  res : ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL (Fin a) (Qbar l)) wt HT
    (r' : G X.M Ω →* GL (Fin a) (Qbar l)) wt' HT', IsGalRepOf π (quadChar E ^ a) ι r wt HT →
    IsGalRepOf P (quadChar X.M ^ a) ι r' wt' HT' → ∃ p : GL (Fin a) (Qbar l), ∀ g, r' g = p * r (resG E g) * p⁻¹
end
def K1 : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (S : Type) [Finite S]
    (v : S → HeightOneSpectrum (𝓞 F)) (A : S → ValuationSubring Ω), Function.Injective v → (∀ s, IsPlaceOver (A s) (v s)) →
    ∀ χ : ∀ s, Dec (F := F) (A s) →* ℂˣ, (∀ s, IsOpen ((χ s).ker : Set (Dec (F := F) (A s)))) →
    ∃ ψ : G F Ω →* ℂˣ, IsOpen (ψ.ker : Set (G F Ω)) ∧ (∀ s (g : Dec (F := F) (A s)), ψ g = χ s g) ∧
      ∀ u : InfinitePlace F, u.IsReal → ∀ c : G F Ω, Neutral.GrunwaldWang.IsComplexConjugationAt u c → ψ c = 1
def FieldStep : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w), IsSplitAt w → ∀ V : Subgroup (Weil h), V.Normal → V.index.Prime →
    SmoothSub V → ∀ N : Subgroup (G E Ω), N.Normal → IsOpen (N : Set (G E Ω)) →
    ∃ H : Subgroup (G E Ω), GoodSub H ∧ H ⊔ N = ⊤ ∧ ∀ σ : Weil h, σ ∈ V ↔ (σ : G E Ω) ∈ H
def CyclicCMExtensionExists : Prop := K1 → FieldStep
def FieldSplit : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (_ : IsPlaceOver A w) (N : Subgroup (G E Ω)), N.Normal → IsOpen (N : Set (G E Ω)) →
    ∃ H : Subgroup (G E Ω), GoodSub H ∧ H ⊔ N = ⊤ ∧ Dec (F := E) A ≤ H ∧
      ∀ X : CMExt E Ω, (resG E (E' := X.M) (Ω := Ω)).range = H → ∀ w' : HeightOneSpectrum (𝓞 X.M), IsPlaceOver A w' → IsSplitAt w'
def SimplePoleRescaling : Prop := K1 → FieldSplit
def ContinuousInvariantCoefficients : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (X : CMExt E Ω),
    ∃ (w' : HeightOneSpectrum (𝓞 X.M)) (h' : IsPlaceOver A w'), (IsSplitAt w → IsSplitAt w') ∧
      (∀ p : ℕ, ((p : ℕ) : 𝓞 X.M) ∈ w'.asIdeal ↔ ((p : ℕ) : 𝓞 E) ∈ w.asIdeal) ∧
      ∀ σ : Weil h, σ ∈ (resW h h').range ↔ (σ : G E Ω) ∈ (resG E (E' := X.M) (Ω := Ω)).range
def KillingPolyConst : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l a : ℕ) [Fact l.Prime], 1 ≤ a →
    ∀ r : G E Ω →* GL (Fin a) (Qbar l), Continuous r →
    ∃ N : Subgroup (G E Ω), N.Normal ∧ IsOpen (N : Set (G E Ω)) ∧ ∀ H : Subgroup (G E Ω), H ⊔ N = ⊤ → TrCond r H
def OneStep : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (a : ℕ), 1 ≤ a →
    ∀ π : CuspSub E a, π.IsCsd → (CG.mk π).IsRegAlg → ∀ X : CMExt E Ω, IsGalois E X.M → (Module.finrank E X.M).Prime →
    ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL (Fin a) (Qbar l)) wt HT,
      IsGalRepOf π (quadChar E ^ a) ι r wt HT →
      (∃ g, g ∉ (resG E (E' := X.M) (Ω := Ω)).range ∧ (r g : Matrix (Fin a) (Fin a) (Qbar l)).trace ≠ 0) →
      ∃ P : CuspSub X.M a, IsLift Ω X π P
def WBC : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M] [IsTotallyComplex F]
    [IsTotallyComplex M], (Module.finrank F M).Prime → ∀ n : ℕ, 1 ≤ n → ∀ π : CuspSub F n,
      (∃ η : HChar F, η ≠ 1 ∧ η ^ Module.finrank F M = 1 ∧
        (∀ᶠ w : HeightOneSpectrum (𝓞 M) in Filter.cofinite, ∀ f : ℕ,
          normV w = normV (w.under (𝓞 F)) ^ f → η.val (w.under (𝓞 F)) ^ f = 1) ∧ (π.twist η).Iso π) ∨
      ∃ P : CuspSub M n,
        (∀ᶠ w : HeightOneSpectrum (𝓞 M) in Filter.cofinite, ∀ f : ℕ, normV w = normV (w.under (𝓞 F)) ^ f →
          ∃ B, (CG.mk π).HasSat (w.under (𝓞 F)) B ∧ (CG.mk P).HasSat w (B.map (· ^ f))) ∧
        ∀ τ m, π.HasInfChar (τ.comp (algebraMap F M)) m → P.HasInfChar τ m
def ContinuationThroughChart : Prop :=
  GlobalTheory.Published.LocalLanglandsGL →
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (a : ℕ), 1 ≤ a →
    ∀ π : CuspSub E a, ∀ X : CMExt E Ω, IsGalois E X.M → (Module.finrank E X.M).Prime →
    ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL (Fin a) (Qbar l)) wt HT,
      IsGalRepOf π (quadChar E ^ a) ι r wt HT → ∀ η : HChar E, η ≠ 1 → η ^ Module.finrank E X.M = 1 →
      (∀ᶠ w : HeightOneSpectrum (𝓞 X.M) in Filter.cofinite, ∀ f : ℕ,
        normV w = normV (w.under (𝓞 E)) ^ f → η.val (w.under (𝓞 E)) ^ f = 1) → (π.twist η).Iso π →
      ∀ g, g ∉ (resG E (E' := X.M) (Ω := Ω)).range → (r g : Matrix (Fin a) (Fin a) (Qbar l)).trace = 0
def WeakLift {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsTotallyComplex F]
    [IsTotallyComplex M] {n : ℕ} (π : CuspSub F n) (P : CuspSub M n) : Prop :=
  ∀ᶠ w : HeightOneSpectrum (𝓞 M) in Filter.cofinite, ∀ f : ℕ, normV w = normV (w.under (𝓞 F)) ^ f →
    ∃ B, (CG.mk π).HasSat (w.under (𝓞 F)) B ∧ (CG.mk P).HasSat w (B.map (· ^ f))
def InfinitePlaceStep : Prop :=
  GlobalTheory.Published.JacquetShalikaRigidity →
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (a : ℕ), 1 ≤ a →
    ∀ (π : CuspSub E a) (X : CMExt E Ω) (P : CuspSub X.M a),
      (π.IsCsd → WeakLift π P → P.IsCsd) ∧
      ((CG.mk π).IsRegAlg → (∀ τ m, π.HasInfChar (τ.comp (algebraMap E X.M)) m → P.HasInfChar τ m) → (CG.mk P).IsRegAlg)
def FinitePlaceStep : Prop :=
  GlobalTheory.Published.LocalLanglandsGL →
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (a : ℕ), 1 ≤ a →
    ∀ (π : CuspSub E a) (X : CMExt E Ω) (P : CuspSub X.M a), WeakLift π P →
    ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL (Fin a) (Qbar l)) wt HT
      (r' : G X.M Ω →* GL (Fin a) (Qbar l)) wt' HT', IsGalRepOf π (quadChar E ^ a) ι r wt HT →
      IsGalRepOf P (quadChar X.M ^ a) ι r' wt' HT' → ∃ p : GL (Fin a) (Qbar l), ∀ g, r' g = p * r (resG E g) * p⁻¹
def Tower : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (a : ℕ), 1 ≤ a →
    ∀ π : CuspSub E a, π.IsCsd → (CG.mk π).IsRegAlg →
    ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL (Fin a) (Qbar l)) wt HT,
      IsGalRepOf π (quadChar E ^ a) ι r wt HT → ∀ H : Subgroup (G E Ω), GoodSub H → TrCond r H →
      ∃ (X : CMExt E Ω) (P : CuspSub X.M a), (resG E (E' := X.M) (Ω := Ω)).range = H ∧ IsLift Ω X π P
def LocalHeckeAlgebra : Prop := GlobalTheory.Published.GaloisRepOfPolarizedCuspidal → GlobalTheory.Published.LocalLanglandsGL → OneStep → Tower
def ChainLift : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (a : ℕ), 1 ≤ a →
    ∀ π : CuspSub E a, π.IsCsd → (CG.mk π).IsRegAlg → ∀ (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
      (U : Subgroup (Weil h)), Chain h U →
      ∃ (X : CMExt E Ω) (P : CuspSub X.M a) (w' : HeightOneSpectrum (𝓞 X.M)) (h' : IsPlaceOver A w'),
        (resW h h').range = U ∧ IsSplitAt w' ∧ IsLift Ω X π P
def WeakLiftRestriction : Prop := GlobalTheory.Published.GaloisRepOfPolarizedCuspidal → FieldStep → FieldSplit → ContinuousInvariantCoefficients → KillingPolyConst → Tower → ChainLift
def K5 : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (X : CMExt E Ω) (l a : ℕ) [Fact l.Prime]
    (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL (Fin a) (Qbar l)), Continuous r → ∀ (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (w' : HeightOneSpectrum (𝓞 X.M)) (h' : IsPlaceOver A w'),
    ((l : ℕ) : 𝓞 E) ∉ w.asIdeal → ∀ x : WD h, IsWDOf ι r x → IsWDOf ι (r.comp (resG E (E' := X.M))) (WD.res h h' x)
def K6 : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (X : CMExt E Ω) (l a : ℕ) [Fact l.Prime]
    (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL (Fin a) (Qbar l)), Continuous r →
    ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (w' : HeightOneSpectrum (𝓞 X.M)) (h' : IsPlaceOver A w')
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Pst.Induces Bw),
    IsPstAt P Bw (r.comp (Dec (F := E) A).subtype) →
    ∃ (O' : Type) (_ : CommRing O') (_ : Algebra ℤ_[l] O') (_ : TopologicalSpace O')
      (Bw' : LocBridge l X.M Ω (Dec (F := X.M) A) O') (hj' : Pst.Induces Bw'),
      IsPstAt P Bw' ((r.comp (resG E (E' := X.M))).comp (Dec (F := X.M) A).subtype) ∧
      wdAt P ι Bw' h' hj' ((r.comp (resG E (E' := X.M))).comp (Dec (F := X.M) A).subtype) =
        WD.res h h' (wdAt P ι Bw h hj (r.comp (Dec (F := E) A).subtype))
def K7 : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (rc : IrrGL (w.adicCompletion E) → WD h), IsRec h rc →
    ∀ (a : ℕ) (σ : SmIrr (GL (Fin a) (w.adicCompletion E))),
      (∀ t : Weil h, deg t = 0 → (rc (algNorm σ)).charPol t = (X - 1) ^ a) →
      PRep.fixed σ.ρ (SmGL.iwahori (w.adicCompletion E) (Fin a)) ≠ ⊥
def Main : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 1 ≤ a → ∀ π : CuspSub E a, π.IsCsd → (CG.mk π).IsRegAlg →
    ∀ (r : G E Ω →* GL (Fin a) (Qbar l)) (wt : ℤ) (HT : (E →+* Qbar l) → Multiset ℤ),
      IsGalRepOf π (quadChar E ^ a) ι r wt HT →
    ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (w : HeightOneSpectrum (𝓞 E)), w ∈ placesOver E l → ∀ (A : ValuationSubring Ω) (h : IsPlaceOver A w)
      (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
      (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Pst.Induces Bw)
      (σ : SmIrr (GL (Fin a) (w.adicCompletion E))), π.IsLocComp w σ →
      ∀ rc : IrrGL (w.adicCompletion E) → WD h, IsRec h rc →
      ∀ U : Subgroup (Weil h), Chain h U → (∀ t ∈ U, deg t = 0 → (rc (algNorm σ)).charPol t = (X - 1) ^ a) →
        ∃ (X : CMExt E Ω) (w' : HeightOneSpectrum (𝓞 X.M)) (h' : IsPlaceOver A w'), (resW h h').range = U ∧
          WD.res h h' (wdAt P ι Bw h hj (r.comp (Dec (F := E) A).subtype)) = WD.res h h' (rc (algNorm σ))
def IwahoriLocalGlobal : Prop :=
  GlobalTheory.Published.GaloisRepOfPolarizedCuspidal → GlobalTheory.Published.DeRhamPotSemistable → GlobalTheory.Published.LocalLanglandsGL →
    ContinuousInvariantCoefficients → ChainLift → K5 → K6 → K7 → Main
def K9 : Prop := GlobalTheory.Published.DeRhamPotSemistable → Main → LocalGlobalAboveLAlt.IwahoriBaseChange
end PositivityTheory.Pf1.CLGD.K
end


