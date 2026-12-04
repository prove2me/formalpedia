-- Prove2me | Definitions.hex_81.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_JointApproxOfMem
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ClosedPhiFunctoriality_JointApproxOfMem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:45:03.706375+00:00
-- url     : https://prove2.me/theorems/81e5e12c-bd04-5fdb-ab79-9b3ec3d0b34f
-- title:
--   Joint Approx Of Mem
-- statement:
--   Definitions and structural lemmas for Joint Approx Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ClosedPhiFunctoriality/JointApproxOfMem.lean

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_97.hex_fe.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_ClosedAtLConclusionOfMem
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
import Theorems.hex_83.hex_60.Thm_GlobalTheory_GalOfCusp_IsAttached_frob
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong GlobalTheory.WeilDeligne Matrix
open scoped Formalism.Per NNReal
namespace UpperTheory.Gal.ClosedPhiFromClosedTrace
def JointApprox {k Γ : Type} [NormedField k] [Group Γ] {a : ℕ} (r : Γ →* GL (Fin a) k) (C : Set (Γ →* GL (Fin a) k))
    (p : (Γ →* GL (Fin a) k) → k) (θ : k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (s : Finset (Γ →* GL (Fin a) k)) (c : (Γ →* GL (Fin a) k) → k), (s : Set (Γ →* GL (Fin a) k)) ⊆ C ∧
    (∀ g : Γ, ‖trc r g - ∑ ρ ∈ s, c ρ * trc ρ g‖ ≤ ε) ∧ ‖θ - ∑ ρ ∈ s, c ρ * p ρ‖ ≤ ε
variable {l : ℕ} [Fact l.Prime]
def wdTr (P : LocPrime l) (ι : Om l ≃+* ℂ) {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
    (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {a : ℕ}
    (r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)) (g : ↥(Weil h)) : Om l :=
  ι.symm (-((wdAt P ι Bw h hj r).charPol g).nextCoeff)
def ClosedPhi : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Om l ≃+* ℂ)
    (a : ℕ), 1 ≤ a → ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
      (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw)
      (J : (E →+* Om l) → Multiset ℤ) (r : Formalism.ConjugateSelfDual.G E Ω →* GL (Fin a) (Om l)), Continuous r → IsSSRep r →
    ∀ (C : Set (Formalism.ConjugateSelfDual.G E Ω →* GL (Fin a) (Om l))) (g : ↥(Weil h)), deg g ≤ 0 → ∀ θ : Om l,
      JointApprox r C (fun ρ => wdTr P ι Bw h hj (ρ.comp (Dec (F := E) A).subtype) g) θ →
      (∀ ρ ∈ C, Continuous ρ ∧ GlobalTheory.GalOfCusp.IsSstAt P Bw (ρ.comp (Dec (F := E) A).subtype) ∧ IsCrysAt P Bw (ρ.comp (Dec (F := E) A).subtype) ∧
        ∀ (τ : E →+* Om l) (LL' : FinExt l) (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL'.1), IsInduced Bw τ τ' →
          IsJumpsAt P Bw (ρ.comp (Dec (F := E) A).subtype) τ (J τ)) →
      wdTr P ι Bw h hj (r.comp (Dec (F := E) A).subtype) g = θ
def PolyOfTr : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω) (h : IsPlaceOver A w) (a : ℕ) (X Y : WD h), X.unr → Y.unr →
    X.lpDim = a → Y.lpDim = a → ∀ F : ↥(Weil h), deg F = -1 →
    (∀ j : ℕ, 1 ≤ j → j ≤ a → (X.charPol (F ^ j)).nextCoeff = (Y.charPol (F ^ j)).nextCoeff) →
    ∀ g : ↥(Weil h), X.charPol g = Y.charPol g
abbrev iA (l : ℕ) [Fact l.Prime] : Ainf l →+* Per.Acris l := algebraMap (Ainf l) (Per.Acris l)
abbrev iB (l : ℕ) [Fact l.Prime] : Per.Acris l →+* Per.Bcris l := algebraMap (Per.Acris l) (Per.Bcris l)
def zC (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* Per.Acris l := (iA l).comp (Per.zA l)
def fI (l : ℕ) [Fact l.Prime] : Ainf l →+* Per.Acris l := (iA l).comp WittVector.frobenius
variable {K : FinExt l}
def uC (bk : BK K) : Per.Acris l := ((iA l).comp bk.ev) X
def fA (bk : BK K) : bk.S →+* Per.Acris l := ((iA l).comp bk.ev).comp (frobS l bk.a)
def f0 (bk : BK K) : bk.S →+* Per.Acris l := (fA bk).comp ((PowerSeries.C).comp PowerSeries.constantCoeff)
structure IsSecQ (bk : BK K) (N k : ℕ) {d : ℕ} (A : Matrix (Fin d) (Fin d) bk.S) (Q Q' : Matrix (Fin d) (Fin d) (Per.Acris l)) : Prop where
  mul : Q * Q' = (l : Per.Acris l) ^ (2 * k) • (1 : Matrix (Fin d) (Fin d) (Per.Acris l))
  mod : ∀ i j, uC bk ∣ (Q - (l : Per.Acris l) ^ k • (1 : Matrix (Fin d) (Fin d) (Per.Acris l))) i j
  mod' : ∀ i j, uC bk ∣ (Q' - (l : Per.Acris l) ^ k • (1 : Matrix (Fin d) (Fin d) (Per.Acris l))) i j
  frob : fA bk bk.E ^ N • (Q * A.map (f0 bk)) = f0 bk bk.E ^ N • (A.map (fA bk) * Q.map (phiA l))
structure IsPerU {d : ℕ} (ρ : ↥(GK K) →* GL (Fin d) ℤ_[l]) (U : Matrix (Fin d) (Fin d) (Per.Bcris l)) : Prop where
  unit : IsUnit U
  inv : ∀ g : ↥(GK K), (ρ g).val.map (Per.zB l) * U.map (Per.σB (g : GQ l)) = U
def IsOp {d : ℕ} (ρ : ↥(GK K) →* GL (Fin d) ℤ_[l]) (n : ℕ) (s : Per.Bcris l) (V : Matrix (Fin d) (Fin d) (Per.Bcris l)) : Prop :=
  ∃ U, IsPerU ρ U ∧ V * U = s • U.map ⇑(Per.φB l ^ n)
def FixUr (K : FinExt l) (n : ℕ) : Prop := ∀ c : ↥(MaximalUnramifiedExtension l), (c : Om l) ∈ K.1 → (frobUr l ^ n) c = c
def IsTr {B : Type} [CommRing B] (u : ↥(MaximalUnramifiedExtension l) →+* B) (s : B) {n : Type} [Fintype n] (v : n → B) (t : n → Om l) (p : Om l) : Prop :=
  ∀ lam : Om l →ₗ[↥(MaximalUnramifiedExtension l)] ↥(MaximalUnramifiedExtension l), ∑ i, v i * u (lam (t i)) = s * u (lam p)
def uB {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) : ↥(MaximalUnramifiedExtension l) →+* Per.Bcris l :=
  T.eB.toRingHom.comp (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B)
abbrev OB (P : LocPrime l) : Type := Om l ⊗[↥(MaximalUnramifiedExtension l)] Bst P
def IsCoord (P : LocPrime l) (L : FinExt l) {a : ℕ} (ψ : (Fin a → ↥L.1) ⊗[ℚ_[l]] Bst P →+ (Fin a → OB P)) : Prop :=
  ∀ (v : Fin a → ↥L.1) (b : Bst P) (i : Fin a), ψ (v ⊗ₜ b) i = ((v i : ↥L.1) : Om l) ⊗ₜ b
end UpperTheory.Gal.ClosedPhiFromClosedTrace
end


