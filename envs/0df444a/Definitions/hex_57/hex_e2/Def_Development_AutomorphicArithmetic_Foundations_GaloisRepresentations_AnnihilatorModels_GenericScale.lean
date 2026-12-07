-- Prove2me | Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericScale
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericScale
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:55:48.740349+00:00
-- url     : https://prove2.me/theorems/57e24470-c8aa-5e35-b631-2f4c0f8033e3
-- title:
--   Generic Scale
-- statement:
--   Definitions and structural lemmas for Generic Scale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AnnihilatorModels/GenericScale.lean

import Mathlib
import Definitions.hex_e0.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_DinvExact
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.GalOfCusp TensorProduct Module
namespace UpperTheory.Gal.crystallineComparison
section
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
def σSt (K : FinExt l) : ↥(GK K) → End ℚ_[l] (Bst P) := fun g => (actSt P (g : GQ l)).toLinearMap
def ψSt (f : ℕ) : End ℚ_[l] (Bst P) := (phiSt P).toLinearMap ^ f
def σCr (K : FinExt l) : ↥(GK K) → End ℚ_[l] P.R.B := fun g => (P.actQ (g : GQ l) : P.R.B →ₐ[ℚ_[l]] P.R.B).toLinearMap
def ψCr (f : ℕ) : End ℚ_[l] P.R.B := P.φB.toLinearMap ^ f
end
def BoundSt : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ K LL : FinExt l,
    Bound (σSt P K) ↥LL.1 (finrank ℚ_[l] ↥(K0 K)) ∧ ∀ f g, Commute (σSt P K g) (ψSt P f)
def StOfCr : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (K : FinExt l)
    (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [Module.Finite ℚ_[l] V] (ρ : Representation ℚ_[l] ↥(GK K) V),
    admitted (σCr P K) (finrank ℚ_[l] ↥(K0 K)) ρ → admitted (σSt P K) (finrank ℚ_[l] ↥(K0 K)) ρ ∧
      ∀ (f q n : ℕ) (T : ℕ → End ℚ_[l] V), AnnD (σCr P K) (ψCr P f) q n ρ T → AnnD (σSt P K) (ψSt P f) q n ρ T
def NilWeil : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (O : Type) [CommRing O] [Algebra ℤ_[l] O]
    [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw) (LL : FinExt l)
    (V : Type) [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V] [FiniteDimensional ↥LL.1 V]
    (ρ : Representation ↥LL.1 ↥(GK Bw.Kw) V) (hV : IsPst P ρ), IsSst P ρ → ∀ Q : Polynomial ↥LL.1,
    NilD (σSt P Bw.Kw) (ψSt P (resDeg l w)) ρ Q → ∀ g : ↥(Weil h), deg g = -1 →
      haveI := hV.finite; IsNilpotent (Polynomial.aeval (weilD Bw h P ρ g) Q)
def NilRho : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (O : Type) [CommRing O]
    [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw) (LL : FinExt l)
    (V : Type) [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V] [FiniteDimensional ↥LL.1 V]
    (ρ : Representation ↥LL.1 ↥(GK Bw.Kw) V) (hV : IsPst P ρ) (Q : Polynomial ↥LL.1) (g : ↥(Weil h)),
      haveI := hV.finite
      IsNilpotent (Polynomial.aeval (weilD Bw h P ρ g) Q) →
      IsNilpotent (Polynomial.aeval (wdRho P ι Bw h hj ρ g) (Q.map (ι.toRingHom.comp (algebraMap ↥LL.1 (Om l)))))
def WdModel : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ) (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (O : Type) [CommRing O]
    [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw) (a : ℕ)
    (r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)) (LL : FinExt l) (r' : ↥(Dec (F := E) A) →* GL (Fin a) ↥LL.1),
    IsModel Bw r LL r' → ∀ (hV : IsPst P (Bw.repE LL r')) (g : ↥(Weil h)),
      haveI := hV.finite
      (wdAt P ι Bw h hj r).charPol g = (wdRho P ι Bw h hj (Bw.repE LL r') g).charpoly ∧
        finrank ℂ (WDSpace P ι (Bw.repE LL r')) = a
def DetWD : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (ι : Om l ≃+* ℂ)
    (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (O : Type) [CommRing O]
    [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw) (a : ℕ)
    (r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)) (c : ↥(Dec (F := E) A) →* GL (Fin 1) (Om l)),
    (∀ g, Matrix.GeneralLinearGroup.det (c g) = Matrix.GeneralLinearGroup.det (r g)) → IsCrysAt P Bw r → IsPstAt P Bw c →
    ∀ g : ↥(Weil h), deg g = -1 → ((wdAt P ι Bw h hj r).eig g).prod = ((wdAt P ι Bw h hj c).eig g).prod
def UnrOfGeom : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (x y : WD h), x.unr → y.unr →
    ∀ g : ↥(Weil h), deg g = -1 → x.charPol g = y.charPol g → x = y
def SatGeom : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (a : ℕ) (B : Multiset ℂˣ), (GlobalTheory.RoadU.satWD h a B).unr ∧
    ∀ g : ↥(Weil h), deg g = -1 → (GlobalTheory.RoadU.satWD h a B).charPol g =
      rootPol (B.map fun b => ((normV w : ℕ) : ℂ) ^ (((a : ℂ) - 1) / 2) * (b : ℂ))
def PhiOfNil : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (ι : Om l ≃+* ℂ)
    (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (O : Type) [CommRing O]
    [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw) (a : ℕ)
    (r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)) (LL : FinExt l) (r' : ↥(Dec (F := E) A) →* GL (Fin a) ↥LL.1),
    IsModel Bw r LL r' → Bw.IsCrysE P LL r' → ∀ (Q : Polynomial ↥LL.1), NilD (σSt P Bw.Kw) (ψSt P (resDeg l w)) (Bw.repE LL r') Q →
    ∀ (s : Multiset ℂ) (u : ℂ), u ≠ 0 → s.card = a → GenericMul s →
      Q.map (ι.toRingHom.comp (algebraMap ↥LL.1 (Om l))) = Polynomial.C u * rootPol s →
    ∀ g : ↥(Weil h), deg g = -1 → ((wdAt P ι Bw h hj r).eig g).prod = s.prod → (wdAt P ι Bw h hj r).charPol g = rootPol s
def PhiSat : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (ι : Om l ≃+* ℂ)
    (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (O : Type) [CommRing O]
    [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw) (a : ℕ)
    (r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)) (LL : FinExt l) (r' : ↥(Dec (F := E) A) →* GL (Fin a) ↥LL.1),
    IsModel Bw r LL r' → Bw.IsCrysE P LL r' → ∀ (Q : Polynomial ↥LL.1), NilD (σSt P Bw.Kw) (ψSt P (resDeg l w)) (Bw.repE LL r') Q →
    ∀ (B : Multiset ℂˣ) (u : ℂ), u ≠ 0 → B.card = a → GenericMul B →
      Q.map (ι.toRingHom.comp (algebraMap ↥LL.1 (Om l))) =
        Polynomial.C u * rootPol (B.map fun b => ((normV w : ℕ) : ℂ) ^ (((a : ℂ) - 1) / 2) * (b : ℂ)) →
    ∀ c : ↥(Dec (F := E) A) →* GL (Fin 1) (Om l), (∀ g, Matrix.GeneralLinearGroup.det (c g) = Matrix.GeneralLinearGroup.det (r g)) →
      IsPstAt P Bw c → (∀ g : ↥(Weil h), deg g = -1 → ((wdAt P ι Bw h hj c).eig g).prod =
        (B.map fun b => ((normV w : ℕ) : ℂ) ^ (((a : ℂ) - 1) / 2) * (b : ℂ)).prod) →
    ∀ g : ↥(Weil h), (wdAt P ι Bw h hj r).charPol g = (GlobalTheory.RoadU.satWD h a B).charPol g
def GenericScale : Prop :=
  ∀ (B : Multiset ℂˣ) (z : ℂ), z ≠ 0 → GenericMul B → GenericMul (B.map fun b => z * (b : ℂ))
end UpperTheory.Gal.crystallineComparison


