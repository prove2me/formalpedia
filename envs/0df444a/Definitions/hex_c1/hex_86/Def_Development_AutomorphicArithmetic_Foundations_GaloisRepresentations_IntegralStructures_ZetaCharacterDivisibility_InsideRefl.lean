-- Prove2me | Definitions.hex_c1.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_InsideRefl
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_InsideRefl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:29:11.593816+00:00
-- url     : https://prove2.me/theorems/c18627fd-48ef-54ad-8859-2a31d40b4508
-- title:
--   Inside Refl
-- statement:
--   Definitions and structural lemmas for Inside Refl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/ZetaCharacterDivisibility/InsideRefl.lean

import Mathlib
import Definitions.hex_bf.hex_57.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DivisionOfDeterminantCharacter
import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LimWPhi
import Definitions.hex_ee.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_RowDefOfOdd
import Definitions.hex_8a.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_GenericMulOfProd
import Definitions.hex_d6.hex_f6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_StGalW
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RoadWGeo
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.Gal.TP.Sub (Cl Above unrPol)
open UpperTheory.Gal.crystallineComparison (GenericMul rootPol)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Gal.Int.Div
section Alg
variable {Γ k : Type} [Group Γ] [Field k] {a d : ℕ}
def Inside (r : Γ →* GL (Fin a) k) (ρ : Γ →* GL (Fin d) k) : Prop :=
  ∃ A : Matrix (Fin d) (Fin a) k, A.rank = a ∧ ∀ g : Γ, (ρ g : Matrix (Fin d) (Fin d) k) * A = A * (r g : Matrix (Fin a) (Fin a) k)
def Covers (r : Γ →* GL (Fin a) k) (ρ : Γ →* GL (Fin d) k) : Prop :=
  ∃ (m : ℕ) (B : Matrix (Fin a × Fin m) (Fin d) k), B.rank = d ∧
    ∀ g : Γ, Matrix.kronecker (r g : Matrix (Fin a) (Fin a) k) (1 : Matrix (Fin m) (Fin m) k) * B = B * (ρ g : Matrix (Fin d) (Fin d) k)
end Alg
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime] {a dd : ℕ}
def CrysAt (r : G E Ω →* GL (Fin a) (Qbar l)) (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (A : ValuationSubring Ω), IsPlaceOver A w →
    ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O), Induces Bw →
    IsCrysAt P Bw (r.comp (Dec (F := E) A).subtype)
def PhiPol (ι : Qbar l ≃+* ℂ) (r : G E Ω →* GL (Fin a) (Qbar l)) (w : HeightOneSpectrum (𝓞 E)) (B : Multiset ℂˣ) : Prop :=
  ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw),
    ∀ g : Weil h, (wdAt P ι Bw h hj (r.comp (Dec (F := E) A).subtype)).charPol g = (GlobalTheory.RoadU.satWD h a B).charPol g
def PhiKilled (ι : Qbar l ≃+* ℂ) (ρ : G E Ω →* GL (Fin dd) (Qbar l)) (w : HeightOneSpectrum (𝓞 E)) (a : ℕ) (B : Multiset ℂˣ) : Prop :=
  ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw),
    IsCrysAt P Bw (ρ.comp (Dec (F := E) A).subtype) ∧ ∃ g : Weil h, deg g = -1 ∧ ∃ m : ℕ,
      (wdAt P ι Bw h hj (ρ.comp (Dec (F := E) A).subtype)).charPol g ∣ ((GlobalTheory.RoadU.satWD h a B).charPol g) ^ m
def HTRichEx (ρ : G E Ω →* GL (Fin dd) (Qbar l)) (a : ℕ) : Prop :=
  ∃ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) ∧
    ∃ (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), ((l : ℕ) : 𝓞 E) ∈ w.asIdeal ∧ IsPlaceOver A w ∧
    ∃ (O : Type) (_ : CommRing O) (_ : Algebra ℤ_[l] O) (_ : TopologicalSpace O)
      (Bw : LocBridge l E Ω (Dec (F := E) A) O), Induces Bw ∧
    ∃ (τ : E →+* Qbar l) (J : Multiset ℤ), IsJumpsAt P Bw (ρ.comp (Dec (F := E) A).subtype) τ J ∧
      ∃ J₀ : Finset ℤ, J₀.card = a ∧ (∀ j ∈ J₀, j ∈ J) ∧ Lacunary J₀
variable [IsCMField E]
def JumpsOcc (U : Submodule ℂ (UA E a → ℂ)) (ι : Qbar l ≃+* ℂ) (ρ : G E Ω →* GL (Fin dd) (Qbar l))
    (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (A : ValuationSubring Ω), IsPlaceOver A w →
    ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O), Induces Bw →
      ∀ (τ : E →+* Qbar l) (LL' : FinExt l) (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL'.1), IsInduced Bw τ τ' →
        ∀ (lam : DomWeight a) (J : Multiset ℤ), HasWeightAt U (ι.toRingHom.comp τ) lam →
          J.map (fun n : ℤ => (n : ℂ)) = (infOfWeight lam).map (fun z => ((a : ℂ) - 1) / 2 - z) →
          ∃ J' : Multiset ℤ, IsJumpsAt P Bw (ρ.comp (Dec (F := E) A).subtype) τ J' ∧ ∀ j ∈ J, j ∈ J'
def VBase (ι : Qbar l ≃+* ℂ) (d : ℕ) (U : Submodule ℂ (UA E a → ℂ))
    (ρ : G E Ω →* GL (Fin dd) (Qbar l)) : Prop :=
  Continuous ρ ∧ IsSSRep ρ ∧
    (∃ X : Finset (HeightOneSpectrum (𝓞 E)), ∀ w : HeightOneSpectrum (𝓞 E), w ∉ X → UsPl d w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal →
      ∀ B : Multiset ℂˣ, SatU U w B → ESAt ι ρ w (algSat a (normV w) B)) ∧ HTRichEx ρ a
def IsDetChar (ι : Qbar l ≃+* ℂ) (U : Submodule ℂ (UA E a → ℂ)) (ψ : G E Ω →* (Qbar l)ˣ) : Prop :=
  Continuous ψ ∧ ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → ∀ B : Multiset ℂˣ, SatU U w B →
    ∃ J : (E →+* Qbar l) → Multiset ℤ, Cl ι (rk1 ψ) w {(algSat a (normV w) B).prod} J
def IsDivRep (ι : Qbar l ≃+* ℂ) (d : ℕ) (U : Submodule ℂ (UA E a → ℂ))
    (r : G E Ω →* GL (Fin a) (Qbar l)) : Prop :=
  Continuous r ∧ IsSSRep r ∧
    ∃ (V : Set (G E Ω)) (X : Finset (HeightOneSpectrum (𝓞 E))), IsOpen V ∧ Dense V ∧
      ∀ w, w ∉ X → UsPl d w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal →
        ∀ B, SatU U w B → ∀ A : ValuationSubring Ω, IsPlaceOver A w →
          (∀ s ∈ Ine (F := E) A, r s = 1) ∧ ∀ s : G E Ω, IsFrob A (normV w) s → s ∈ V →
            ((r s⁻¹ : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l)).charpoly.map ι.toRingHom =
              ((algSat a (normV w) B).map fun b => Polynomial.X - Polynomial.C b).prod
def GenM : ℕ → ℕ → Multiset ℂˣ → Prop := fun _ _ B => GenericMul B
def PhiSeed : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a dd : ℕ)
    (U : Submodule ℂ (UA E a → ℂ)) (ψ : G E Ω →* (Qbar l)ˣ), IsDetChar ι U ψ →
    ∀ (r : G E Ω →* GL (Fin a) (Qbar l)) (ρ : G E Ω →* GL (Fin dd) (Qbar l)), Continuous ρ → IsSSRep ρ → Inside r ρ →
    (∀ g, (r g : Matrix (Fin a) (Fin a) (Qbar l)).det = ((ψ g : (Qbar l)ˣ) : Qbar l)) →
    ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → ∀ B : Multiset ℂˣ, SatU U w B → GenericMul B → PhiKilled ι ρ w a B →
      CrysAt r w ∧ PhiPol ι r w B
def DetEx : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 1 ≤ a →
    ∀ U : Submodule ℂ (UA E a → ℂ), IsAutRepU U → ∃ ψ : G E Ω →* (Qbar l)ˣ, IsDetChar ι U ψ
def DivAll : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 1 ≤ a →
    ∀ d : ℕ, ImQ E d → ∀ U : Submodule ℂ (UA E a → ℂ), IsAutRepU U →
    (∃ (dd : ℕ) (ρ : G E Ω →* GL (Fin dd) (Qbar l)), VBase ι d U ρ) →
    ∃ r : G E Ω →* GL (Fin a) (Qbar l), IsDivRep ι d U r ∧
      ∀ (dd : ℕ) (ρ : G E Ω →* GL (Fin dd) (Qbar l)), VBase ι d U ρ → ∀ w : HeightOneSpectrum (𝓞 E),
        (IsSplitAt w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal → ∀ B, SatU U w B → GenericMul B → ESAt ι ρ w (algSat a (normV w) B) →
          FrobEig ι r w (algSat a (normV w) B)) ∧
        (CrysAt ρ w → JumpsOcc U ι ρ w → CrysDRU U ι r w) ∧
        (IsSplitAt w → ∀ B, SatU U w B → GenericMul B → PhiKilled ι ρ w a B → CrysAt r w ∧ PhiPol ι r w B)
def PhiOfDiv : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 1 ≤ a →
    ∀ d : ℕ, ImQ E d → ∀ U : Submodule ℂ (UA E a → ℂ), IsAutRepU U →
    ∀ r : G E Ω →* GL (Fin a) (Qbar l), IsDivRep ι d U r →
    ∀ (dd : ℕ) (ρ : G E Ω →* GL (Fin dd) (Qbar l)), Continuous ρ → IsSSRep ρ → Inside r ρ →
    ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → ∀ B, SatU U w B → GenericMul B → PhiKilled ι ρ w a B →
      CrysAt r w ∧ PhiPol ι r w B
end UpperTheory.Gal.Int.Div
end


