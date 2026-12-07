-- Prove2me | Definitions.hex_61.hex_58.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_PhiOfDivOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_PhiOfDivOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:48:23.430065+00:00
-- url     : https://prove2.me/theorems/6158574b-d965-51d1-bd73-9a9e16d57ef2
-- title:
--   Phi Of Div Of
-- statement:
--   Definitions and structural lemmas for Phi Of Div Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/ZetaCharacterDivisibility/PhiOfDivOf.lean

import Mathlib
import Definitions.hex_c1.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_InsideRefl
import Definitions.hex_2d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModel
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
open GlobalTheory.BlockSum (blockRep)
open PositivityTheory.AutomorphicGaloisHodgeTate.Div (DivWCoreLac SenWLac HTLac IsSSMat)
namespace UpperTheory.Gal.Int.Div
def SubSplit : Prop :=
  ∀ (Γ k : Type) [Group Γ] [Field k] (a b : ℕ) (r : Γ →* GL (Fin a) k) (ρ : Γ →* GL (Fin (a + b)) k), IsSSRep ρ → Inside r ρ →
    ∃ s : Γ →* GL (Fin b) k, RepIso ρ (sumRep r s)
def SSBlock : Prop :=
  ∀ (Γ k : Type) [Group Γ] [Field k] (a m n : ℕ) (e : (Σ _ : Fin m, Fin a) ≃ Fin n) (r : Γ →* GL (Fin a) k), IsSSRep r →
    IsSSRep (blockRep (a := fun _ : Fin m => a) e fun _ => r)
def CoverIn : Prop :=
  ∀ (Γ k : Type) [Group Γ] [Field k] (a d : ℕ) (r : Γ →* GL (Fin a) k) (ρ : Γ →* GL (Fin d) k), Covers r ρ →
    ∃ (m n : ℕ) (e : (Σ _ : Fin m, Fin a) ≃ Fin n), Inside ρ (blockRep (a := fun _ : Fin m => a) e fun _ => r)
def IsoMove : Prop :=
  ∀ (Γ k : Type) [Group Γ] [Field k] (a d : ℕ) (r r' : Γ →* GL (Fin a) k) (ρ : Γ →* GL (Fin d) k), RepIso r r' →
    (Inside r ρ → Inside r' ρ) ∧ (Covers r ρ → Covers r' ρ)
def InFacts : Prop :=
  ∀ (Γ k : Type) [Group Γ] [Field k] (a d : ℕ) (r : Γ →* GL (Fin a) k) (ρ : Γ →* GL (Fin d) k), Inside r ρ →
    a ≤ d ∧ (∀ g, ρ g = 1 → r g = 1) ∧
      ∀ (g : Γ) (Q : k[X]), aeval (ρ g : Matrix (Fin d) (Fin d) k) Q = 0 → aeval (r g : Matrix (Fin a) (Fin a) k) Q = 0
def SepPin : Prop :=
  ∀ (k : Type) [Field k] (a : ℕ) (M : Matrix (Fin a) (Fin a) k) (Q : k[X]), Q.Monic → Q.natDegree = a → aeval M Q = 0 →
    M.charpoly.Separable → M.charpoly = Q
def RootPin : Prop :=
  ∀ (p : ℂ[X]) (s : Multiset ℂ) (m : ℕ), p.Monic → p.natDegree = s.card → p ∣ rootPol s ^ m → p.roots.prod = s.prod →
    GenericMul s → p = rootPol s
def AlgGen : Prop :=
  ∀ (a q : ℕ) (B : Multiset ℂˣ), q ≠ 0 → GenericMul B → GenericMul (algSat a q B)
def GenPin : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ) (M : Matrix (Fin a) (Fin a) (Qbar l)) (s : Multiset ℂ), s.card = a → GenericMul s →
    aeval M (((s.map fun b => X - C b).prod).map ι.symm.toRingHom) = 0 → ι M.det = s.prod →
    M.charpoly.map ι.toRingHom = (s.map fun b => X - C b).prod
def DGenMul : Prop :=
  ∀ (a q : ℕ) (B : Multiset ℂˣ), 1 ≤ a → B.card = a → GlobalTheory.CongW.GenOf DGen a q B → GenericMul B
def LocConj : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
      (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (a : ℕ) (r r' : ↥(Dec (F := E) A) →* GL (Fin a) (Qbar l)),
    (IsCrysAt P Bw r → IsdRAt P Bw r ∧ IsPstAt P Bw r) ∧ (RepIso r r' →
      (IsCrysAt P Bw r → IsCrysAt P Bw r') ∧ (IsdRAt P Bw r → IsdRAt P Bw r') ∧
      (∀ τ J, IsJumpsAt P Bw r τ J → IsJumpsAt P Bw r' τ J) ∧
      ∀ (ι : Qbar l ≃+* ℂ) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (hj : Induces Bw), IsCrysAt P Bw r →
        wdAt P ι Bw h hj r' = wdAt P ι Bw h hj r)
def LocSum : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
      (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (a b : ℕ) (r : ↥(Dec (F := E) A) →* GL (Fin a) (Qbar l)) (s : ↥(Dec (F := E) A) →* GL (Fin b) (Qbar l)),
    (IsCrysAt P Bw (sumRep r s) → IsCrysAt P Bw r ∧ IsCrysAt P Bw s) ∧
      ∀ (τ : E →+* Qbar l) (J J' : Multiset ℤ), IsJumpsAt P Bw (sumRep r s) τ J → IsJumpsAt P Bw r τ J' → J' ≤ J
def JumpCard : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
      (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (a : ℕ) (r : ↥(Dec (F := E) A) →* GL (Fin a) (Qbar l)), IsdRAt P Bw r →
    ∀ (τ : E →+* Qbar l) (LL' : FinExt l) (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL'.1), IsInduced Bw τ τ' →
      ∃ J : Multiset ℤ, IsJumpsAt P Bw r τ J ∧ J.card = a
def SubLoc : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (a d : ℕ)
    (r : G E Ω →* GL (Fin a) (Qbar l)) (ρ : G E Ω →* GL (Fin d) (Qbar l)), IsSSRep ρ → Inside r ρ →
    ∀ (ι : Qbar l ≃+* ℂ) (w : HeightOneSpectrum (𝓞 E)), ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (hj : Induces Bw),
      (IsCrysAt P Bw (ρ.comp (Dec (F := E) A).subtype) → IsCrysAt P Bw (r.comp (Dec (F := E) A).subtype) ∧
        ∀ g : Weil h, (wdAt P ι Bw h hj (r.comp (Dec (F := E) A).subtype)).charPol g ∣
          (wdAt P ι Bw h hj (ρ.comp (Dec (F := E) A).subtype)).charPol g) ∧
      ∀ (τ : E →+* Qbar l) (J J' : Multiset ℤ), IsJumpsAt P Bw (ρ.comp (Dec (F := E) A).subtype) τ J →
        IsJumpsAt P Bw (r.comp (Dec (F := E) A).subtype) τ J' → J' ≤ J
def JumpCondition : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a dd : ℕ)
    (U : Submodule ℂ (UA E a → ℂ)) (r : G E Ω →* GL (Fin a) (Qbar l)) (ρ : G E Ω →* GL (Fin dd) (Qbar l)), IsSSRep r → Covers r ρ →
    ∀ w : HeightOneSpectrum (𝓞 E), CrysAt r w → JumpsOcc U ι ρ w → CrysDRU U ι r w
def LacBridge : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (a dd : ℕ)
    (ρ : G E Ω →* GL (Fin dd) (Qbar l)), HTRichEx ρ a → HTLac ρ a
def RichEx : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (a dd : ℕ)
    (ρ : G E Ω →* GL (Fin dd) (Qbar l)) (v : HeightOneSpectrum (𝓞 E)), ((l : ℕ) : 𝓞 E) ∈ v.asIdeal → HTRichAt ρ a v → HTRichEx ρ a
def DenseUs : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (a d : ℕ), ImQ E d →
    ∀ U : Submodule ℂ (UA E a → ℂ), IsAutRepU U → ∀ X : Finset (HeightOneSpectrum (𝓞 E)),
    Dense {g : G E Ω | ∃ w : HeightOneSpectrum (𝓞 E), w ∉ X ∧ UsPl d w ∧ ((l : ℕ) : 𝓞 E) ∉ w.asIdeal ∧
      (∃ B, SatU U w B) ∧ ∃ A : ValuationSubring Ω, IsPlaceOver A w ∧ IsFrob A (normV w) g}
def DetFrob : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ)
    (U : Submodule ℂ (UA E a → ℂ)) (ψ : G E Ω →* (Qbar l)ˣ), IsDetChar ι U ψ →
    ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal → ∀ B, SatU U w B →
    ∀ A : ValuationSubring Ω, IsPlaceOver A w → (∀ s ∈ Ine (F := E) A, ψ s = 1) ∧
      ∀ σ : G E Ω, IsFrob A (normV w) σ → ι ((ψ σ⁻¹ : (Qbar l)ˣ) : Qbar l) = (algSat a (normV w) B).prod
def DivSet : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (a dd : ℕ)
    (ρ : G E Ω →* GL (Fin dd) (Qbar l)), Continuous ρ → IsSSRep ρ → HTRichEx ρ a →
    ∀ ψ : G E Ω →* (Qbar l)ˣ, Continuous ψ →
    Dense {g : G E Ω | ∃ Q : (Qbar l)[X], Q.Monic ∧ Q.natDegree = a ∧ aeval (ρ g : Matrix (Fin dd) (Fin dd) (Qbar l)) Q = 0 ∧
      ((ψ g : (Qbar l)ˣ) : Qbar l) = (-1) ^ a * Q.coeff 0} →
    ∃ r : G E Ω →* GL (Fin a) (Qbar l), Continuous r ∧ IsSSRep r ∧ Inside r ρ ∧ Covers r ρ ∧
      IsOpen {g : G E Ω | (r g : Matrix (Fin a) (Fin a) (Qbar l)).charpoly.Separable} ∧
      Dense {g : G E Ω | (r g : Matrix (Fin a) (Fin a) (Qbar l)).charpoly.Separable}
def DivOne : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a d : ℕ), ImQ E d →
    ∀ U : Submodule ℂ (UA E a → ℂ), IsAutRepU U → ∀ ψ : G E Ω →* (Qbar l)ˣ, IsDetChar ι U ψ →
    ∀ (dd : ℕ) (ρ : G E Ω →* GL (Fin dd) (Qbar l)), VBase ι d U ρ →
    ∃ r : G E Ω →* GL (Fin a) (Qbar l), IsDivRep ι d U r ∧ Inside r ρ ∧ Covers r ρ
def DivUniq : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a d : ℕ), ImQ E d →
    ∀ U : Submodule ℂ (UA E a → ℂ), IsAutRepU U → ∀ (r r' : G E Ω →* GL (Fin a) (Qbar l)),
    IsDivRep ι d U r → IsDivRep ι d U r' → RepIso r r'
def DivDet : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a d : ℕ), ImQ E d →
    ∀ U : Submodule ℂ (UA E a → ℂ), IsAutRepU U → ∀ ψ : G E Ω →* (Qbar l)ˣ, IsDetChar ι U ψ →
    ∀ (r : G E Ω →* GL (Fin a) (Qbar l)), IsDivRep ι d U r →
    ∀ g, (r g : Matrix (Fin a) (Fin a) (Qbar l)).det = ((ψ g : (Qbar l)ˣ) : Qbar l)
def FrobeniusCondition : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a dd : ℕ)
    (U : Submodule ℂ (UA E a → ℂ)) (ψ : G E Ω →* (Qbar l)ˣ), IsDetChar ι U ψ →
    ∀ (r : G E Ω →* GL (Fin a) (Qbar l)) (ρ : G E Ω →* GL (Fin dd) (Qbar l)), Inside r ρ →
    (∀ g, (r g : Matrix (Fin a) (Fin a) (Qbar l)).det = ((ψ g : (Qbar l)ˣ) : Qbar l)) →
    ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal → ∀ B : Multiset ℂˣ, SatU U w B → GenericMul B →
      ESAt ι ρ w (algSat a (normV w) B) → FrobEig ι r w (algSat a (normV w) B)
def CentU : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a : ℕ), 1 ≤ a → ∀ U : Submodule ℂ (UA E a → ℂ), IsAutRepU U →
    ∃ (χ : HChar E) (n : (E →+* ℂ) → ℤ), IsAlgPos χ n ∧ ∀ w : HeightOneSpectrum (𝓞 E), IsSplitAt w → ∀ B : Multiset ℂˣ, SatU U w B →
      χ.UnrAt w ∧ χ.val w = B.prod
end UpperTheory.Gal.Int.Div
end


