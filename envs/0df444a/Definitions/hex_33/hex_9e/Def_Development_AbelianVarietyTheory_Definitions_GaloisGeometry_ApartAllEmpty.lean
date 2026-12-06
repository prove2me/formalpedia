-- Prove2me | Definitions.hex_33.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ApartAllEmpty
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ApartAllEmpty
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:50:33.423541+00:00
-- url     : https://prove2.me/theorems/339e1577-3e08-56b9-9a77-6f485ae0b1a7
-- title:
--   Apart All Empty
-- statement:
--   Definitions and structural lemmas for Apart All Empty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ApartAllEmpty.lean

import Mathlib
import Definitions.hex_77.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatchOfMatchOffTEmpty
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong
namespace GlobalTheory.CongL
def AutomorphicTypeClass : Type 1 :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (l a : ℕ), HeightOneSpectrum (𝓞 E) → CuspSub E a → Prop
def ImQ (E : Type) [Field E] (d : ℕ) : Prop :=
  0 < d ∧ ∃ x : E, x ^ 2 = -(d : E)
def SqAt (d q : ℕ) [Fact q.Prime] : Prop :=
  IsSquare (-(d : ℚ_[q]))
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [IsCMField E] {l : ℕ} [Fact l.Prime] {a : ℕ}
def UsPl (d : ℕ) (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  IsSplitAt w ∧ ∀ (q : ℕ) (hq : q.Prime), ((q : ℕ) : 𝓞 E) ∈ w.asIdeal → @SqAt d q ⟨hq⟩
def ApartAll (S : Finset (HeightOneSpectrum (𝓞 E))) (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ u ∈ S, Apart w u
def SphOff (w₀ : HeightOneSpectrum (𝓞 E)) (S : Finset (HeightOneSpectrum (𝓞 E))) (π : CuspSub E a) : Prop :=
  ∀ w, IsSplitAt w → Apart w w₀ → ApartAll S w → ∃ B, (CG.mk π).HasSat w B
def GenAt (Gen : ℕ → ℕ → Multiset ℂˣ → Prop) (π : CuspSub E a) (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ B, (CG.mk π).HasSat w B → Gen a (normV w) B
def SeedW (Ty : AutomorphicTypeClass) (Gen : ℕ → ℕ → Multiset ℂˣ → Prop) : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 1 ≤ a → ∀ d : ℕ, ImQ E d → SqAt d l →
    ∀ T : Finset (HeightOneSpectrum (𝓞 E)), NonSplitSet T →
    ∀ w₀ : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∈ w₀.asIdeal → ∀ S Y : Finset (HeightOneSpectrum (𝓞 E)),
    ∃ Z₀ : Finset (HeightOneSpectrum (𝓞 E)),
      (∀ z ∈ Z₀, UsPl d z ∧ ((l : ℕ) : 𝓞 E) ∉ z.asIdeal ∧ Apart z w₀ ∧ ApartAll S z) ∧
      ∀ π' : CuspSub E a, ScopeOffT l T π' → Ty E l a w₀ π' → SphOff w₀ S π' → (∀ z ∈ Z₀, GenAt Gen π' z) →
      ∃ r : G E Ω →* GL (Fin a) (Qbar l), Continuous r ∧ IsSSRep r ∧
        (∃ (U : Set (G E Ω)) (X : Finset (HeightOneSpectrum (𝓞 E))), IsOpen U ∧ Dense U ∧
          ∀ w, w ∉ X → UsPl d w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal → Apart w w₀ → ApartAll S w →
            ∀ B, (CG.mk π').HasSat w B → ∀ A : ValuationSubring Ω, IsPlaceOver A w →
              (∀ s ∈ Ine (F := E) A, r s = 1) ∧ ∀ s : G E Ω, IsFrob A (normV w) s → s ∈ U →
                ((r s⁻¹ : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l)).charpoly.map ι.toRingHom =
                  ((UpperTheory.V.Af.algSat a (normV w) B).map fun b => Polynomial.X - Polynomial.C b).prod) ∧
        (∀ w ∈ Y, UsPl d w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal → Apart w w₀ → ApartAll S w →
          ∀ B, (CG.mk π').HasSat w B → Gen a (normV w) B → UpperTheory.V.Af.FrobEig ι r w (UpperTheory.V.Af.algSat a (normV w) B)) ∧
        (∀ w ∈ Y, ((l : ℕ) : 𝓞 E) ∈ w.asIdeal → Apart w w₀ → ApartAll S w →
          ClauseAt .crys π' ι r w ∧ ClauseAt .dR π' ι r w)
structure NbrW (l : ℕ) (T : Finset (HeightOneSpectrum (𝓞 E))) (w₀ : HeightOneSpectrum (𝓞 E)) (Kw : Levels E a)
    (π π' : CuspSub E a) : Prop where
  scope : ScopeOffT l T π'
  inf : ∀ τ, (CG.mk π').infChar τ = (CG.mk π).infChar τ
  level : HasLevel w₀ Kw π'
def CongGLW (Ty : AutomorphicTypeClass) (Gen : ℕ → ℕ → Multiset ℂˣ → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 1 ≤ a →
    ∀ π : CuspSub E a, InScope .csd l π (quadChar E ^ a) → ∀ w₀ : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∈ w₀.asIdeal →
    ∃ (T : Finset (HeightOneSpectrum (𝓞 E))) (Kw : Levels E a), NonSplitSet T ∧ Adapted w₀ Kw π ∧
      ∀ Z : Finset (HeightOneSpectrum (𝓞 E)),
        (∀ z ∈ Z, IsSplitAt z ∧ ((l : ℕ) : 𝓞 E) ∉ z.asIdeal ∧ Apart z w₀ ∧ ∃ B, (CG.mk π).HasSat z B) →
      ∀ (J : Type) (O : LocOps l ι Kw J) (θ : J → Qbar l), O.IsSys π θ →
        PolyApprox θ {θ' | ∃ π', NbrW l T w₀ Kw π π' ∧ Ty E l a w₀ π' ∧ (∀ z ∈ Z, GenAt Gen π' z) ∧ O.IsSys π' θ'} ∧
        ((∀ j g, ∃ q : ℚ, O.f j g = q) → ∃ L : FinExt l, ∀ j, θ j ∈ L.1)
def LimW : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 1 ≤ a → ∀ d : ℕ, ImQ E d → SqAt d l →
    ∀ π : CuspSub E a, InScope .csd l π (quadChar E ^ a) → ∀ w₀ : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∈ w₀.asIdeal →
    ∃ r : G E Ω →* GL (Fin a) (Qbar l), Continuous r ∧ IsSSRep r ∧
      (∀ w, UsPl d w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal → ∀ B, (CG.mk π).HasSat w B →
        UpperTheory.V.Af.FrobEig ι r w (UpperTheory.V.Af.algSat a (normV w) B)) ∧
      (∀ w, ((l : ℕ) : 𝓞 E) ∈ w.asIdeal → Apart w w₀ → (∃ B, (CG.mk π).HasSat w B) →
        ClauseAt .crys π ι r w ∧ ClauseAt .dR π ι r w)
example : ¬ ImQ ℚ 1 := fun ⟨_, x, hx⟩ => by
  have h := sq_nonneg x
  push_cast at hx
  linarith
end GlobalTheory.CongL
end


