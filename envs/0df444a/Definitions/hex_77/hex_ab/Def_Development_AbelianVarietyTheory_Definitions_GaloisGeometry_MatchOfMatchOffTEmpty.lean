-- Prove2me | Definitions.hex_77.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatchOfMatchOffTEmpty
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatchOfMatchOffTEmpty
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T11:00:16.887019+00:00
-- url     : https://prove2.me/theorems/77ab4cb4-e85f-5370-ac90-a168529c0154
-- title:
--   Match Of Match Off TEmpty
-- statement:
--   Definitions and structural lemmas for Match Of Match Off TEmpty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/MatchOfMatchOffTEmpty.lean

import Mathlib
import Definitions.hex_48.hex_7c.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HasLevel
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut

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
open GlobalTheory.GalCut GlobalTheory.UnitaryBC
namespace GlobalTheory.Cong
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [IsCMField E] {l : ℕ} [Fact l.Prime] {a : ℕ}
def NonSplitSet (T : Finset (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ w ∈ T, ¬ IsSplitAt w
def GoodOffT (l : ℕ) (T : Finset (HeightOneSpectrum (𝓞 E))) (π : CuspSub E a) : Prop :=
  (∃ x : E, ∃ d : ℕ, 0 < d ∧ x ^ 2 = -(d : E)) ∧ Even (Module.finrank ℚ (maximalRealSubfield E)) ∧
    ∀ w : HeightOneSpectrum (𝓞 E), ¬ IsSplitAt w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal ∧
      Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal ∧ (w ∉ T → ∃ B, (CG.mk π).HasSat w B)
def ScopeOffT (l : ℕ) (T : Finset (HeightOneSpectrum (𝓞 E))) (π : CuspSub E a) : Prop :=
  (CG.mk π).IsRegAlg ∧ GlobalTheory.ContraPair.PolarizedPair π (quadChar E ^ a) ∧ GoodOffT l T π
structure MatchOffT (U : Submodule ℂ (UA E a → ℂ)) (π : CuspSub E a) (T : Finset (HeightOneSpectrum (𝓞 E))) : Prop where
  aut : IsAutRepU U
  unram : ∀ w, ¬ IsSplitAt w → w ∉ T → IsUnramU U w
  split : ∀ w, IsSplitAt w → ∀ σ, π.IsLocComp w σ → IsCompAlong U (locU a w) ((cLoc w).comp (locU a w).subtype) σ.ρ
  inf : ∀ τ lam, HasWeightAt U τ lam → (CG.mk π).infChar τ = infOfWeight lam
def DescOffT : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (l a : ℕ), l.Prime → 1 ≤ a → ∀ π : CuspSub E a,
    InScope .csd l π (quadChar E ^ a) → ∀ Z : Finset (HeightOneSpectrum (𝓞 E)),
    ∃ T : Finset (HeightOneSpectrum (𝓞 E)), NonSplitSet T ∧ Disjoint T Z ∧
      ∃ U : Submodule ℂ (UA E a → ℂ), MatchOffT U π T
def BCBackOffT : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ a : ℕ, 1 ≤ a → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), NonSplitSet T →
    ∀ U : Submodule ℂ (UA E a → ℂ), IsAutRepU U → (∀ w, ¬ IsSplitAt w → w ∉ T → IsUnramU U w) →
    ∀ w₀, IsSplitAt w₀ → ScU U w₀ →
    ∃ π : CuspSub E a, MatchOffT U π T ∧ GlobalTheory.ContraPair.PolarizedPair π (quadChar E ^ a) ∧
      ∀ w, ¬ IsSplitAt w → w ∉ T → ∃ B, (CG.mk π).HasSat w B
def UnramifiedOutsideCondition : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 1 ≤ a → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), NonSplitSet T →
    ∀ π : CuspSub E a, ScopeOffT l T π →
    ∀ w₀ : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∈ w₀.asIdeal → ScAt π w₀ →
    ∃ r : G E Ω →* GL (Fin a) (Qbar l), SplitAtt π ι r ∧ ∀ w, IsSplitAt w → Apart w w₀ →
      ClauseAt .ss π ι r w ∧ ClauseAt .dR π ι r w ∧ ClauseAt .crys π ι r w ∧ (IwaAt π w → SstAt r w)
structure NbrOffT (l : ℕ) (T : Finset (HeightOneSpectrum (𝓞 E))) (w₀ : HeightOneSpectrum (𝓞 E)) (Kw : Levels E a)
    (π π' : CuspSub E a) : Prop where
  scope : ScopeOffT l T π'
  inf : ∀ τ, (CG.mk π').infChar τ = (CG.mk π).infChar τ
  level : HasLevel w₀ Kw π'
  sc : ScAt π' w₀
def CongGLOffT : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 1 ≤ a →
    ∀ π : CuspSub E a, InScope .csd l π (quadChar E ^ a) → ∀ w₀ : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∈ w₀.asIdeal →
    ∃ (T : Finset (HeightOneSpectrum (𝓞 E))) (Kw : Levels E a), NonSplitSet T ∧ Adapted w₀ Kw π ∧
      ∀ (J : Type) (O : LocOps l ι Kw J) (θ : J → Qbar l), O.IsSys π θ →
        PolyApprox θ {θ' | ∃ π', NbrOffT l T w₀ Kw π π' ∧ O.IsSys π' θ'} ∧
        ((∀ j g, ∃ q : ℚ, O.f j g = q) → ∃ L : FinExt l, ∀ j, θ j ∈ L.1)
def GaloisRepUnramifiedOutside (ι : Qbar l ≃+* ℂ) (T : Finset (HeightOneSpectrum (𝓞 E))) (w₀ : HeightOneSpectrum (𝓞 E)) (Kw : Levels E a)
    (π : CuspSub E a) (ρ : G E Ω →* GL (Fin a) (Qbar l)) : Prop :=
  ∃ π', NbrOffT l T w₀ Kw π π' ∧ SplitAtt π' ι ρ ∧ ∀ w, IsSplitAt w → Apart w w₀ →
    ClauseAt .ss π' ι ρ w ∧ ClauseAt .dR π' ι ρ w ∧ ClauseAt .crys π' ι ρ w ∧ (IwaAt π' w → SstAt ρ w)
def LimitExOffT : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 1 ≤ a → ∀ π : CuspSub E a, InScope .csd l π (quadChar E ^ a) →
    ∀ w₀ : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∈ w₀.asIdeal →
    ∃ (T : Finset (HeightOneSpectrum (𝓞 E))) (Kw : Levels E a) (r : G E Ω →* GL (Fin a) (Qbar l)), NonSplitSet T ∧
      Adapted w₀ Kw π ∧ SplitAtt π ι r ∧ LinApprox r {ρ | GaloisRepUnramifiedOutside ι T w₀ Kw π ρ}
end GlobalTheory.Cong
end


