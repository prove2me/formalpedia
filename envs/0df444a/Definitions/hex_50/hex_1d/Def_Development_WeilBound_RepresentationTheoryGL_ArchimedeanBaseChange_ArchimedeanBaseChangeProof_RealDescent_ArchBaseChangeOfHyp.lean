-- Prove2me | Definitions.hex_50.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_ArchBaseChangeOfHyp
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_ArchBaseChangeOfHyp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:47:30.378482+00:00
-- url     : https://prove2.me/theorems/501ddc22-fb9e-5763-94eb-de83ee46d567
-- title:
--   Arch Base Change Of Hyp
-- statement:
--   Definitions and structural lemmas for Arch Base Change Of Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/ArchBaseChangeOfHyp.lean

import Mathlib
import Definitions.hex_72.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_SplitSatPre
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.Desc
open PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev Comp (σ : Submodule ℂ (UA E n → ℂ)) (w : HeightOneSpectrum (𝓞 E)) (τ : SmIrr (GL (Fin n) (w.adicCompletion E))) : Prop :=
  IsCompAlong σ (locU n w) ((cLoc w).comp (locU n w).subtype) τ.ρ
def Descent : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ (p : ℕ), p.Prime → ∀ S : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield E))), S.Finite →
      (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 (maximalRealSubfield E)) ∈ S → IsSplitAt w) →
      (∀ w : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ w.asIdeal → w.under (𝓞 (maximalRealSubfield E)) ∈ S) →
    ∀ n : ℕ, 1 ≤ n → ∀ π : CuspSub E n, (CG.mk π).IsRegAlg → GlobalTheory.ContraPair.DualIsConj π →
      (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 (maximalRealSubfield E)) ∉ S → ∃ B, (CG.mk π).HasSat w B) →
      ∃ σ : Submodule ℂ (UA E n → ℂ), IsAutRepU σ ∧
        (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 (maximalRealSubfield E)) ∉ S → IsUnramU σ w) ∧
        (∀ w, IsSplitAt w → ∀ τ, π.IsLocComp w τ → IsCompAlong σ (locU n w) ((cLoc w).comp (locU n w).subtype) τ.ρ) ∧
        ∀ φ : E →+* ℂ, ∃ lam, HasWeightAt σ φ lam ∧ π.HasInfChar φ (infOfWeight lam)
def IsOne (D : Pre E n) (π : CuspSub E n) : Prop := D.c = 1 ∧ ∀ i, ∃ e : D.N i = n, e ▸ D.V i = π.V
def SplitLike (D : Pre E n) (π : CuspSub E n) : Prop :=
  ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, IsSplitAt w → ∃ B, D.Sat w B ∧ (CG.mk π).HasSat w B
def WeakDesc (σ : Submodule ℂ (UA E n → ℂ)) (π : CuspSub E n) : Prop :=
  IsAutRepU σ ∧ (∀ w, ¬ IsSplitAt w → IsUnramU σ w) ∧
    (∀ φ : E →+* ℂ, ∃ lam, HasWeightAt σ φ lam ∧ π.HasInfChar φ (infOfWeight lam)) ∧
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, IsSplitAt w → ∃ τ B, Comp σ w τ ∧
      GlobalTheory.LGrp.IsSpherical τ.ρ (GlobalTheory.LFun.KGL w n) ∧ GlobalTheory.LFun.HasSatGL w τ.ρ B ∧ (CG.mk π).HasSat w B
def RunDesc : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, 1 ≤ n → ∀ π : CuspSub E n,
  (CG.mk π).IsRegAlg → GlobalTheory.ContraPair.DualIsConj π → (∀ w, ¬ IsSplitAt w → ∃ B, (CG.mk π).HasSat w B) →
    (∃ σ, WeakDesc σ π) ∨ ∃ D : Pre E n, D.Reg ∧ D.ThetaStable ∧ SplitLike D π ∧ ¬ IsOne D π
def OneEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ π : CuspSub E n,
  (CG.mk π).IsRegAlg → GlobalTheory.ContraPair.DualIsConj π → ∃ D : Pre E n, IsOne D π ∧ D.Reg ∧ D.ThetaStable
def BCOut : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ n : ℕ, 1 ≤ n →
  ∀ σ : Submodule ℂ (UA E n → ℂ), IsAutRepU σ → ∃ D : Pre E n, D.Reg ∧ D.ThetaStable ∧ ∀ w, IsSplitAt w → D.SplitAt σ w
def OneRead : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (π : CuspSub E n) (D : Pre E n),
  IsOne D π → (∀ w B, (CG.mk π).HasSat w B ↔ D.Sat w B) ∧ (∀ w, ∃ τ, π.IsLocComp w τ) ∧
    ∀ w τ, π.IsLocComp w τ → ∀ P : SmIrr (GL (Fin n) (w.adicCompletion E)),
      (GlobalTheory.SmGL.IsSubquotient P.ρ (locProd D.h w (D.σ · w)) ↔ Nonempty (P.ρ.Equiv τ.ρ))
def OneOnly : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ (π : CuspSub E n)
  (D D' : Pre E n) (e : Fin D.c ≃ Fin D'.c), D.Reg → D'.Reg → IsOne D' π → (∀ i w, D.cls i w = D'.cls (e i) w) → IsOne D π
def SatComp : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : CuspSub E n)
  (w : HeightOneSpectrum (𝓞 E)) (τ τ' : SmIrr (GL (Fin n) (w.adicCompletion E))) (B : Multiset ℂˣ),
  GlobalTheory.LGrp.IsSpherical τ.ρ (GlobalTheory.LFun.KGL w n) → GlobalTheory.LFun.HasSatGL w τ.ρ B → (CG.mk π).HasSat w B → π.IsLocComp w τ' →
    Nonempty (τ.ρ.Equiv τ'.ρ)
def SphUnram : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : CuspSub E n)
  (σ : Submodule ℂ (UA E n → ℂ)) (w : HeightOneSpectrum (𝓞 E)) (τ : SmIrr (GL (Fin n) (w.adicCompletion E))) (B : Multiset ℂˣ),
  IsAutRepU σ → IsSplitAt w → (CG.mk π).HasSat w B → π.IsLocComp w τ → Comp σ w τ → IsUnramU σ w
end PositivityTheory.Rg.BcB.Desc
end


