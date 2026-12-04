-- Prove2me | Definitions.hex_b6.hex_bc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TaylorYoshidaSquareIntegrable_75c2662ba47c8a89
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TaylorYoshidaSquareIntegrable_75c2662ba47c8a89
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:39:06.774469+00:00
-- url     : https://prove2.me/theorems/b6bcd675-f18a-56fb-8556-11e1e1f219b2
-- title:
--   Taylor Yoshida Square Integrable
-- statement:
--   Definitions and structural lemmas for Taylor Yoshida Square Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/TaylorYoshidaSquareIntegrable.lean

import Mathlib
import Definitions.hex_2c.hex_db.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiAboveLHyp_dc34e24a8da0dec5
import Definitions.hex_82.hex_71.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsSquareIntegrable_ca479af861b9c59c
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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
namespace GlobalTheory.Published
def TaylorYoshidaSquareIntegrable : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (a : ℕ), 2 ≤ a →
    ∀ π : CuspSub E a, GlobalTheory.ContraPair.DualIsConj π → (CG.mk π).IsRegAlg →
    (∃ (x : HeightOneSpectrum (𝓞 E)) (σ : SmIrr (GL (Fin a) (x.adicCompletion E))), π.IsLocComp x σ ∧
      UnitaryDual.IsSquareIntegrable (IrrGL.of σ.ρ σ.smooth σ.irred)) →
    (∃ R : G E Ω →* GL (Fin a) (Qbar l), CarHyp.IsAssoc π ι R) ∧
    ∀ R : G E Ω →* GL (Fin a) (Qbar l), CarHyp.IsAssoc π ι R →
      (∀ (v : HeightOneSpectrum (𝓞 E)) (hl : ((l : ℕ) : 𝓞 E) ∉ v.asIdeal) (A : ValuationSubring Ω) (h : IsPlaceOver A v),
        (∀ rc : IrrGL (v.adicCompletion E) → WD h, TheRec.IsTheRec h rc → ∀ σ σ', π.IsLocComp v σ →
          Nonempty (σ'.ρ.Equiv (SmGL.contra σ.ρ)) → wdOf h hl ι R = rc (algNorm σ')) ∧
        ((wdOf h hl ι R).lpTw (((a : ℝ) - 1) / 2)).tempered) ∧
      ((∃ x : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∉ x.asIdeal ∧ ∃ σ : SmIrr (GL (Fin a) (x.adicCompletion E)),
          π.IsLocComp x σ ∧ UnitaryDual.IsSquareIntegrable (IrrGL.of σ.ρ σ.smooth σ.irred)) →
        UpperTheory.V.Af.IsIrr R) ∧
      (∀ c : Ω ≃+* Ω, IsCMConjOm E Ω c → IsConjDual c R (cycBar E Ω l ^ (1 - (a : ℤ)))) ∧
      ∀ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
      ∀ (w : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), IsPlaceOver A w →
      ∀ (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
        (Bw : LocBridge l E Ω (Dec (F := E) A) O), Pst.Induces Bw →
        IsPstAt P Bw (R.comp (Dec (F := E) A).subtype) ∧
        IsdRAt P Bw (R.comp (Dec (F := E) A).subtype) ∧
        (∀ σ, π.IsLocComp w σ → SmGL.IsSpherical σ.ρ → IsCrysAt P Bw (R.comp (Dec (F := E) A).subtype)) ∧
        ∀ (τ : E →+* Qbar l) (LL' : FinExt l) (τ' : ↥Bw.Kw.1 →ₐ[ℚ_[l]] ↥LL'.1), IsInduced Bw τ τ' → ∀ J : Multiset ℤ,
          J.map (fun n : ℤ => (n : ℂ)) = ((CG.mk π).infChar (ι.toRingHom.comp τ)).map (fun z => ((a : ℂ) - 1) / 2 + z) →
          IsJumpsAt P Bw (R.comp (Dec (F := E) A).subtype) τ J
end GlobalTheory.Published
end


