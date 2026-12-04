-- Prove2me | Definitions.hex_1c.hex_d2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteHyp_3adb9c7f518e6900
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteHyp_3adb9c7f518e6900
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:34:31.053502+00:00
-- url     : https://prove2.me/theorems/1cd2ad80-8a9c-52d7-b941-3c1a55e438d1
-- title:
--   Base Change Definite Hyp
-- statement:
--   Definitions and structural lemmas for Base Change Definite Hyp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/BaseChangeDefiniteHyp.lean

import Mathlib
import Definitions.hex_f1.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeIsobaric_6c52b95f2f54e44b
import Definitions.hex_dd.hex_59.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDiscreteUOfIsDiscrete
import Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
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
open NumberField IsDedekindDomain Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.CuspRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCWords GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.TheRec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.BCWords
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n c : ℕ} {N : Fin c → ℕ}
def IsIsobaricComp (V : ∀ i, Submodule ℂ (Sm E (N i))) (w : HeightOneSpectrum (𝓞 E))
    (P : SmIrr (GL (Fin n) (w.adicCompletion E))) : Prop :=
  ∃ (A : ValuationSubring (AlgebraicClosure E)) (h : IsPlaceOver A w) (rc : IrrGL (w.adicCompletion E) → WD h)
    (σ : ∀ i, SmIrr (GL (Fin (N i)) (w.adicCompletion E))), IsTheRec h rc ∧ (∀ i, IsLocCompGL (V i) w (σ i)) ∧
    rc (IrrGL.of P.ρ P.smooth P.irred) = sumList (List.ofFn fun i => rc (IrrGL.of (σ i).ρ (σ i).smooth (σ i).irred))
structure IsIsobaricBaseChange (π : Submodule ℂ (UA E n → ℂ)) (h : ∑ i, N i = n) (V : ∀ i, Submodule ℂ (Sm E (N i))) : Prop where

  pos : ∀ i, 0 < N i

  discrete : ∀ i, IsDiscreteU (V i)

  csd : ∀ i, PairedGL (V i) (V i) GlobalTheory.ContraPair.conjOp

  unram : ∀ (w : HeightOneSpectrum (𝓞 E)) (P : SmIrr (GL (Fin n) (w.adicCompletion E))), IsIsobaricComp V w P →
    IsUnramU π w → GlobalTheory.LGrp.IsSpherical P.ρ (GlobalTheory.LFun.KGL w n) ∧ IsUnramBC π w P

  split : ∀ (w : HeightOneSpectrum (𝓞 E)) (P : SmIrr (GL (Fin n) (w.adicCompletion E))), IsIsobaricComp V w P →
    IsSplitAt w → IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) P.ρ

  weight : ∃ W₁ W₂ : Submodule ℂ (Sm E n), IsInfSubquot h V W₁ W₂ ∧
    ∀ τ lam, HasWeightAt π τ lam → QuotHasInfChar W₁ W₂ τ (infOfWeight lam)
end GlobalTheory.BCWords
namespace GlobalTheory.Published
def BaseChangeDefiniteHyp : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ (p : ℕ), p.Prime → ∀ S : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield E))), S.Finite →
    (∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 (maximalRealSubfield E)) ∈ S → IsSplitAt w) →
    (∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), (p : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal → v ∈ S) →
    ∀ n : ℕ, 1 ≤ n → ∀ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π →
      ∃ (c : ℕ) (N : Fin c → ℕ) (h : ∑ i, N i = n) (V : ∀ i, Submodule ℂ (Sm E (N i))), IsIsobaricBaseChange π h V
end GlobalTheory.Published
end


