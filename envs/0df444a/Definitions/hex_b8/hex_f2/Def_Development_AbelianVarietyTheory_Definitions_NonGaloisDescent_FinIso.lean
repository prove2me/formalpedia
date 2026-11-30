-- Prove2me | Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinIso
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:39:26.881771+00:00
-- url     : https://prove2.me/theorems/b8f20848-77ea-5518-9cf5-e7dd01dabe44
-- title:
--   Fin Iso
-- statement:
--   Definitions and structural lemmas for Fin Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FinIso.lean

import Mathlib
import Definitions.hex_70.hex_1f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAutLoc
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open scoped TensorProduct
namespace GlobalTheory.FormDict
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
structure FinIso where
  κ : AL L ≃+* FiniteAdeleRing (𝓞 L) L
  left : ∀ x : L, κ (x ⊗ₜ 1) = algebraMap L _ x
  right : ∀ (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))), NG.OverPl w v →
    ∃ i : v.adicCompletion (maximalRealSubfield L) →+* w.adicCompletion L, Continuous i ∧
      ∀ a : FiniteAdeleRing (𝓞 (maximalRealSubfield L)) (maximalRealSubfield L), κ (1 ⊗ₜ a) w = i (a v)
  j : GAf L n →* UA L n
  fin : ∀ x, j x ∈ finU L n
  loc : ∀ (x : GAf L n) (w : HeightOneSpectrum (𝓞 L)) (s t : Fin n),
    (cLoc w (j x) : Matrix (Fin n) (Fin n) (w.adicCompletion L)) s t =
      κ (((x : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) s t) w
  onto : ∀ y ∈ finU L n, ∃ x, j x = y
variable {L n}
def Dict (F : FinIso L n) (π : NG.AutRep L n) (U : Submodule ℂ (UA L n → ℂ)) : Prop :=
  IsAutRepU U ∧ U.map (LinearMap.funLeft ℂ ℂ F.j) =
    Submodule.span ℂ {φ | ∃ f ∈ π.S, ∃ lam : Module.Dual ℂ π.W, φ = fun x => lam (f x)}
end GlobalTheory.FormDict
end


