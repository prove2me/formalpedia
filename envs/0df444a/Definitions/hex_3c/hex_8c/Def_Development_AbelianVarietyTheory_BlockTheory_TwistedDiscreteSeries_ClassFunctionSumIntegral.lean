-- Prove2me | Definitions.hex_3c.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ClassFunctionSumIntegral
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ClassFunctionSumIntegral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:09:12.4325+00:00
-- url     : https://prove2.me/theorems/3c8c946d-f259-5645-add6-d952043aee67
-- title:
--   Class Function Sum Integral
-- statement:
--   Definitions and structural lemmas for Class Function Sum Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ClassFunctionSumIntegral.lean

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def IsDefiniteSpace (V : HSp D) : Prop := V.SigOK ∧ V.IsDefinite
def IsOpenCompactLevel (V : HSp D) (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) : Prop :=
  IsOpen ((K.comap (Lev.finE V) : Subgroup (GA D V)) : Set (GA D V)) ∧ IsCompact ((Lev.levA V K : Subgroup (GA D V)) : Set (GA D V))
def levelFin (V : HSp D) (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) : Subgroup (Bridge.Gf V) :=
  (Lev.toAfE V K).comap (finHom V).range.subtype
def classGroupAt (V : HSp D) (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) (x : Bridge.Gf V) : Subgroup (GQ V) :=
  Bridge.stab (Bridge.ratF V) (levelFin V K) x
structure IsClassFun (V : HSp D) (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) (Φ : GA D V → ℂ) : Prop where

  left : ∀ γ ∈ GQ V, ∀ h, Φ (γ * h) = Φ h

  real : ∀ k ∈ GinfC V, ∀ h, Φ (h * k) = Φ h

  level : ∀ k ∈ Lev.levA V K, ∀ h, Φ (h * k) = Φ h
def ClassSumIntegral : Prop :=
  ∀ (D : D7) (V : HSp D), IsDefiniteSpace V →
    ∀ (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))), IsOpenCompactLevel V K →
      ∀ (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), Links.IsMeasDef V K μ 𝓕 →
        ∀ (I : Type) [Fintype I] (y : I → Bridge.Gf V), Bridge.IsReps (Bridge.ratF V) (levelFin V K) y →
          ∀ (z : I → GA D V), (∀ i, (finHom V).rangeRestrict (z i) = y i) →
            ∀ (Φ : GA D V → ℂ), IsClassFun V K Φ →
              (∀ i, Finite (classGroupAt V K (y i))) ∧ IntegrableOn Φ 𝓕 μ ∧
                ∫ h in 𝓕, Φ h ∂μ = ∑ i, ((Nat.card (classGroupAt V K (y i)) : ℂ))⁻¹ * Φ (z i)
variable {V : HSp D} {K : Subgroup (GL (Fin V.rank) (Lev.EAf D))}
example (c : ℂ) : IsClassFun V K fun _ => c := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
end GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral
end


