-- Prove2me | Definitions.hex_ad.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CoinvZeroOn
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CoinvZeroOn
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T06:15:43.170131+00:00
-- url     : https://prove2.me/theorems/addb93cd-5afd-5b53-807a-93d05fd3b814
-- title:
--   Coinv Zero On
-- statement:
--   Definitions and structural lemmas for Coinv Zero On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/CuspGenericWhittaker/CoinvZeroOn.lean

import Mathlib
import Definitions.hex_16.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_ColMatMulGlEmbMat
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_18.hex_58.Def_GroundTheory_AutomorphicForms_WhittakerCells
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL Matrix
namespace GlobalTheory.BZMir.Whit
abbrev lcc (X : Type) [TopologicalSpace X] : Submodule ℂ (X → ℂ) := GroundTheory.Automorphic.locallyConstantCompactSupport X ℂ ℂ
def twSpan {H X : Type} [Group H] [TopologicalSpace X] (act : H → X → X) (χ : H →* ℂˣ) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ {g | ∃ (h : H) (f : X → ℂ), f ∈ lcc X ∧ g = (fun x => f (act h⁻¹ x)) - (χ h : ℂ) • f}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (k) in

def biAct (n : ℕ) : unipB k (Fin n) × unipB k (Fin n) → GL (Fin n) k → GL (Fin n) k :=
  fun p x => (p.1 : GL (Fin n) k) * x * (p.2 : GL (Fin n) k)⁻¹
def biChar (ψ : AddChar k Circle) (n : ℕ) : unipB k (Fin n) × unipB k (Fin n) →* ℂˣ :=
  (whitChar ψ n).comp (MonoidHom.fst _ _) * ((whitChar ψ n).comp (MonoidHom.snd _ _))⁻¹
abbrev sigma {n : ℕ} (g : GL (Fin n) k) : GL (Fin n) k := GroundTheory.Automorphic.Whittaker.sigma g
variable (k) in

def biActOn (n : ℕ) (S : Set (GL (Fin n) k)) (hS : ∀ p, ∀ x ∈ S, biAct k n p x ∈ S) :
    unipB k (Fin n) × unipB k (Fin n) → S → S :=
  fun p x => ⟨biAct k n p x, hS p x x.2⟩
def CoinvZeroOn (ψ : AddChar k Circle) (n : ℕ) (S : Set (GL (Fin n) k)) : Prop :=
  ∀ hS : (∀ p, ∀ x ∈ S, biAct k n p x ∈ S), ∀ f ∈ lcc S, f ∈ twSpan (biActOn k n S hS) (biChar ψ n)
def SigmaTrivOn (ψ : AddChar k Circle) (n : ℕ) (S : Set (GL (Fin n) k)) : Prop :=
  ∀ (hS : ∀ p, ∀ x ∈ S, biAct k n p x ∈ S) (hσ : ∀ x ∈ S, sigma x ∈ S), ∀ f ∈ lcc S,
    (fun x : S => f ⟨sigma (x : GL (Fin n) k), hσ x x.2⟩) - f ∈ twSpan (biActOn k n S hS) (biChar ψ n)
def cell {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (GL (Fin n) k) := {g | GroundTheory.Automorphic.Whittaker.bruhatCell g = w}
def IsRelevant {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → (w j).val = (w i).val + 1 → j.val = i.val + 1
end GlobalTheory.BZMir.Whit
end


