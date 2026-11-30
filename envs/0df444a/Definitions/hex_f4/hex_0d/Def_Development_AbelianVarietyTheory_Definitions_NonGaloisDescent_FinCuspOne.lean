-- Prove2me | Definitions.hex_f4.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinCuspOne
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinCuspOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T06:12:32.780901+00:00
-- url     : https://prove2.me/theorems/f40da9fb-15d3-5728-a339-95862a2ecd9e
-- title:
--   Fin Cusp One
-- statement:
--   Definitions and structural lemmas for Fin Cusp One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FinCuspOne.lean

import Mathlib
import Definitions.hex_ae.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CuspLaws
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
namespace GlobalTheory.DZero
def radS (F : Type) [Field F] {n : ℕ} (S : Finset (Fin n)) : Subgroup (GL (Fin n) F) :=
  GlobalTheory.FiniteGL.unipRadical F fun i => if i ∈ S then 0 else 1
def FinCusp {F : Type} [Field F] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GL (Fin n) F) W) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∀ w : W, (∀ u ∈ radS F S, τ u w = w) → w = 0
def IsReg (q n : ℕ) (c : ZMod (q ^ n - 1)) : Prop :=
  ∀ i : ℕ, 0 < i → i < n → c * (q : ZMod (q ^ n - 1)) ^ i ≠ c
def Conj (q n : ℕ) (c d : ZMod (q ^ n - 1)) : Prop := ∃ i : ℕ, c * (q : ZMod (q ^ n - 1)) ^ i = d
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
def CuspOn (π : Representation ℂ (GL (Fin n) k) V) (U : Submodule ℂ V) : Prop :=
  U ≤ fixed π (KOne k (Fin n)) ∧ (∀ κ ∈ KO k (Fin n), ∀ v ∈ U, π κ v ∈ U) ∧
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∀ v ∈ U, ∃ T : Finset (GL (Fin n) k), T.Nonempty ∧
      (∀ u ∈ T, u ∈ KO k (Fin n) ∧ u ∈ radS k S) ∧ ∑ u ∈ T, π u v = 0
def HasType {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GL (Fin n) k) V)
    (τ : Representation ℂ (GL (Fin n) 𝓀[k]) W) (j : W →ₗ[ℂ] V) : Prop :=
  Function.Injective j ∧ ∀ (κ : GL (Fin n) 𝒪[k]) (w : W),
    π (GeneralLinearGroup.map (algebraMap 𝒪[k] k) κ) (j w) =
      j (τ (GeneralLinearGroup.map (IsLocalRing.residue 𝒪[k]) κ) w)
end GlobalTheory.DZero
end


