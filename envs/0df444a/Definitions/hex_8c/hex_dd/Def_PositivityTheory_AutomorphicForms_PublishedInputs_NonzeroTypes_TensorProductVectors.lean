-- Prove2me | Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:17:26.581136+00:00
-- url     : https://prove2.me/theorems/8cdd8de5-3708-577c-80b0-050544e77257
-- title:
--   Tensor Product Vectors
-- statement:
--   Definitions and structural lemmas for Tensor Product Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/TensorProductVectors.lean

import Definitions.hex_08.hex_da.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_GIface
import Definitions.hex_ef.hex_45.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CIface
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct
namespace UpperTheory.TNZ
def TensorProductVectors : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (s : ℕ) (d : Fin s → ℕ)
    (X : Fin s → Type) [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (σ : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a)) (μ : Fin s → kˣ →* ℂˣ), (∀ a, HasDetVec (σ a) (μ a)) →
    ∃ v : ⨂[ℂ] a, X a, v ≠ 0 ∧ ∀ m : Levi k (fun a => Fin (d a)), (∀ a, m a ∈ KO k (Fin (d a))) →
      piTensor σ m v = (∏ a, ((μ a (GeneralLinearGroup.det (m a)) : ℂˣ) : ℂ)) • v
def LeviSubgroupRestriction : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (G : Grp k n)
    (p : parab k G.e), (p : GL (Fin n) k) ∈ KO k (Fin n) →
      G.lam p = ∏ a, ((G.μ a (GeneralLinearGroup.det (leviProj k G.e p a)) : ℂˣ) : ℂ)
def ParabolicInductionKernel : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (s n : ℕ) (d : Fin s → ℕ)
    (hd : ∑ a, d a = n) (p : parab k (stdBlocks d hd)), (p : GL (Fin n) k) ∈ KO k (Fin n) →
      (∀ a, leviProj k (stdBlocks d hd) p a ∈ KO k (Fin (d a))) ∧
        deltaHalf k (fun a => Fin (d a)) (leviProj k (stdBlocks d hd) p) = 1
def InducedDeterminantTwist : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (s n : ℕ) (d : Fin s → ℕ)
    (hd : ∑ a, d a = n) (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W)
    (F F' : IndSp (stdBlocks d hd) ρ), (∀ κ ∈ KO k (Fin n), F.1.1 κ = F'.1.1 κ) → F = F'
def InductionExtension : Prop :=
  LeviSubgroupRestriction → ParabolicInductionKernel →
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (G : Grp k n)
    (X : Fin G.s → Type) [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (σ : ∀ a, Representation ℂ (GL (Fin (G.d a)) k) (X a)) (v : ⨂[ℂ] a, X a),
    (∀ m : Levi k (fun a => Fin (G.d a)), (∀ a, m a ∈ KO k (Fin (G.d a))) →
      piTensor σ m v = (∏ a, ((G.μ a (GeneralLinearGroup.det (m a)) : ℂˣ) : ℂ)) • v) →
    ∀ φ ∈ G.V0sp, ∃ F : IndSp G.e (piTensor σ), ∀ κ : ↥(KO k (Fin n)), F.1.1 κ = φ κ • v
def GEmb : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (G : Grp k n)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsTwSphProd π G.d G.hd G.μ →
    ∃ f : ↥G.V0sp →ₗ[ℂ] V, Function.Injective f ∧
      ∀ (κ : ↥(KO k (Fin n))) (φ φ' : ↥G.V0sp), (φ' : ↥(KO k (Fin n)) → ℂ) = Grp.Rreg (k := k) (n := n) κ φ → f φ' = π κ (f φ)
end UpperTheory.TNZ


