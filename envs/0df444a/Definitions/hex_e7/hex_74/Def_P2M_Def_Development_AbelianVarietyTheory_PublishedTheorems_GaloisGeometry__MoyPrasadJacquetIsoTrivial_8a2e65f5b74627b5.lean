-- Prove2me | Definitions.hex_e7.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__MoyPrasadJacquetIsoTrivial_8a2e65f5b74627b5
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__MoyPrasadJacquetIsoTrivial_8a2e65f5b74627b5
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:23:33.443146+00:00
-- url     : https://prove2.me/theorems/e774cbdb-1bd8-5a64-87a2-d6a8e8a6c856
-- title:
--   Moy Prasad Jacquet Iso Trivial
-- statement:
--   Definitions and structural lemmas for Moy Prasad Jacquet Iso Trivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/MoyPrasadJacquetIsoTrivial.lean

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Published
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead
def MoyPrasadJacquetIso : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n s : ℕ) (d : Fin s → ℕ)
    (e : (Σ a, Fin (d a)) ≃ Fin n) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
    IsAdmissible π →
    Set.BijOn (fun v : V => (Submodule.Quotient.mk v : Jacquet π (unipRad k e)))
      (fixed π (KOne k (Fin n) ⊔ (unipRad k e ⊓ KO k (Fin n))))
      (fixed (jacU e π) ((KOne k (Fin n) ⊔ (unipRad k e ⊓ KO k (Fin n))).comap (leviEmb k e)))
end GlobalTheory.Published
end


