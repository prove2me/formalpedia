-- Prove2me | Definitions.hex_1e.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdIrrEquivOfOrdered
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdIrrEquivOfOrdered
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:08:47.340972+00:00
-- url     : https://prove2.me/theorems/1ecfe62f-56e6-5e1c-8669-4f621e395022
-- title:
--   Prod Irr Equiv Of Ordered
-- statement:
--   Definitions and structural lemmas for Prod Irr Equiv Of Ordered, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdIrrEquivOfOrdered.lean

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartition
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos GlobalTheory.SplitRead GlobalTheory.ProdReorder
noncomputable section
namespace GlobalTheory.CompanionTheory.SegReorder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def PairComm (x y : IrrGL k) : Prop :=
  ∀ (N : ℕ) (h₁ : x.1 + y.1 = N) (h₂ : y.1 + x.1 = N),
    Nonempty ((ind₂ (stdSum h₁) (extTensor x.rep y.rep)).Equiv (ind₂ (stdSum h₂) (extTensor y.rep x.rep)))
def MFClaim (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (s : ℕ) : Prop :=
  ∀ (y : Fin (s + 1) → IrrGL k) (a : Fin (s + 1)), (∀ i, i < a → PairComm (y i) (y a)) →
    ∀ {T N : ℕ} (e : (Σ i, Fin (y i).1) ≃ Fin N) (h : (y a).1 + T = N)
      (e' : (Σ j : Fin s, Fin (y (a.succAbove j)).1) ≃ Fin T),
    Nonempty ((multiProd e fun i => (y i).rep).Equiv (ind₂ (stdSum h)
      (extTensor (y a).rep (multiProd e' fun j => (y (a.succAbove j)).rep))))
def RGClaim (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) : Prop :=
  ∀ (Γ : Fin n → Segment k) (y : Fin n → IrrGL k) (g : Fin n → Fin n), Function.Injective g →
    (∀ i j, i < j → ¬ (Γ i).Precedes (Γ j)) → (∀ i j, i < j → ¬ (Γ (g i)).Precedes (Γ (g j))) →
    (∀ i, IsLSeg (Γ i) (y i).rep) → ∀ (z : Fin n → IrrGL k), (∀ i, z i = y (g i)) →
    ∀ {N : ℕ} (e : (Σ i, Fin (y i).1) ≃ Fin N) (e' : (Σ i, Fin (z i).1) ≃ Fin N),
    Nonempty ((multiProd e fun i => (y i).rep).Equiv (multiProd e' fun i => (z i).rep))
end GlobalTheory.CompanionTheory.SegReorder


