-- Prove2me | Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T13:17:05.994617+00:00
-- url     : https://prove2.me/theorems/826024bc-273c-57ff-bbf1-04318ce2361f
-- title:
--   Block Roots Cuspidal
-- statement:
--   Definitions and structural lemmas for Block Roots Cuspidal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/BlockRootsCuspidal.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal
def IsBlockRoots {F : Type} [Monoid F] (g : ℕ) (B : Multiset (ℕ × ℕ)) (Rt : Multiset F) : Prop :=
  ∃ M : Multiset ((ℕ × ℕ) × Multiset F),
    M.map Prod.fst = B ∧
    (∀ p ∈ M, Multiset.card p.2 = p.1.1 ∧ p.2.map (fun x => x ^ g) = p.2) ∧
    (M.map fun p => p.1.2 • p.2).sum = Rt
def labelRoots (D : Formalism.BasicNotions.D7) (σ : D.what₂.FT) (k : Fin 2) (v : D.nd.PlG k) :
    Multiset (Formalism.BasicNotions.Fb (D.host.g k) (D.host.g_prime k)) :=
  @Formalism.CyclotomicNorms.rootsBar (D.host.g k) ⟨D.host.g_prime k⟩ (D.nd.lab k σ v)
def BlockRootsAt (D : Formalism.BasicNotions.D7) (σ : D.what₂.FT) (k : Fin 2) (v : D.nd.PlG k) : Prop :=
  IsBlockRoots (D.host.g k) (D.ntypes.bc σ) (labelRoots D σ k v)
def TameAt (D : Formalism.BasicNotions.D7) (σ : D.what₂.FT) (k : Fin 2) (v : D.nd.PlG k) (lam : D.what₂.places.Pl) : Prop :=
  Matrix.charpoly
      ((D.ntypes.rbar σ lam (D.ntypes.tg k v) :
          GL (Fin D.R.r) (Formalism.BasicNotions.Fb (D.what₂.places.resChar lam) (D.what₂.places.resChar_prime lam))) :
        Matrix (Fin D.R.r) (Fin D.R.r)
          (Formalism.BasicNotions.Fb (D.what₂.places.resChar lam) (D.what₂.places.resChar_prime lam))) =
    ((labelRoots D σ k v).map fun x =>
      X - C (D.ntypes.iota k v lam (Formalism.CyclotomicNorms.primeToPart (D.what₂.places.resChar lam) x))).prod ∧
  ∃ φ : Formalism.MainNotions.N.GE D.nd,
    D.ntypes.rbar σ lam (φ * D.ntypes.tg k v * φ⁻¹) =
      D.ntypes.rbar σ lam (D.ntypes.tg k v) ^ D.host.g k
def LabelsAndTameInertia (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ σ : D.what₂.FT, D.nd.goodRow σ → ∀ (k : Fin 2) (v : D.nd.PlG k),
    BlockRootsAt D σ k v ∧
    (D.ntypes.cuspidal σ → ∀ lam : D.what₂.places.Pl, D.what₂.places.resChar lam ≠ D.host.g k →
      TameAt D σ k v lam)
end GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal


