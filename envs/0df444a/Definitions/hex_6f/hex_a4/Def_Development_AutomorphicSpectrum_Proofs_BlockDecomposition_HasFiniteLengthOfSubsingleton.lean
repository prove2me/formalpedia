-- Prove2me | Definitions.hex_6f.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasFiniteLengthOfSubsingleton
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasFiniteLengthOfSubsingleton
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:24:29.275364+00:00
-- url     : https://prove2.me/theorems/6fa4c020-2c33-5a5a-b12c-fd52682436d0
-- title:
--   Has Finite Length Of Subsingleton
-- statement:
--   Definitions and structural lemmas for Has Finite Length Of Subsingleton, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasFiniteLengthOfSubsingleton.lean

import Mathlib
import Definitions.hex_26.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibRepApply
import Definitions.hex_8a.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsExactStatement
import Definitions.hex_f0.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwistedRankQuotientStatement
import Definitions.hex_fb.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaEquivInducedFibreStatement
import Definitions.hex_25.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantsFiniteOfSmoothLeviStatement
import Definitions.hex_00.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreRepresentationSmoothStatement
import Definitions.hex_3d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwapStatement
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology
namespace GlobalTheory.CompanionTheory.ThetaGLLen
section Small
variable {Γ G V U : Type} [Group Γ] [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
end Small
section Strata
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
def toFilt (μ : kˣ →* ℂˣ) (N : ℕ) (hN : ∀ x : Matrix b a k, x.rank < N) :
    (omega a b μ).Equiv (filt a b μ (Set.Iio N) 0).toRepresentation :=
  .mk
    { toFun := fun Φ => ⟨⟨fun x => Φ.1 x.1, comp_mem_SB_of_isInducing IsInducing.subtypeVal Φ isClosed_univ
          (fun _ => trivial) fun x _ _ => ⟨⟨x, hN x⟩, rfl⟩⟩, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun Ψ => ⟨fun x => Ψ.1.1 ⟨x, hN x⟩, comp_mem_SB_of_isInducing
          ((IsInducing.subtypeVal.of_comp_iff (f := fun x : Matrix b a k => (⟨x, hN x⟩ : RankIn k a b (Set.Iio N)))).1 IsInducing.id) Ψ.1 isClosed_univ (fun _ => trivial)
          fun x _ _ => ⟨x.1, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun _ => rfl)
end Strata
section Main
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
abbrev thetaQuot (μ χ : kˣ →* ℂˣ) := coinv (omega a b μ⁻¹) (detChar a χ)
variable {a b}
variable (a b)
abbrev thetaQuotSwap (μ χ : kˣ →* ℂˣ) :=
  coinv ((omega a b μ⁻¹).comp (MulEquiv.prodComm (M := GL b k) (N := GL a k)).toMonoidHom) (detChar b χ)
variable {a b}
end Main
end GlobalTheory.CompanionTheory.ThetaGLLen


