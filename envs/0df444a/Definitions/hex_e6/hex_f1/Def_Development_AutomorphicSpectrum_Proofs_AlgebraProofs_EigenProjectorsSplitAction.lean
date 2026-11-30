-- Prove2me | Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:15:47.528382+00:00
-- url     : https://prove2.me/theorems/e6f12664-8728-5456-b385-6cb20550fccf
-- title:
--   Eigen Projectors Split Action
-- statement:
--   Definitions and structural lemmas for Eigen Projectors Split Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenProjectorsSplitAction.lean

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
open GlobalTheory.CompanionTheory.Ar.Crv
def splitMap {O k S : Type} [CommRing O] [Field k] (χ : S → (O →+* k)) :
    TensorProduct ℤ k O →ₐ[k] (S → k) :=
  Algebra.TensorProduct.lift (Algebra.ofId k (S → k))
    (Pi.algHom ℤ (fun _ : S => k) fun s => (χ s).toIntAlgHom) (fun _ _ => Commute.all _ _)
def actMap {K V O k : Type} [Field K] [AddCommGroup V] [Module K V] [CommRing O] [Field k]
    [Algebra k K] (ρ : O →+* Module.End K V) : TensorProduct ℤ k O →ₐ[ℤ] Module.End K V :=
  Algebra.TensorProduct.lift
    ((algebraMap K (Module.End K V)).comp (algebraMap k K)).toIntAlgHom ρ.toIntAlgHom
    (fun c a => show Commute (algebraMap K (Module.End K V) (algebraMap k K c)) (ρ a) from
      Algebra.commute_algebraMap_left _ _)
end GlobalTheory.CompanionTheory.Ar.Crv.SplitProj


