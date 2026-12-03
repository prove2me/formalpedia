-- Prove2me | Definitions.hex_a6.hex_49.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCycleLocallyLowersTopDegreeOfRowExact
-- name    : Development_EtaleCohomology_TateTwists_EtaleTensorCycleLocallyLowersTopDegreeOfRowExact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T06:51:03.776152+00:00
-- url     : https://prove2.me/theorems/a64957d8-f4f6-5bbd-9065-4ade6b923273
-- title:
--   Etale Tensor Cycle Locally Lowers Top Degree Of Row Exact
-- statement:
--   Definitions and structural lemmas for Etale Tensor Cycle Locally Lowers Top Degree Of Row Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCycleLocallyLowersTopDegreeOfRowExact.lean

import Definitions.hex_85.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCyclesLocallyLiftOfRowExactAndDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
namespace LateralTheory.EtaleFoundations

def stD {R : Type} [CommRing R] (C J : Cx R) (U : Scheme.{0}) (w w' : ℤ) (h : w + 1 = w') :
    Tens C J U w →ₗ[ULift.{1} R] Tens C J U w' :=
  DirectSum.toModule _ _ _ fun p =>
    (DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = w'})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = w'} => Sec (HomologicalComplex.X C q.1.1) U ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) U)) ⟨(p.1.1 + 1, p.1.2), by have := p.2; omega⟩) ∘ₗ
        TensorProduct.map ((C.d p.1.1 (p.1.1 + 1)).hom.app (op U)).hom LinearMap.id +
      ((p.1.1.negOnePow : ℤ) • ((DirectSum.lof (ULift.{1} R) (({p : ℤ × ℤ // p.1 + p.2 = w'})) ((fun q : {p : ℤ × ℤ // p.1 + p.2 = w'} => Sec (HomologicalComplex.X C q.1.1) U ⊗[ULift.{1} _] Sec (HomologicalComplex.X J q.1.2) U)) ⟨(p.1.1, p.1.2 + 1), by have := p.2; omega⟩) ∘ₗ
        TensorProduct.map LinearMap.id ((J.d p.1.2 (p.1.2 + 1)).hom.app (op U)).hom))
end LateralTheory.EtaleFoundations


