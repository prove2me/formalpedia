-- Prove2me | Definitions.hex_19.hex_83.Def_Quantum_TraceInequality_CompressionInequality_ContractionInstances
-- name    : Quantum_TraceInequality_CompressionInequality_ContractionInstances
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:59:25.684146+00:00
-- url     : https://prove2.me/theorems/19832328-fff7-5088-bbf8-29f7c62bf7ba
-- title:
--   Contraction Instances
-- statement:
--   Definitions and structural lemmas for Contraction Instances, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/CompressionInequality/ContractionInstances.lean

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_b3.hex_b9.Def_Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
import Definitions.hex_8e.hex_79.Def_Quantum_TraceInequality_CompressionInequality_JuliaUnitary
set_option autoImplicit true
namespace HansenPedersen.ConvexityCharacterization
open scoped ComplexOrder
universe u
@[reducible] noncomputable def instMonoidLPairScopedCTC
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Monoid (L (WithLp 2 (H × H))) :=
  inferInstance
@[reducible] noncomputable def instStarMulLPairScopedCTC
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    StarMul (L (WithLp 2 (H × H))) :=
  inferInstance
@[reducible] noncomputable def instSMulRealLPairScopedCTC
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    SMul ℝ (L (WithLp 2 (H × H))) :=
  inferInstance
@[reducible] noncomputable def instAlgebraRealLPairScopedCTC
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Algebra ℝ (L (WithLp 2 (H × H))) :=
  inferInstance
@[reducible] noncomputable def instMonoidLHScopedCTC
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Monoid (L H) :=
  inferInstance
@[reducible] noncomputable def instSMulRealLHScopedCTC
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    SMul ℝ (L H) :=
  inferInstance
namespace ContractionInstances
attribute [scoped instance]
  instMonoidLPairScopedCTC
  instStarMulLPairScopedCTC
  instSMulRealLPairScopedCTC
  instAlgebraRealLPairScopedCTC
  instMonoidLHScopedCTC
  instSMulRealLHScopedCTC
end ContractionInstances
end HansenPedersen.ConvexityCharacterization


