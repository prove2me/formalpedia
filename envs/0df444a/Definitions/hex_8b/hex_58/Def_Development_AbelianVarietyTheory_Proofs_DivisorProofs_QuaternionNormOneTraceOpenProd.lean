-- Prove2me | Definitions.hex_8b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOneTraceOpenProd
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T16:18:28.536843+00:00
-- url     : https://prove2.me/theorems/8b58ad72-4b27-4d76-a234-995b491f4304
-- title:
--   Quaternion Norm One Trace Open Prod
-- statement:
--   Definitions and structural lemmas for Quaternion Norm One Trace Open Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuaternionNormOneTraceOpenProd.lean

import Mathlib
import Definitions.hex_0d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QSA
open scoped Quaternion Topology
namespace GlobalTheory.QSA.TraceOpenProd
variable {R₁ R₂ : Type} [CommRing R₁] [TopologicalSpace R₁] [CommRing R₂] [TopologicalSpace R₂]
  {a₁ b₁ : R₁} {a₂ b₂ : R₂}
def glue (p : ℍ[R₁, a₁, b₁] × ℍ[R₂, a₂, b₂]) : ℍ[R₁ × R₂, (a₁, a₂), (b₁, b₂)] :=
  ⟨(p.1.re, p.2.re), (p.1.imI, p.2.imI), (p.1.imJ, p.2.imJ), (p.1.imK, p.2.imK)⟩
def fst (x : ℍ[R₁ × R₂, (a₁, a₂), (b₁, b₂)]) : ℍ[R₁, a₁, b₁] :=
  ⟨x.re.1, x.imI.1, x.imJ.1, x.imK.1⟩
def snd (x : ℍ[R₁ × R₂, (a₁, a₂), (b₁, b₂)]) : ℍ[R₂, a₂, b₂] :=
  ⟨x.re.2, x.imI.2, x.imJ.2, x.imK.2⟩
end GlobalTheory.QSA.TraceOpenProd
namespace GlobalTheory.QSA
end GlobalTheory.QSA


