-- Prove2me | Definitions.hex_16.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SharpMemRange
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SharpMemRange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:34.478102+00:00
-- url     : https://prove2.me/theorems/16a46f55-99aa-5d88-b40b-b8cfaa65be16
-- title:
--   Sharp Mem Range
-- statement:
--   Definitions and structural lemmas for Sharp Mem Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SharpMemRange.lean

import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.KerDia
attribute [local instance] GlobalTheory.Mem.Col2.starE
noncomputable section
namespace GlobalTheory.KerDia.SharpPoly
end GlobalTheory.KerDia.SharpPoly
namespace GlobalTheory.KerDia.SharpPoly
def detP {ι : Type} (n : ℕ) (τ : ι) : MvPolynomial (ι × Fin n × Fin n) ℂ :=
  (Matrix.of fun a b => (MvPolynomial.X (τ, a, b) : MvPolynomial (ι × Fin n × Fin n) ℂ)).det
end GlobalTheory.KerDia.SharpPoly


