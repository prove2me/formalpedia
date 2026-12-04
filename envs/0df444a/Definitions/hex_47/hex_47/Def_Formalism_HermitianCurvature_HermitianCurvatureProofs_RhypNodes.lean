-- Prove2me | Definitions.hex_47.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhypNodes
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RhypNodes
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:29:03.252836+00:00
-- url     : https://prove2.me/theorems/47476f8e-150b-5811-be0c-49a7b644f883
-- title:
--   Rhyp Nodes
-- statement:
--   Definitions and structural lemmas for Rhyp Nodes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RhypNodes.lean

import Definitions.hex_26.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OfFnSplit
import Definitions.hex_b8.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeSubStates
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Theorems.hex_1b.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr8_asm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
section asm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
  {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}
end asm
end
end Formalism.FourierDecayAlt.P.PBL


