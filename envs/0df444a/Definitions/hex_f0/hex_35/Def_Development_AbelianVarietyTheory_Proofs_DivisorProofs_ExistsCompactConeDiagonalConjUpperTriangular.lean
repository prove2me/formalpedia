-- Prove2me | Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactConeDiagonalConjUpperTriangular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactConeDiagonalConjUpperTriangular
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T02:10:50.392989+00:00
-- url     : https://prove2.me/theorems/f035dbeb-932c-55cc-bb4f-435541a530ab
-- title:
--   Exists Compact Cone Diagonal Conj Upper Triangular
-- statement:
--   Definitions and structural lemmas for Exists Compact Cone Diagonal Conj Upper Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactConeDiagonalConjUpperTriangular.lean

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_47.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeCoordinateRatioBoundedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
namespace GlobalTheory
noncomputable def upperConeRescale {E : Type} [Field E] (a : ℕ) (N : Matrix (Fin a) (Fin a) ℝ)
    (M : Matrix (Fin a) (Fin a) (Cinf E)) : Matrix (Fin a) (Fin a) (Cinf E) :=
  Matrix.of fun p q => (fun _ => ((N p q : ℝ) : ℂ)) * M p q
end GlobalTheory


