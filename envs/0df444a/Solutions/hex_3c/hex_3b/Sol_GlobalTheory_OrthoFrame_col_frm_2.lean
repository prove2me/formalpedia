-- Prove2me | solution 2 for GlobalTheory.OrthoFrame.col_frm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:16:42.169778+00:00
-- url     : https://prove2.me/submissions/c83fcbcf-3f20-4a47-a94f-f34a38eebb7f

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_48.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImEmbHermSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.OrthoFrame
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution {r : ℕ} (Ψ : Finset (E →+* ℂ)) (u : Fin r → Fin r → E) (τ : Ψ) (a : Fin r) :
    col (mat (frm Ψ u) τ) a = Data.emb τ.1 (u a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
