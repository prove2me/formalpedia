-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.sum_cMin_minorIJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:46:12.671326+00:00
-- url     : https://prove2.me/submissions/6461d7a0-e6c7-4a26-b2d9-0b869ebd7f89

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_b7.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorExpansionOfScaledProduct
import Theorems.hex_91.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_BlockEmbeddings_det_mul_cols


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
variable {Ψ : Type} {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
theorem _root_.solution (C : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω) (t : StepIx Ψ p q)
    (J : Fin ((t.2 : ℕ) + 1) → Fin (n t.1)) (G : Matrix (Fin (p + q)) (Fin (p + q)) Ω)
    (S : Finset (Fin (p + q))) (hS : S.card = (t.2 : ℕ) + 1) :
    ∑ I, cMin C t J I * minorIJ G I S =
      ((aExt C t.1).submatrix J id * G.submatrix id (S.orderEmbOfFin hS)).det := by
  rw [BlockEmbeddings.det_mul_cols _ _ S hS]
  rfl
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
