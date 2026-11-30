-- Prove2me | solution 1 for GlobalTheory.ShiftLam.ringHom_eq_of_apply_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:49:34.574019+00:00
-- url     : https://prove2.me/submissions/4ad7ac49-4af3-4d32-bddb-2b0a9160fd2c

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrdersStatement
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRankStatement
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrderStatement
import Definitions.hex_33.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisQuotientLatticeEigenStatement
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonicalStatement
import Definitions.hex_e0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantValuation
import Theorems.hex_bd.hex_3a.Thm_GlobalTheory_T_padic_ring_hom_eq_canonical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.ShiftLam
namespace GlobalTheory.ShiftLam
theorem _root_.solution {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] (α : Λ)
    (hα : Algebra.adjoin ℤ_[p] {α} = ⊤) (σ τ : Λ →+* O) (he : σ α = τ α) : σ = τ := by
  let S : Subalgebra ℤ_[p] Λ :=
    { σ.eqLocus τ with
      algebraMap_mem' := fun r => by
        show σ (algebraMap ℤ_[p] Λ r) = τ (algebraMap ℤ_[p] Λ r)
        have h1 := GlobalTheory.T.padic_ring_hom_eq_canonical p O (σ.comp (algebraMap ℤ_[p] Λ))
        have h2 := GlobalTheory.T.padic_ring_hom_eq_canonical p O (τ.comp (algebraMap ℤ_[p] Λ))
        exact (RingHom.congr_fun h1 r).trans (RingHom.congr_fun h2 r).symm }
  have hle : Algebra.adjoin ℤ_[p] {α} ≤ S := Algebra.adjoin_le (by simpa [S] using he)
  ext x
  have hx : x ∈ Algebra.adjoin ℤ_[p] {α} := hα ▸ Algebra.mem_top
  exact hle hx
end GlobalTheory.ShiftLam
