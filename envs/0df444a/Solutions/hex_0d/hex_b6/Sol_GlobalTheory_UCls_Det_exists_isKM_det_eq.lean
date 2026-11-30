-- Prove2me | solution 1 for GlobalTheory.UCls.Det.exists_isKM_det_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:59:25.456752+00:00
-- url     : https://prove2.me/submissions/39bceba4-858d-458b-a445-e98137c8447f

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisAutMemAdelicCompletionIntegral
import Theorems.hex_82.hex_8c.Thm_GlobalTheory_UCls_Det_span_norm_eq_top
import Theorems.hex_d8.hex_7a.Thm_GlobalTheory_UCls_Det_exists_isKM_of_unit_norm
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_UCls_Det_exists_unit_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Det
namespace GlobalTheory.UCls.Det
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (r M : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), 1 ≤ r → 1 ≤ M → SelfDualLat G Λ → ∀ k : RA (maximalRealSubfield E) E, IsTA (IsCMField.complexConj E) k → (∃ y ∈ hat1 (maximalRealSubfield E) {x : E | IsIntegral ℤ x}, k - 1 = M • y) → ∃ g, IsKM (IsCMField.complexConj E) G (Λ : Set (Fin r → E)) M g ∧ g.det = k := by
  intro E _ _ _ hE r M G Λ hr _ h k hk ⟨y, hy, hky⟩
  obtain ⟨e, he, b, hb, hbe⟩ := exists_unit_norm (IsCMField.complexConj E) G (Λ : Set (Fin r → E))
    (span_norm_eq_top hE hr h)
  exact exists_isKM_of_unit_norm _ (IsCMField.complexConj_apply_apply E) G h.1 Λ
    (fun x hx => (h.2.2.2.2 x).2 hx) M he hb hbe hk hy hky
end GlobalTheory.UCls.Det
