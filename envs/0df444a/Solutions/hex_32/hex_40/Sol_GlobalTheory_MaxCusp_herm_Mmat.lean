-- Prove2me | solution 1 for GlobalTheory.MaxCusp.herm_Mmat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:03:51.281861+00:00
-- url     : https://prove2.me/submissions/9bfb332f-0e5e-42dd-b074-723ccf42db47

import Mathlib
import Definitions.hex_0f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientSupportHolds
import Definitions.hex_45.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FixedPointImaginarySpan
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Theorems.hex_a3.hex_06.Thm_GlobalTheory_MaxCusp_zmat_unitary
import Theorems.hex_19.hex_5e.Thm_GlobalTheory_MaxCusp_isHerm_embH
import Theorems.hex_98.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_Mmat_map
import Theorems.hex_ee.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_emb_mulVec
import Theorems.hex_77.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_nonempty_Psi
import Theorems.hex_cf.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_zmat_unitary
import Theorems.hex_4e.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_hermC_emb
import Theorems.hex_16.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution (u : Fin d → Fin r → E) (hu : ∀ i k, herm X.Gm (u i) (u k) = 0)
    (β : Matrix (Fin d) (Fin d) E) (hβ : ∀ i k, cc (β i k) = β k i) (v w : Fin r → E) :
    herm X.Gm (Mmat X u β *ᵥ v) (Mmat X u β *ᵥ w) = herm X.Gm v w := by
  obtain ⟨τ0⟩ := X.nonempty_Psi
  apply τ0.1.injective
  rw [← hermC_emb, ← hermC_emb, Data.emb_mulVec, Data.emb_mulVec, Mmat_map]
  exact zmat_unitary X u hu _ (isHerm_embH X hβ) τ0 _ _
end GlobalTheory.MaxCusp
