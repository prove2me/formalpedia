-- Prove2me | solution 1 for Formalism.MainNotions.LocalModelPeriodLattices.period_lattice_index_of_known
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:24:02.030194+00:00
-- url     : https://prove2.me/submissions/26928987-f6bf-46a8-a085-c152e07b26c8

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Theorems.hex_0f.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_gS_pos
import Theorems.hex_d4.hex_09.Thm_Formalism_MainNotions_LocalModelPeriodLattices_dualPsiG_le_of_core
import Theorems.hex_7b.hex_7b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_rdE_pos
import Theorems.hex_d4.hex_3b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_sqrt_absNorm_gdd
import Theorems.hex_b3.hex_da.Thm_Formalism_FourierDecayAlt_P_dual_size_identity
import Theorems.hex_cc.hex_dd.Thm_Formalism_FourierDecayAlt_P_norm_lower_bound
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open NumberField NumberField.IsCMField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum
open scoped BigOperators nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.LocalModelPeriodLattices
theorem _root_.solution (δ : ∀ p, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (i : ℕ) (hi : i ≤ D.R.rS + 1)
    (hPl : PlacesTau D)
    (h2 : ∀ t ∈ gdd (D := D) 2 (nu D.R.rS i i), t ∈ La M δ (nu D.R.rS i i) 1)
    (hidx : (AddSubgroup.closure (dualPsiG (D := D) (La M δ (nu D.R.rS i i) 1))).relIndex
      (gdd (D := D) (-1) (-((2 * D.R.rS + 3 - 2 * i : ℕ) : ℤ)) :
        Submodule (𝓞 D.host.E) D.host.E).toAddSubgroup = (Lat.gS D) ^ D.R.f) :
    G4 δ M i := by
  have := cmE D
  have hg : (0 : ℝ) < (Lat.gS D : ℝ) := by exact_mod_cast gS_pos D
  have hrd := rdE_pos D
  have hν : ((nu D.R.rS i i : ℕ) : ℤ) + 1 = ((2 * D.R.rS + 3 - 2 * i : ℕ) : ℤ) := by
    have : nu D.R.rS i i + 1 = 2 * D.R.rS + 3 - 2 * i := by unfold nu; omega
    exact_mod_cast this
  have c1 : ∀ l ∈ dualPsiG (D := D) (La M δ (nu D.R.rS i i) 1),
      l ∈ gdd (D := D) (-1) (-((2 * D.R.rS + 3 - 2 * i : ℕ) : ℤ)) := by
    intro l hl
    rw [← hν]
    exact dualPsiG_le_of_core _ _ h2 l hl
  have c3 : ∀ l ∈ gdd (D := D) (-1) (-((2 * D.R.rS + 3 - 2 * i : ℕ) : ℤ)), l ≠ 0 →
      Real.sqrt (FractionalIdeal.absNorm (gdd (D := D) (-1) (-((2 * D.R.rS + 3 - 2 * i : ℕ) : ℤ))) : ℝ) ≤
        ∏ τ : D.what₂.Tau, ‖D.host.emb (D.eTau τ) l‖ := by
    intro l hl h0
    rw [hPl l]
    exact Formalism.FourierDecayAlt.P.norm_lower_bound D.host.E _ l hl h0
  have c4 := sqrt_absNorm_gdd D (2 * D.R.rS + 3 - 2 * i)
  have c5 : ∀ c : D.what₂.Tau → ℝ,
      (∏ τ, c τ * (2 * Real.pi / (Lat.gS D : ℝ)) ^ (2 * (i : ℤ) - 3 - 2 * (D.R.rS : ℤ))) /
        Real.sqrt (FractionalIdeal.absNorm (gdd (D := D) (-1) (-((2 * D.R.rS + 3 - 2 * i : ℕ) : ℤ))) : ℝ) =
      (∏ τ, c τ) * (2 * Real.pi / D.host.rdE) ^ ((2 * (i : ℤ) - 3 - 2 * (D.R.rS : ℤ)) * D.R.f) *
        (Lat.gS D : ℝ) ^ (((D.R.m : ℤ) - 2 * ((i : ℤ) - 1)) * D.R.f) := by
    intro c
    have h := Formalism.FourierDecayAlt.P.dual_size_identity D.what₂.Tau c (Lat.gS D : ℝ) D.host.rdE D.R.rS i hg hrd
    rw [D.what₂.card_Tau] at h
    have hm : (D.R.m : ℤ) = 2 * (D.R.rS : ℤ) + 2 := by
      have h1 := D.R.m_even
      have h2 := D.R.two_le_m
      have h3 : D.R.rS = D.R.m / 2 - 1 := rfl
      obtain ⟨q, hq⟩ := h1
      omega
    have ha : (2 * (D.R.rS : ℤ) + 3 - 2 * (i : ℤ)) = ((2 * D.R.rS + 3 - 2 * i : ℕ) : ℤ) := by omega
    rw [ha, zpow_natCast] at h
    rw [c4, hm]
    exact h
  refine ⟨c1, hidx, c3, c4, c5, ?_⟩
  intro c hc l hl h0
  show _ / (∏ τ : D.what₂.Tau, ‖D.host.emb (D.eTau τ) l‖) ≤ (∏ τ, c τ) * (2 * Real.pi / D.host.rdE) ^ ((2 * (i : ℤ) - 3 - 2 * (D.R.rS : ℤ)) * D.R.f) *
        (Lat.gS D : ℝ) ^ (((D.R.m : ℤ) - 2 * ((i : ℤ) - 1)) * D.R.f)
  rw [← c5 c]
  have hN : 0 < Real.sqrt (FractionalIdeal.absNorm
      (gdd (D := D) (-1) (-((2 * D.R.rS + 3 - 2 * i : ℕ) : ℤ))) : ℝ) := by
    rw [c4]; positivity
  apply div_le_div_of_nonneg_left _ hN (c3 l (c1 l hl) h0)
  apply Finset.prod_nonneg
  intro τ _
  have := hc τ
  positivity
end Formalism.MainNotions.LocalModelPeriodLattices
