-- Prove2me | solution 1 for GlobalTheory.PsCo.NonEll.stNonEll
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:52.161477+00:00
-- url     : https://prove2.me/submissions/51749757-ad00-449a-8dec-9bfe578cc05c

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactCentOfMemKG
import Definitions.hex_b0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagBlockNormContInv
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactPseudoUnitaryOffDiagNormSublevel
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
import Definitions.hex_64.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactCentOfConj
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_Orb_isClosed_class_realUJ
import Theorems.hex_8c.hex_22.Thm_GlobalTheory_PsCo_NonEll_isCompact_cent_of_conj
import Theorems.hex_d1.hex_22.Thm_GlobalTheory_PsCo_NonEll_isRegSS_conj
import Theorems.hex_72.hex_41.Thm_GlobalTheory_isCompact_cent_of_mem_KG
import Theorems.hex_c0.hex_d3.Thm_GlobalTheory_isCompact_offDiag_sublevel
import Theorems.hex_df.hex_46.Thm_GlobalTheory_offDiagBlockNorm_cont_inv
import Theorems.hex_2b.hex_cf.Thm_GlobalTheory_offDiag_zero_iff_mem_K
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory.Orb
open Formalism.REAL (UJ KG toM)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.NonEll
theorem solution : GlobalTheory.PsCo.Pc1.StNonEll := by
  intro n ε s hs hnc
  set r : UJ ε → ℝ := fun g => rM ε (toM g) with hr
  have hcont : Continuous r := (GlobalTheory.offDiagBlockNorm_cont_inv n ε).1
  have hsub : IsCompact {g : UJ ε | r g ≤ r s} := GlobalTheory.isCompact_offDiag_sublevel n ε (r s)
  have hcl : IsClosed (Set.range fun x : UJ ε => x⁻¹ * s * x) := isClosed_class_realUJ hs
  have hK := hsub.inter_right hcl
  have hne : ({g : UJ ε | r g ≤ r s} ∩ Set.range fun x : UJ ε => x⁻¹ * s * x).Nonempty :=
    ⟨s, le_refl (r s), 1, by simp⟩
  obtain ⟨g, ⟨hg1, x₀, rfl⟩, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  refine ⟨r (x₀⁻¹ * s * x₀), ?_, fun x => ?_⟩
  · have h0 : 0 ≤ r (x₀⁻¹ * s * x₀) := Finset.sum_nonneg fun z _ => by positivity
    refine lt_of_le_of_ne h0 fun h => hnc ?_
    have hk : x₀⁻¹ * s * x₀ ∈ KG ε := (GlobalTheory.offDiag_zero_iff_mem_K n ε _).1 h.symm
    exact isCompact_cent_of_conj s x₀ (GlobalTheory.isCompact_cent_of_mem_KG n ε _ hk (isRegSS_conj s x₀ hs))
  · change r (x₀⁻¹ * s * x₀) ≤ r (x⁻¹ * s * x)
    by_cases hx : r (x⁻¹ * s * x) ≤ r s
    · exact hmin ⟨hx, x, rfl⟩
    · exact le_trans hg1 (not_le.1 hx).le
