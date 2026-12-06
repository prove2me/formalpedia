-- Prove2me | solution 1 for GlobalTheory.EisRestrictSplit.witt_frame_tail_mem_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:59:14.080368+00:00
-- url     : https://prove2.me/submissions/e165be75-9a09-42da-b2b4-c46292424baa

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_cb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSplit
import Theorems.hex_9c.hex_79.Thm_GlobalTheory_EisRestrictSplit_mul_apply_eq_hE
import Theorems.hex_af.hex_97.Thm_GlobalTheory_EisRestrictSplit_yx_eq_one
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_7e.hex_e6.Thm_GlobalTheory_EisRestrict_mem_invariant_forms
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_da.hex_15.Thm_GlobalTheory_StdPar_yx
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.EisRestrictSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace GlobalTheory.EisRestrictSplit
theorem _root_.solution {r : ℕ} {X Y : Matrix (Fin n) (Fin (r + 1)) E} (hσ : IsCMExt F E σ) (hJ : IsHermND σ J)
    (hW : IsWittFrame σ J X Y) (j : Fin r) :
    (fun k => X k j.succ) ∈ V0 σ J X Y ∧ (fun k => Y k j.succ) ∈ V0 σ J X Y := by
  have yx := yx_eq_one hσ hJ hW
  have e : ∀ (M N : Matrix (Fin n) (Fin (r + 1)) E),
      hE σ J (GlobalTheory.EisMidHt.firstColumn M) (fun k => N k j.succ) = (Formalism.UG.cT (σ : E →+* E) M * J * N) 0 j.succ :=
    fun M N => (mul_apply_eq_hE σ J M N 0 j.succ).symm
  have ne : (0 : Fin (r + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  refine ⟨(mem_invariant_forms σ J X Y).2 ⟨?_, ?_⟩, (mem_invariant_forms σ J X Y).2 ⟨?_, ?_⟩⟩
  · rw [e, hW.xx]; rfl
  · rw [e, yx, Matrix.one_apply_ne ne]
  · rw [e, hW.xy, Matrix.one_apply_ne ne]
  · rw [e, hW.yy]; rfl
end GlobalTheory.EisRestrictSplit
