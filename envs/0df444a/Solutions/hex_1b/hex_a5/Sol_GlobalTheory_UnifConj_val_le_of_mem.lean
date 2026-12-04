-- Prove2me | solution 1 for GlobalTheory.UnifConj.val_le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:41:12.556327+00:00
-- url     : https://prove2.me/submissions/b9f4de22-94c5-4783-ac16-9f48954886df

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
import Theorems.hex_fe.hex_da.Thm_GlobalTheory_UnifConj_iota_toRInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_4d.hex_55.Thm_Formalism_UG_P_afsplit_zero_apply
import Theorems.hex_87.hex_5d.Thm_GlobalTheory_SuppIdele_val_algebraMap
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Ker
open TensorProduct Formalism.UG Formalism.UG.P
noncomputable section
open GlobalTheory GlobalTheory.UnifConj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (ι : AfE F E ≃+* FiniteAdeleRing (𝓞 E) E) (h1 : ∀ x : E, ι (x ⊗ₜ[F] 1) = algebraMap E _ x)
  (h2 : ∀ y, y ∈ RInt F E ↔ ∀ P : HeightOneSpectrum (𝓞 E), Valued.v (ι y P) ≤ 1)
  (h3 : ∀ (v : HeightOneSpectrum (𝓞 F)) (y : (AfE F E)ˣ),
    y ∈ Formalism.L2.DIV.suppAt E v ↔ ∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) ≠ v → ι (y : AfE F E) P = 1)
include h1 h2
namespace GlobalTheory.UnifConj
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (z : RInt F E)
    (hz : z ∈ (P.asIdeal ^ n).map (toRInt F E)) : Valued.v (ι (z : AfE F E) P) ≤ WithZero.exp (-(n : ℤ)) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    rw [iota_toRInt ι h1, GlobalTheory.SuppIdele.val_algebraMap, P.intValuation_le_pow_iff_mem]
    exact hb
  | zero =>
    rw [Subring.coe_zero, map_zero, afsplit_zero_apply, map_zero]; exact zero_le
  | add x y _ _ hx hy =>
    rw [Subring.coe_add, map_add, afsplit_add_apply]
    exact Valuation.map_add_le _ hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, Subring.coe_mul, map_mul, afsplit_mul_apply, map_mul]
    exact (mul_le_of_le_one_left' ((h2 _).1 a.2 P)).trans hx
end GlobalTheory.UnifConj
