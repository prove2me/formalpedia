-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:02:08.106157+00:00
-- url     : https://prove2.me/submissions/f2a7d835-9a08-4400-bf0a-6de957c6c89f

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_bb.hex_11.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_prod_monL
import Theorems.hex_b0.hex_2d.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_LaurentD_D_monL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
theorem _root_.solution {a : ℕ} (c₀ : Gam n d) (c : Fin a → Gam n d) :
    form K (monL K c₀) (fun k => monL K (c k)) =
      ∑ f : Fin a → E n d, (∏ k, c k (f k) : ℤ) • (monL K (c₀ + ∑ i, c i) • wedge (K := K) f) := by
  let W := (exteriorPower.ιMulti (Lr K n d) a (M := Ω[Lr K n d⁄K])).toMultilinearMap
  have s1 : exteriorPower.ιMulti (Lr K n d) a
      (fun k => monL K (c k) • ∑ e, (c k e) • (dl e : Ω[Lr K n d⁄K])) =
      (∏ k, monL K (c k)) • W (fun k => ∑ e, (c k e) • (dl e : Ω[Lr K n d⁄K])) :=
    W.map_smul_univ _ _
  have s2 : W (fun k => ∑ e, (c k e) • (dl e : Ω[Lr K n d⁄K])) =
      ∑ f : Fin a → E n d, W (fun k => (c k (f k)) • (dl (f k) : Ω[Lr K n d⁄K])) :=
    W.map_sum fun k e => (c k e) • (dl e : Ω[Lr K n d⁄K])
  have s3 : ∀ f : Fin a → E n d, W (fun k => (c k (f k)) • (dl (f k) : Ω[Lr K n d⁄K])) =
      (∏ k, c k (f k) : ℤ) • wedge (K := K) f := by
    intro f
    have h1 : (fun k => (c k (f k)) • (dl (f k) : Ω[Lr K n d⁄K])) =
        fun k => ((c k (f k) : ℤ) : Lr K n d) • (dl (f k) : Ω[Lr K n d⁄K]) :=
      funext fun k => (Int.cast_smul_eq_zsmul _ _ _).symm
    rw [h1, W.map_smul_univ, ← Int.cast_prod, Int.cast_smul_eq_zsmul]
    rfl
  unfold form
  simp only [LaurentD.D_monL]
  rw [s1, s2, prod_monL, smul_smul, ← LaurentD.monL_add', Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [s3, smul_comm]
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
