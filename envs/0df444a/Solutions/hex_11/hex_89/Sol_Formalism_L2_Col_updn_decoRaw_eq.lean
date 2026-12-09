-- Prove2me | solution 1 for Formalism.L2.Col.updn_decoRaw_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:37:50.798024+00:00
-- url     : https://prove2.me/submissions/38476d26-b02b-4e24-a466-0028298fcd02

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Theorems.hex_2b.hex_e6.Thm_Formalism_L2_Col_updn_mem_loc
import Theorems.hex_c3.hex_3d.Thm_Formalism_L2_Col_updn_f_loc
import Theorems.hex_ae.hex_41.Thm_Formalism_L2_Col_updn_be_loc
import Theorems.hex_b0.hex_3e.Thm_Formalism_L2_Col_rll_put_ne
import Theorems.hex_a9.hex_f0.Thm_Formalism_L2_Col_rll_put_self
import Theorems.hex_00.hex_ce.Thm_Formalism_L2_DIV_eq_of_forall_localized_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable [StarRing E]
variable [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (x y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (h : Deco.SameOff ST SG v (decoRaw ST SG y) (decoRaw ST SG x)) :
    decoRaw ST SG (y * rll_put n v (bc (prV (E := E) v) (y⁻¹ * x))) = decoRaw ST SG x := by
  have hv : bc (prV (E := E) v) (y * rll_put n v (bc (prV (E := E) v) (y⁻¹ * x))) = bc (prV (E := E) v) x := by
    rw [map_mul, rll_put_self, ← map_mul, mul_inv_cancel_left]
  have hw : ∀ Q : Pl E, ¬ IsOver v Q →
      bc (prV (E := E) (Formalism.L2.DIV.underPl F Q)) (y * rll_put n v (bc (prV (E := E) v) (y⁻¹ * x))) =
        bc (prV (E := E) (Formalism.L2.DIV.underPl F Q)) y := by
    intro Q hQ
    have hne : Formalism.L2.DIV.underPl F Q ≠ v := by
      rintro rfl; exact hQ rfl
    rw [map_mul, rll_put_ne n v _ hne, mul_one]
  ext1
  · refine Formalism.L2.DIV.eq_of_forall_localized_eq fun Q => ?_
    by_cases hQ : IsOver v Q
    · exact updn_mem_loc hQ hv
    · exact (updn_mem_loc (v := Formalism.L2.DIV.underPl F Q) rfl (hw Q hQ)).trans (h.N Q hQ)
  · funext Q
    by_cases hQ : IsOver v Q.1
    · exact updn_f_loc ST SG Q hQ hv
    · exact (updn_f_loc ST SG (v := Formalism.L2.DIV.underPl F Q.1) Q rfl (hw Q.1 hQ)).trans (h.f Q hQ)
  · funext w
    by_cases hQ : IsOver v w.1
    · exact updn_be_loc ST SG w hQ hv
    · exact (updn_be_loc ST SG (v := Formalism.L2.DIV.underPl F w.1) w rfl (hw w.1 hQ)).trans (h.be w hQ)
end Formalism.L2.Col
