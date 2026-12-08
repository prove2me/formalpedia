-- Prove2me | solution 1 for Formalism.L2.Col.vdil_put
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T17:07:23.396723+00:00
-- url     : https://prove2.me/submissions/e5a5ea02-7f4f-4735-952c-d75249d3fa57

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_04.hex_2f.Def_Formalism_LocalToGlobal_Columns_TiedValDil
import Theorems.hex_f0.hex_ac.Thm_Formalism_L2_Col_vdil_res_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_cc.hex_1f.Thm_Formalism_L2_Col_rll_IE_incl_mul
import Theorems.hex_af.hex_41.Thm_Formalism_L2_Col_rll_locL_std
import Theorems.hex_11.hex_1f.Thm_Formalism_L2_Col_rll_put_entry
import Theorems.hex_9a.hex_47.Thm_Formalism_L2_Col_rll_put_mem_St
import Theorems.hex_e2.hex_08.Thm_Formalism_L2_Col_rll_resS_one
import Theorems.hex_5a.hex_2f.Thm_Formalism_L2_DIV_lc_one_coe
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_dd.hex_fe.Thm_Formalism_UG_P_afsplit_IE_int
import Theorems.hex_6c.hex_ee.Thm_Formalism_UG_P_afsplit_one_mem
import Theorems.hex_c1.hex_0f.Thm_Formalism_UG_P_afsplit_stab_iff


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG Formalism.UG.P Formalism.L2.Forms
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
namespace Formalism.L2.Col
theorem _root_.solution {g : GL (Fin n) Rv} (hi : ∀ i j, (g : Matrix (Fin n) (Fin n) Rv) i j ∈ 𝒪v)
    (hi' : ∀ i j, ((g⁻¹ : GL (Fin n) Rv) : Matrix (Fin n) (Fin n) Rv) i j ∈ 𝒪v) (k : ℤ)
    (hrow : ∀ j, ∃ s ∈ 𝒪v, (g : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j -
      (k : Rv) * (1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j = ιv pE * s) :
    ∃ hS : rll_put n v g ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)), ∀ P ∈ ST, IsOver v P → ∀ j,
      ((redAt (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) P ⟨rll_put n v g, hS⟩ : GL (Fin n) (kP P)) :
        Matrix (Fin n) (Fin n) (kP P)) (lastIdx n) j = if j = lastIdx n then ((k : ℤ) : kP P) else 0 := by
  have hgS : g ∈ stabGL (Formalism.L2.Herm.locL v (stdLat E n)) := by
    rw [rll_locL_std]; exact (afsplit_stab_iff _ g).2 ⟨hi, hi'⟩
  have hS := rll_put_mem_St n v hgS
  refine ⟨hS, fun P hP hov j => ?_⟩
  obtain ⟨y, hy, hr⟩ := St_one_int hS
  rw [hr P]
  obtain ⟨s, hs, e⟩ := hrow j
  have e1 := rll_put_entry n v g (lastIdx n) j
  have e2 : (g : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j - (1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j =
      ιv (algebraMap (𝓞 E) E ((k - 1 : ℤ) : 𝓞 E)) * (1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j + ιv pE * s := by
    rw [← e, map_intCast, map_intCast]
    push_cast
    ring
  have h1m : (1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j ∈ 𝒪v := afsplit_one_mem _ _ _
  rw [e2, map_add, rll_IE_incl_mul, rll_IE_incl_mul, hy] at e1
  have e3 : y (lastIdx n) j - (1 : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E)) (lastIdx n) j =
      Formalism.L2.DIV.oToS F E ((k - 1 : ℤ) : 𝓞 E) *
        (⟨afsplitIE v ((1 : Matrix (Fin n) (Fin n) Rv) (lastIdx n) j), afsplit_IE_int v _ h1m⟩ : Formalism.L2.Herm.intAf F E) +
      Formalism.L2.DIV.oToS F E π * (⟨afsplitIE v s, afsplit_IE_int v _ hs⟩ : Formalism.L2.Herm.intAf F E) := by
    apply Subtype.ext
    rw [AddSubgroupClass.coe_sub, Formalism.L2.DIV.lc_one_coe]
    exact e1
  have e4 := congrArg (resS F P) e3
  rw [map_sub, map_add, map_mul, map_mul, Formalism.L2.DIV.resS_oToS, Formalism.L2.DIV.resS_oToS,
    Ideal.Quotient.eq_zero_iff_mem.2 (h.mem hP), zero_mul, add_zero, rll_resS_one, vdil_res_one n v hov, map_intCast] at e4
  by_cases hj : j = lastIdx n
  · rw [if_pos hj] at e4 ⊢
    rw [mul_one, sub_eq_iff_eq_add] at e4
    rw [e4]
    push_cast
    ring
  · rw [if_neg hj] at e4 ⊢
    rw [mul_zero, sub_zero] at e4
    exact e4
end Formalism.L2.Col
