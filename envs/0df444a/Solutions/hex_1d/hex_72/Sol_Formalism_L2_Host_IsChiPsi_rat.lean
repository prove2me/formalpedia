-- Prove2me | solution 1 for Formalism.L2.Host.IsChiPsi.rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:44:39.936627+00:00
-- url     : https://prove2.me/submissions/09917564-0192-45ed-9964-f29bf758bfdc

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Theorems.hex_74.hex_c4.Thm_Formalism_L2_Host_emb_conj
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.L2.Host
namespace IsChiPsi
theorem _root_.solution {R : Ranks} {H : Formalism.BasicNotions.Host R} {χ : HChar H.E} (h : IsChiPsi H χ) (k : H.Eˣ) (z : H.E)
    (hz : z * H.conj (k : H.E) = k) : (((χ.inf k)⁻¹ : ℂˣ) : ℂ) = ∏ g : R.Psi, (H.emb (g : R.GG) z)⁻¹ := by
  rw [Units.val_inv_eq_inv_val, h.inf k, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun g _ => ?_
  congr 1
  have hx : H.emb (g : R.GG) (k : H.E) ≠ 0 := (map_ne_zero _).mpr k.ne_zero
  have h1 : H.emb (g : R.GG) z * starRingEnd ℂ (H.emb (g : R.GG) (k : H.E)) = H.emb (g : R.GG) (k : H.E) := by
    rw [← emb_conj, ← map_mul, hz]
  show (H.emb (g : R.GG) (k : H.E) / ((‖H.emb (g : R.GG) (k : H.E)‖ : ℝ) : ℂ)) ^ (2 : ℤ) = _
  set x := H.emb (g : R.GG) (k : H.E) with hxdef
  have hc : starRingEnd ℂ x ≠ 0 := (map_ne_zero _).mpr hx
  have h2 : ((‖x‖ : ℝ) : ℂ) ^ 2 = x * starRingEnd ℂ x := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have h3 : H.emb (g : R.GG) z = x / starRingEnd ℂ x := (eq_div_iff hc).mpr h1
  rw [zpow_ofNat, div_pow, h2, h3]
  field_simp
end IsChiPsi
end Formalism.L2.Host
