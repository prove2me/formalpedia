-- Prove2me | solution 1 for Formalism.L2.Col.mem_localization_globalLattice_mul_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:38:14.860547+00:00
-- url     : https://prove2.me/submissions/c55e79b5-72ce-4236-82d2-71fa3932792e

import Mathlib
import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_Columns_MtHeckeKv
import Definitions.hex_32.hex_37.Def_Formalism_LocalToGlobal_Columns_MtHeckeLoc
import Theorems.hex_b2.hex_e5.Thm_Formalism_L2_Col_mhl_intAt_iff_of_prV
import Theorems.hex_a4.hex_43.Thm_Formalism_L2_Col_mem_localization_globalLattice_iff
import Theorems.hex_af.hex_7d.Thm_Formalism_L2_Col_mhl_intAt_mul_int
import Theorems.hex_0c.hex_2f.Thm_Formalism_L2_Col_mhl_intAt_inv_unit
import Theorems.hex_65.hex_97.Thm_Formalism_L2_Col_mhl_prV_pullV_eta
import Theorems.hex_dd.hex_32.Thm_Formalism_L2_Col_mhlA_inv
import Theorems.hex_88.hex_6a.Thm_Formalism_L2_Col_tud_isOver_conj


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} [NeZero n] {v : HeightOneSpectrum (𝓞 F)} {Pb : Pl E} (U : MhlUnif Pb) (k : ℕ)
namespace Formalism.L2.Col
theorem _root_.solution (hov : IsOver v Pb) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) {z : Fin n → E}
    (hz : z ∈ localization₂ (conjPrime₂ Pb).asIdeal (Formalism.UG.CS.globLat x (stdLat E n))) :
    z ∈ localization₂ (conjPrime₂ Pb).asIdeal (Formalism.UG.CS.globLat (x * ((mhlEta hc n v U.hπ0 k : UAd hc n) :
      GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) (stdLat E n)) := by
  have hov' := tud_isOver_conj hc hov
  rw [mem_localization_globalLattice_iff] at hz ⊢
  intro i
  rw [mhl_intAt_iff_of_prV hov' (mhl_prV_pullV_eta hc v U.hπ0 k x z i)]
  unfold mhlDiag
  split_ifs
  · rw [mhlA_inv, map_mul, mul_assoc]
    exact mhl_intAt_inv_unit U.hπP (mhl_intAt_mul_int _ (hz i))
  · rw [inv_one, map_one, one_mul]
    exact hz i
end Formalism.L2.Col
