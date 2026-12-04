-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.frobIdele_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:16:50.494572+00:00
-- url     : https://prove2.me/submissions/bb14adc6-fb5d-45dc-bcd5-f708ea45f252

import Mathlib
import Definitions.hex_b5.hex_6f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeDefs
import Definitions.hex_28.hex_8e.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeLocal
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_17.hex_b3.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding_of_ne
import Theorems.hex_07.hex_3a.Thm_GroundTheory_Global_RationalSymbol_coe_primeRat
import Theorems.hex_fb.hex_58.Thm_GroundTheory_Global_RationalSymbol_padicRingEquiv_finiteProj_diagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.RationalSymbol.coe_primeRat



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution (v : HeightOneSpectrum (𝓞 ℚ)) :
    (diagonal ℚ (primeRat v))⁻¹ * finiteEmbedding v (uniformizer v) ∈
      RationalIdeles.positiveSubgroup := by
  refine mem_positiveSubgroup_of (fun w ↦ ?_) ?_
  · by_cases hw : w = v
    · subst hw
      rw [map_mul, map_inv, finiteProj_finiteEmbedding, uniformizer, inv_mul_cancel, Units.val_one,
        map_one, norm_one]
    · rw [map_mul, map_inv, finiteProj_finiteEmbedding_of_ne hw, mul_one, Units.val_inv_eq_inv_val,
        map_inv₀, norm_inv, padicRingEquiv_finiteProj_diagonal, coe_primeRat, Rat.cast_natCast,
        Padic.norm_natCast_eq_one_iff.2 (coprime_prime hw), inv_one]
  · rw [map_mul, map_inv, realPart_finiteEmbedding, mul_one, Units.val_inv_eq_inv_val,
      RationalIdeles.realPart_diagonal, coe_primeRat]
    exact inv_pos.2 (by exact_mod_cast (Fact.out : (prime v).Prime).pos)
end GroundTheory.Global.DirichletHecke
