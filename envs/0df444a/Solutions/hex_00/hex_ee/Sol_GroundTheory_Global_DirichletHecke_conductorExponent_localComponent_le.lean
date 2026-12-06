-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.conductorExponent_localComponent_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:57:47.808714+00:00
-- url     : https://prove2.me/submissions/eec335d8-78c3-4f11-84c0-293de0cadcee

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Theorems.hex_9d.hex_d9.Thm_GroundTheory_Global_Circle_noSmallSubgroups
import Theorems.hex_6b.hex_66.Thm_GroundTheory_Global_Cyclotomic_toZModPow_toPadicInt
import Theorems.hex_c6.hex_86.Thm_GroundTheory_Global_DirichletHecke_coe_heckeCharacter_apply
import Theorems.hex_0c.hex_1f.Thm_GroundTheory_Global_DirichletHecke_coe_units_inv
import Theorems.hex_dc.hex_8e.Thm_GroundTheory_Global_DirichletHecke_continuous_localComponent
import Theorems.hex_c4.hex_a1.Thm_GroundTheory_Global_DirichletHecke_mem_unitsLevel_iff
import Theorems.hex_b9.hex_cc.Thm_GroundTheory_Global_DirichletHecke_norm_inv_sub_one
import Theorems.hex_39.hex_f9.Thm_GroundTheory_Global_DirichletHecke_toZModPow_eq_one_of_norm_le
import Theorems.hex_18.hex_76.Thm_GroundTheory_Global_HeckeCharacter_localComponent_apply
import Theorems.hex_fa.hex_9f.Thm_GroundTheory_Global_HeckeCharacter_toIdele_apply
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_17.hex_b3.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding_of_ne
import Theorems.hex_76.hex_44.Thm_GroundTheory_Global_IdeleGroup_mem_standardOpenSubgroup
import Theorems.hex_ff.hex_59.Thm_GroundTheory_Global_RationalSymbol_padicRingEquiv_finiteProj
import Theorems.hex_7b.hex_59.Thm_GroundTheory_Global_RationalSymbol_prime_placeOf
import Theorems.hex_9a.hex_c3.Thm_GroundTheory_Global_RationalSymbol_toPadicInt_unitPart_mk
import Theorems.hex_64.hex_e2.Thm_GroundTheory_Global_unitsLevel_le_ker_iff
import Theorems.hex_1c.hex_5a.Thm_GroundTheory_LocalField_Abstract_ProfiniteInteger_castHom_proj
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
open scoped GroundTheory.LocalField.Abstract
namespace GroundTheory.Global
namespace Cyclotomic
open GroundTheory.LocalField.Abstract
section CRT
end CRT
end Cyclotomic
end GroundTheory.Global
end
section
open scoped GroundTheory.LocalField.Abstract
namespace GroundTheory.Global
namespace Cyclotomic
open GroundTheory.LocalField.Abstract
section CRT
end CRT
end Cyclotomic
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
namespace GroundTheory.Global
open NumberField IsDedekindDomain Topology
open scoped NumberField.AdeleRing
noncomputable section
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
namespace RationalIdeles
open IdeleGroup
end RationalIdeles
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
open Topology Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
  FractionalIdeal Function
open scoped NumberField.AdeleRing nonZeroDivisors
namespace GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace IdeleGroup
end IdeleGroup
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
end DirichletHecke
end
end GroundTheory.Global
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
section Local
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem localComponent_heckeCharacter_eq_one (v : HeightOneSpectrum (𝓞 ℚ))
    {a : (v.adicCompletion ℚ)ˣ} (ha : a ∈ unitsLevel v (N.factorization (prime v))) :
    (heckeCharacter χ).localComponent v a = 1 := by
  rw [mem_unitsLevel_iff] at ha
  obtain ⟨ha1, ha2⟩ := ha
  rw [HeckeCharacter.localComponent_apply, HeckeCharacter.toIdele_apply]
  refine Circle.ext ?_
  rw [Circle.coe_one, ← map_one χ]
  refine coe_heckeCharacter_mk_of_forall χ ⟨_, finiteEmbedding_mem_positiveSubgroup ha1⟩
    fun w hw ↦ ?_
  rw [map_one]
  by_cases hwv : w = v
  · subst hwv
    have hu : (((unitAt ⟨_, finiteEmbedding_mem_positiveSubgroup ha1⟩ w : ℤ_[prime w]ˣ) :
        ℤ_[prime w]) : ℚ_[prime w]) = padicRingEquiv w (a : w.adicCompletion ℚ) := by
      rw [coe_unitAt]
      change padicRingEquiv w (finiteProj w (finiteEmbedding w a) : w.adicCompletion ℚ) = _
      rw [finiteProj_finiteEmbedding]
    apply toZModPow_eq_one_of_norm_le
    rw [coe_units_inv, hu, norm_inv_sub_one ha1]
    exact ha2
  · rw [unitAt_eq_one (finiteProj_finiteEmbedding_of_ne hwv a), inv_one, Units.val_one, map_one]
end Local
end DirichletHecke
end
end GroundTheory.Global
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
theorem solution (v : HeightOneSpectrum (𝓞 ℚ)) :
    conductorExponent v ((heckeCharacter χ).localComponent v : (v.adicCompletion ℚ)ˣ →* Circle) ≤
      N.factorization (prime v) := by
  exact (unitsLevel_le_ker_iff v Circle.noSmallSubgroups _ (continuous_localComponent χ v)).1
    fun _ ha ↦ localComponent_heckeCharacter_eq_one χ v ha
