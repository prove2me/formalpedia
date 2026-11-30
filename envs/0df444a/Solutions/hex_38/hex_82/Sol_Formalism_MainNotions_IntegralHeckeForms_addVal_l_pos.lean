-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.addVal_l_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:35:28.558483+00:00
-- url     : https://prove2.me/submissions/9c263a8b-62a6-4b3c-a448-d5406915f7e8

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_5f.hex_d2.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCutOperator
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_c0.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWExportTransfer
import Definitions.hex_e7.hex_f3.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWLengthBaseChange
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace Formalism.MainNotions.IntegralHeckeForms
theorem _root_.solution (i : X.Tw) (k : ℕ) [CharZero (FractionRing (X.O i))] :
    0 < (IsDiscreteValuationRing.addVal (X.Ok i k) ((X.l i : ℕ) : X.Ok i k)).toNat := by
  have hinj := X.Ok_inj i k
  have : Module.Finite (X.O i) (X.Ok i k) := X.Ok_fin i k
  have h0 : ((X.l i : ℕ) : X.O i) ≠ 0 := by
    intro h
    apply (Nat.cast_ne_zero (R := FractionRing (X.O i))).2 (X.lPrime i).out.ne_zero
    rw [← map_natCast (algebraMap (X.O i) (FractionRing (X.O i))), h, map_zero]
  have hne : ((X.l i : ℕ) : X.Ok i k) ≠ 0 := by
    rw [← map_natCast (algebraMap (X.O i) (X.Ok i k))]
    exact (map_ne_zero_iff _ hinj).2 h0
  have hnu : ¬ IsUnit ((X.l i : ℕ) : X.Ok i k) := by
    have : FaithfulSMul (X.O i) (X.Ok i k) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    have hl : IsLocalHom (algebraMap (X.O i) (X.Ok i k)) := inferInstance
    intro hu
    rw [← map_natCast (algebraMap (X.O i) (X.Ok i k))] at hu
    exact (IsLocalRing.mem_maximalIdeal _).1 (X.O_l i) (hl.map_nonunit _ hu)
  have h1 : IsDiscreteValuationRing.addVal (X.Ok i k) ((X.l i : ℕ) : X.Ok i k) ≠ 0 :=
    fun h => hnu (IsDiscreteValuationRing.addVal_eq_zero_iff.1 h)
  have h2 : IsDiscreteValuationRing.addVal (X.Ok i k) ((X.l i : ℕ) : X.Ok i k) ≠ ⊤ :=
    fun h => hne (IsDiscreteValuationRing.addVal_eq_top_iff.1 h)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h2
  rw [← hn] at h1 ⊢
  rw [ENat.toNat_natCast]
  exact Nat.pos_of_ne_zero (by exact_mod_cast h1)
end Formalism.MainNotions.IntegralHeckeForms
