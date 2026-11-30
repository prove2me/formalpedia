-- Prove2me | solution 1 for Formalism.MainNotions.IntegralHeckeForms.Idx.exists_ram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:02:12.808906+00:00
-- url     : https://prove2.me/submissions/18d9a099-8745-4dc8-84ff-18636f07c778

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
open Formalism.MainNotions.IntegralHeckeForms.Idx
open Formalism.IrreducibleCountingLemmas.TW (relLen)
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn lenR)
open scoped TensorProduct
variable {R R' W W' : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] [Module R' W'] [IsScalarTower R R' W']
variable {ι : W →ₗ[R] W'}
variable (hι : IsBaseChange R' ι)
namespace Formalism.MainNotions.IntegralHeckeForms.Idx
theorem _root_.solution (hinj : Function.Injective (algebraMap R R')) [Algebra.IsIntegral R R'] :
    ∃ (ϖ : R) (ϖ' : R') (u : R'ˣ) (e : ℕ), Irreducible ϖ ∧ Irreducible ϖ' ∧
      algebraMap R R' ϖ = (u : R') * ϖ' ^ e ∧ 0 < e := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible R'
  have hne : algebraMap R R' ϖ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]; exact hϖ.ne_zero
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hϖ'
  refine ⟨ϖ, ϖ', u, e, hϖ, hϖ', hu, ?_⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exfalso
    have : FaithfulSMul R R' := (faithfulSMul_iff_algebraMap_injective R R').mpr hinj
    have hl : IsLocalHom (algebraMap R R') := inferInstance
    refine hϖ.not_isUnit (hl.map_nonunit ϖ ?_)
    rw [hu, pow_zero, mul_one]
    exact u.isUnit
  · exact he
end Formalism.MainNotions.IntegralHeckeForms.Idx
