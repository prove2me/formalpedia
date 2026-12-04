-- Prove2me | solution 1 for GlobalTheory.Mem.ReadEx.map_finPartI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:40:41.029157+00:00
-- url     : https://prove2.me/submissions/9a38ae07-7d75-445c-b28a-37023eb8b63d

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_af.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqOfMapEq
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_ff.hex_ec.Thm_GlobalTheory_Mem_Chr_Determ_exists_prod_inf_mul_finPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open Formalism.L2.DIV (AfE RInt congN congU intU suppAt inertAt wildAt ratId idF GoodPl)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ReadEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.ReadEx
theorem _root_.solution [IsTotallyComplex E] {ξ : HChar E} {n : ℕ} (hn : 0 < n) (h : ξ.OrderDvd n) (a : Ideles E) :
    ξ.1 (finPartI E a) = ξ.1 a := by
  obtain ⟨y, hy⟩ := Determ.exists_prod_inf_mul_finPart a
  have key : ∀ (w : InfinitePlace E) (x : (w.Completion)ˣ), ξ.1 (infIdele E w x) = 1 := fun w x => by
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e x) hn
    have hz' : (e.symm z) ^ n = x := by rw [← map_pow, hz, e.symm_apply_apply]
    have h0 : e.symm z ≠ 0 := fun h0 => x.ne_zero (by rw [← hz', h0, zero_pow hn.ne'])
    have hx : x = Units.mk0 _ h0 ^ n := Units.ext hz'.symm
    rw [hx, map_pow, map_pow]
    exact congrArg (fun χ : HChar E => χ.1 (infIdele E w (Units.mk0 _ h0))) h
  conv_rhs => rw [← hy, map_mul, map_prod, Finset.prod_eq_one fun w _ => key w _, one_mul]
end GlobalTheory.Mem.ReadEx
