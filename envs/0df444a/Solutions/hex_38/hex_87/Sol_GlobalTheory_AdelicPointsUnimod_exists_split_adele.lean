-- Prove2me | solution 1 for GlobalTheory.AdelicPointsUnimod.exists_split_adele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:50:09.165278+00:00
-- url     : https://prove2.me/submissions/4542a765-6aa5-468f-a70f-4d92106dfbb1

import Mathlib
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
open Formalism.UG (UJ cT intAd)
open scoped TensorProduct NNReal ENNReal Pointwise RestrictedProduct
noncomputable section
open GlobalTheory GlobalTheory.AdelicPointsUnimod
variable (F : Type) [Field F] [NumberField F]
variable {F}
namespace GlobalTheory.AdelicPointsUnimod
theorem _root_.solution {κ : Type} [Finite κ] (a : κ → AF F) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (p : AF F →ₐ[F] R) (e : AF F),
    IsArtinianRing R ∧ Function.Surjective p ∧ p e = 1 ∧ (∀ x, p x = 0 → e * x = 0) ∧
      ∀ k, (1 - e) * a k ∈ intFin F := by
  classical
  let S := ⋃ k, {v : HeightOneSpectrum (𝓞 F) | (a k).2 v ∉ v.adicCompletionIntegers F}
  have hS : S.Finite := Set.finite_iUnion fun k => Filter.eventually_cofinite.1 (a k).2.2
  haveI : Finite S := hS.to_subtype
  let p : AF F →ₐ[F] (Ainf F × ∀ v : S, v.1.adicCompletion F) :=
    { toFun := fun x => (x.1, fun v => x.2 v.1)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let s : (∀ v : S, v.1.adicCompletion F) → Af F := fun y =>
    ⟨fun v => if h : v ∈ S then y ⟨v, h⟩ else 0, by
      filter_upwards [hS.compl_mem_cofinite] with v hv
      rw [dif_neg hv]
      exact zero_mem _⟩
  have hs : ∀ x y, p ((x, s y) : Ainf F × Af F) = (x, y) := fun x y => Prod.ext rfl (funext fun v => dif_pos v.2)
  have hs1 : ∀ v, s 1 v = if v ∈ S then 1 else 0 := fun v => by
    show dite _ _ _ = _
    split_ifs <;> rfl
  haveI : IsArtinianRing (Ainf F) := inferInstanceAs (IsArtinianRing (∀ v : InfinitePlace F, v.Completion))
  refine ⟨_, inferInstance, inferInstance, p, ((1, s 1) : Ainf F × Af F), inferInstance, fun y => ⟨_, hs y.1 y.2⟩,
    hs 1 1, fun x hx => Prod.ext ?_ ?_, fun k => ⟨?_, fun v => ?_⟩⟩
  · show 1 * x.1 = 0
    rw [one_mul]
    exact congrArg Prod.fst hx
  · refine FiniteAdeleRing.ext _ fun v => ?_
    show s 1 v * x.2 v = 0
    rw [hs1]
    split_ifs with h
    · rw [one_mul]
      exact congrFun (congrArg Prod.snd hx) ⟨v, h⟩
    · exact zero_mul _
  · show (1 - 1) * (a k).1 = 0
    rw [sub_self, zero_mul]
  · show (1 - s 1 v) * (a k).2 v ∈ _
    rw [hs1]
    split_ifs with h
    · rw [sub_self, zero_mul]
      exact zero_mem _
    · rw [sub_zero, one_mul]
      exact not_not.1 fun h' => h (Set.mem_iUnion.2 ⟨k, h'⟩)
end GlobalTheory.AdelicPointsUnimod
