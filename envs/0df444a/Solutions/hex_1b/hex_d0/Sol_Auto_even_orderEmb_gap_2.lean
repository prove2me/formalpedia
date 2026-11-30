-- Prove2me | solution 2 for Auto.even_orderEmb_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:59:00.123249+00:00
-- url     : https://prove2.me/submissions/1b1b0267-3bb8-46e0-9e84-db5d4e14a0f6

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {J : ℕ} (s : Finset (Fin J)) :
    ∀ i j : Fin ((s.filter fun x ↦ x.val % 2 = 0).card), i < j →
      ((s.filter fun x ↦ x.val % 2 = 0).orderEmbOfFin rfl i).val + 1 <
        ((s.filter fun x ↦ x.val % 2 = 0).orderEmbOfFin rfl j).val := by
  intro i j hij
  let t := s.filter fun x ↦ x.val % 2 = 0
  have hlt : t.orderEmbOfFin rfl i < t.orderEmbOfFin rfl j :=
    (t.orderEmbOfFin rfl).strictMono hij
  have hi : (t.orderEmbOfFin rfl i).val % 2 = 0 := by
    have hmem := Finset.orderEmbOfFin_mem t rfl i
    exact (Finset.mem_filter.mp hmem).2
  have hj : (t.orderEmbOfFin rfl j).val % 2 = 0 := by
    have hmem := Finset.orderEmbOfFin_mem t rfl j
    exact (Finset.mem_filter.mp hmem).2
  have himod : (t.orderEmbOfFin rfl i).val % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hjmod : (t.orderEmbOfFin rfl j).val % 2 < 2 := Nat.mod_lt _ (by norm_num)
  exact_mod_cast (by omega : (t.orderEmbOfFin rfl i).val + 1 <
    (t.orderEmbOfFin rfl j).val)
end Auto
