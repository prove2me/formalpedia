-- Prove2me | solution 1 for Sensitivity213981Formal.ThreeBoundMinmaxNumeric.Endpoint22.arithmetic_fast52
-- status  : ACCEPTED   (prove)
-- author  : @yousofy
-- created : 2026-10-26T23:40:54.18596+00:00
-- url     : https://prove2.me/submissions/514027a0-50bd-47ef-a25a-feb50c5fb1f0

import Definitions.hex_ed.hex_a3.Def_Sensitivity213981Formal_Endpoint22AnnotatedData
import Definitions.hex_50.hex_0f.Def_Sensitivity213981Formal_Endpoint22AnnotatedData011
import Definitions.hex_28.hex_6d.Def_Sensitivity213981Formal_Endpoint22AnnotatedData028
import Definitions.hex_e5.hex_c9.Def_Sensitivity213981Formal_Endpoint22AnnotatedData041
import Definitions.hex_58.hex_0c.Def_Sensitivity213981Formal_Endpoint22AnnotatedData046
import Definitions.hex_56.hex_ff.Def_Sensitivity213981Formal_Endpoint22AnnotatedData059
import Definitions.hex_4c.hex_f3.Def_Sensitivity213981Formal_Endpoint22AnnotatedData068
import Definitions.hex_e3.hex_1b.Def_Sensitivity213981Formal_Endpoint22AnnotatedData072
import Definitions.hex_0c.hex_7a.Def_Sensitivity213981Formal_Endpoint22AnnotatedData087
import Definitions.hex_e9.hex_07.Def_Sensitivity213981Formal_Endpoint22AnnotatedData089
import Definitions.hex_35.hex_4c.Def_Sensitivity213981Formal_Endpoint22AnnotatedData091
import Definitions.hex_7a.hex_67.Def_Sensitivity213981Formal_Endpoint22AnnotatedData092
import Definitions.hex_2e.hex_cd.Def_Sensitivity213981Formal_Endpoint22EnvelopeData
import Definitions.hex_96.hex_22.Def_Sensitivity213981Formal_Endpoint22FastTree
import Definitions.hex_27.hex_a6.Def_Sensitivity213981Formal_Endpoint22StrictPacked
import Definitions.hex_a0.hex_4f.Def_Sensitivity213981Formal_Endpoint22StrictTree
import Definitions.hex_f0.hex_a4.Def_Sensitivity213981Formal_Namespaces
import Definitions.hex_a8.hex_3f.Def_Sensitivity213981Formal_NamespacesComplete
import Definitions.hex_55.hex_4a.Def_Sensitivity213981Formal_UploadAnnotationBatch000
import Definitions.hex_94.hex_11.Def_Sensitivity213981Formal_UploadAnnotationBatch002
import Definitions.hex_31.hex_7b.Def_Sensitivity213981Formal_UploadAnnotationBatch003
import Definitions.hex_d4.hex_f8.Def_Sensitivity213981Formal_UploadAnnotationBatch004
import Definitions.hex_00.hex_39.Def_Sensitivity213981Formal_UploadAnnotationBatch006
import Definitions.hex_f1.hex_bc.Def_Sensitivity213981Formal_UploadAnnotationBatch007
import Definitions.hex_7e.hex_a1.Def_Sensitivity213981Formal_UploadAnnotationBatch008
import Definitions.hex_dc.hex_58.Def_Sensitivity213981Formal_UploadAnnotationBatch009
import Definitions.hex_f1.hex_ad.Def_Sensitivity213981Formal_UploadAnnotationBatch010
import Definitions.hex_8f.hex_cd.Def_Sensitivity213981Formal_UploadAnnotationBatch011
import Definitions.hex_c1.hex_d3.Def_Sensitivity213981Formal_UploadAnnotationBatch012
import Definitions.hex_ca.hex_95.Def_Sensitivity213981Formal_UploadAnnotationBatch013
import Definitions.hex_e7.hex_e3.Def_Sensitivity213981Formal_UploadAnnotationBatch014
import Definitions.hex_98.hex_d4.Def_Sensitivity213981Formal_UploadAnnotationBatch015
import Definitions.hex_4e.hex_9c.Def_Sensitivity213981Formal_UploadAnnotationBatch016
import Definitions.hex_c6.hex_52.Def_Sensitivity213981Formal_UploadAnnotationBatch017
import Definitions.hex_38.hex_a9.Def_Sensitivity213981Formal_UploadAnnotationBatch018
import Definitions.hex_7c.hex_fc.Def_Sensitivity213981Formal_UploadAnnotationBatch019
import Definitions.hex_90.hex_c6.Def_Sensitivity213981Formal_UploadAnnotationBatch020
import Definitions.hex_c2.hex_54.Def_Sensitivity213981Formal_UploadAnnotationBatch021
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Theorems.hex_41.hex_63.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_0
import Theorems.hex_ec.hex_8d.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_1
import Theorems.hex_9e.hex_4c.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_10
import Theorems.hex_ce.hex_2a.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_11
import Theorems.hex_37.hex_12.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_12
import Theorems.hex_39.hex_f4.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_13
import Theorems.hex_c8.hex_7d.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_14
import Theorems.hex_f6.hex_26.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_15
import Theorems.hex_cd.hex_aa.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_16
import Theorems.hex_f7.hex_19.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_17
import Theorems.hex_7b.hex_26.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_2
import Theorems.hex_92.hex_ce.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_25
import Theorems.hex_17.hex_fb.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_26
import Theorems.hex_28.hex_07.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_27
import Theorems.hex_74.hex_86.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_28
import Theorems.hex_3f.hex_a0.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_29
import Theorems.hex_fe.hex_da.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_3
import Theorems.hex_63.hex_0f.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_30
import Theorems.hex_b5.hex_2a.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_31
import Theorems.hex_cf.hex_53.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_32
import Theorems.hex_5c.hex_aa.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_33
import Theorems.hex_f3.hex_45.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_34
import Theorems.hex_9c.hex_c9.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_40
import Theorems.hex_ee.hex_47.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_41
import Theorems.hex_a4.hex_e0.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_42
import Theorems.hex_2f.hex_ec.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_43
import Theorems.hex_fe.hex_91.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_44
import Theorems.hex_64.hex_66.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_46
import Theorems.hex_5e.hex_41.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_47
import Theorems.hex_83.hex_a5.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_48
import Theorems.hex_c3.hex_c0.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_49
import Theorems.hex_fe.hex_c6.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_50
import Theorems.hex_4e.hex_17.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_51
import Theorems.hex_29.hex_81.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_52
import Theorems.hex_32.hex_f5.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_57
import Theorems.hex_f2.hex_b9.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_58
import Theorems.hex_6e.hex_21.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_59
import Theorems.hex_14.hex_bd.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_60
import Theorems.hex_1d.hex_c5.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_61
import Theorems.hex_5d.hex_0e.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_62
import Theorems.hex_82.hex_e8.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_63
import Theorems.hex_58.hex_34.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_67
import Theorems.hex_b2.hex_a2.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_68
import Theorems.hex_7c.hex_d1.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_69
import Theorems.hex_3e.hex_85.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_70
import Theorems.hex_0a.hex_2b.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_72
import Theorems.hex_9b.hex_0a.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_73
import Theorems.hex_1e.hex_af.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_74
import Theorems.hex_81.hex_a0.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_75
import Theorems.hex_ea.hex_63.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_76
import Theorems.hex_71.hex_c3.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_77
import Theorems.hex_75.hex_db.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_78
import Theorems.hex_61.hex_38.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_79
import Theorems.hex_23.hex_61.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_8
import Theorems.hex_7c.hex_30.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_80
import Theorems.hex_27.hex_8e.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_81
import Theorems.hex_5d.hex_3a.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_83
import Theorems.hex_90.hex_a4.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_84
import Theorems.hex_dd.hex_d6.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_85
import Theorems.hex_f8.hex_f6.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_87
import Theorems.hex_9e.hex_33.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_88
import Theorems.hex_85.hex_7f.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_89
import Theorems.hex_f9.hex_d2.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_9
import Theorems.hex_f3.hex_42.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_90
import Theorems.hex_8c.hex_e0.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_91
import Theorems.hex_cf.hex_6f.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_92
import Theorems.hex_a8.hex_d4.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_93
import Theorems.hex_7b.hex_a3.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_94
import Theorems.hex_82.hex_39.Thm_Sensitivity213981Formal_ThreeBoundMinmaxNumeric_Endpoint22_arithmetic_block_52_95


namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ThreeBoundEndpoint22Packed
open ThreeBoundRankCached ThreeBoundRankAnnotated





theorem Tree.fastCheck_branch (deny q : ℕ) (values : CostValues) (bound bits : ℕ)
    (pivot : List ℕ) (left right : ThreeBoundRankAnnotated.Tree)
    (hl : Tree.fastCheck deny q values bound left=true)
    (hr : Tree.fastCheck deny q values bound right=true) :
    Tree.fastCheck deny q values bound (.branch bits pivot left right)=true := by
  simp only [Tree.fastCheck]
  split
  · rfl
  · simp only [hl,hr,Bool.true_and]



end ThreeBoundEndpoint22Packed


end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section
/- Exact eager evaluation of the packed scalar arithmetic. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ThreeBoundEndpoint22Strict
open ThreeBoundNumeric (maximum)
open ThreeBoundRankCached ThreeBoundEndpoint22Packed ThreeBoundEndpoint22Records



theorem withNat_eq {α : Sort _} (n : ℕ) (f : ℕ → α) : withNat n f=f n := by
  cases n <;> rfl



theorem fastDigit_eq (code k : ℕ) : fastDigit code k=(code/(16^k))%16 := by
  unfold fastDigit
  rw [Nat.shiftRight_eq_div_pow,show (15:ℕ)=2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  have hp : (16:ℕ)^k=2^(4*k) := by
    rw [show (16:ℕ)=2^4 from rfl,← pow_mul]
  rw [← hp]



theorem fastRecord_eq (code : ℕ) : fastRecord code=codeRecord code := by
  funext k
  simp only [fastRecord,codeRecord,decodeDigit,fastDigit_eq]



theorem fastCap_eq (code e k : ℕ) : fastCap code e k=packedCap code e k := by
  unfold fastCap packedCap
  rw [Nat.shiftRight_eq_div_pow,show (63:ℕ)=2^6-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  have hp : (64:ℕ)^(4*e+k)=2^(6*(4*e+k)) := by
    rw [show (64:ℕ)=2^6 from rfl,← pow_mul]
  rw [← hp]



theorem strictNegativeCost_eq (q code e : ℕ) (values : CostValues) :
    strictNegativeCost q code e values=packedNegativeCost q code e values := by
  cases q with
  | zero => simp only [strictNegativeCost,withNat_eq,fastCap_eq,packedNegativeCost]
  | succ q =>
      cases q with
      | zero => simp only [strictNegativeCost,withNat_eq,fastCap_eq,packedNegativeCost]
      | succ q =>
          cases q with
          | zero => simp only [strictNegativeCost,withNat_eq,fastCap_eq,packedNegativeCost]
          | succ q => simp only [strictNegativeCost,withNat_eq,fastCap_eq,packedNegativeCost]



theorem strictCodeCheck_eq (q capcode : ℕ) (values : CostValues) (bound code : ℕ) :
    strictCodeCheck q capcode values bound code=packedCodeCheck q capcode values bound code := by
  simp only [strictCodeCheck,withNat_eq,fastRecord_eq,strictNegativeCost_eq,packedCodeCheck,packedVariableCost]
  rfl

end ThreeBoundEndpoint22Strict


end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ThreeBoundEndpoint22Strict
open ThreeBoundRankCached ThreeBoundRankAnnotated



theorem Tree.strictCheck_eq (deny q : ℕ) (values : CostValues) (bound : ℕ)
    (t : ThreeBoundRankAnnotated.Tree) :
    Tree.strictCheck deny q values bound t=ThreeBoundEndpoint22Packed.Tree.fastCheck deny q values bound t := by
  induction t with
  | leaf bits key code =>
      simp only [Tree.strictCheck,ThreeBoundEndpoint22Packed.Tree.fastCheck,strictCodeCheck_eq]
  | branch bits pivot left right hl hr =>
      simp only [Tree.strictCheck,ThreeBoundEndpoint22Packed.Tree.fastCheck,hl,hr]





end ThreeBoundEndpoint22Strict


end
end Sensitivity213981Formal

namespace Sensitivity213981Formal
section

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 2000000
set_option Elab.async false
namespace ThreeBoundMinmaxNumeric.Endpoint22
open ThreeBoundEndpoint22Records ThreeBoundRankAnnotated
theorem arithmetic_block_52_4 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated4=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated4=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_5 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated5=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated5=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_6 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated6=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated6=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_7 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated7=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated7=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_18 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated18=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated18=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_19 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated19=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated19=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_20 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated20=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated20=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_21 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated21=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated21=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_22 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated22=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated22=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_23 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated23=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated23=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_24 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated24=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated24=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_35 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated35=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated35=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_36 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated36=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated36=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_37 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated37=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated37=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_38 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated38=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated38=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_39 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated39=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated39=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_45 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated45=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated45=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_53 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated53=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated53=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_54 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated54=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated54=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_55 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated55=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated55=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_56 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated56=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated56=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_64 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated64=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated64=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_65 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated65=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated65=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_66 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated66=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated66=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_71 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated71=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated71=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_82 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated82=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated82=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_block_52_86 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated86=true := by
  have h : ThreeBoundEndpoint22Strict.Tree.strictCheck deny52 3 values52 bound52 annotated86=true := by decide +kernel
  simpa only [ThreeBoundEndpoint22Strict.Tree.strictCheck_eq] using h

theorem arithmetic_fast52 : ThreeBoundEndpoint22Packed.Tree.fastCheck deny52 3 values52 bound52 annotated=true := by
  unfold annotated
  apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
  ·
    apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
    ·
      apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
      ·
        apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_0
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_1
              ·
                exact arithmetic_block_52_2
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_3
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_4
              ·
                exact arithmetic_block_52_5
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_6
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_7
              ·
                exact arithmetic_block_52_8
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_9
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_10
              ·
                exact arithmetic_block_52_11
      ·
        apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_12
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_13
              ·
                exact arithmetic_block_52_14
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_15
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_16
              ·
                exact arithmetic_block_52_17
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_18
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_19
              ·
                exact arithmetic_block_52_20
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_21
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_22
              ·
                exact arithmetic_block_52_23
    ·
      apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
      ·
        apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_24
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_25
              ·
                exact arithmetic_block_52_26
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_27
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_28
              ·
                exact arithmetic_block_52_29
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_30
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_31
              ·
                exact arithmetic_block_52_32
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_33
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_34
              ·
                exact arithmetic_block_52_35
      ·
        apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_36
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_37
              ·
                exact arithmetic_block_52_38
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_39
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_40
              ·
                exact arithmetic_block_52_41
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_42
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_43
              ·
                exact arithmetic_block_52_44
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_45
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_46
              ·
                exact arithmetic_block_52_47
  ·
    apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
    ·
      apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
      ·
        apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_48
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_49
              ·
                exact arithmetic_block_52_50
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_51
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_52
              ·
                exact arithmetic_block_52_53
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_54
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_55
              ·
                exact arithmetic_block_52_56
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_57
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_58
              ·
                exact arithmetic_block_52_59
      ·
        apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_60
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_61
              ·
                exact arithmetic_block_52_62
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_63
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_64
              ·
                exact arithmetic_block_52_65
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_66
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_67
              ·
                exact arithmetic_block_52_68
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_69
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_70
              ·
                exact arithmetic_block_52_71
    ·
      apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
      ·
        apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_72
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_73
              ·
                exact arithmetic_block_52_74
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_75
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_76
              ·
                exact arithmetic_block_52_77
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_78
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_79
              ·
                exact arithmetic_block_52_80
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_81
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_82
              ·
                exact arithmetic_block_52_83
      ·
        apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_84
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_85
              ·
                exact arithmetic_block_52_86
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_87
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_88
              ·
                exact arithmetic_block_52_89
        ·
          apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_90
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_91
              ·
                exact arithmetic_block_52_92
          ·
            apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
            ·
              exact arithmetic_block_52_93
            ·
              apply ThreeBoundEndpoint22Packed.Tree.fastCheck_branch
              ·
                exact arithmetic_block_52_94
              ·
                exact arithmetic_block_52_95


end ThreeBoundMinmaxNumeric.Endpoint22


end
end Sensitivity213981Formal

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem solution :
@Eq.{1} Bool
  (Sensitivity213981Formal.ThreeBoundEndpoint22Packed.Tree.fastCheck
    Sensitivity213981Formal.ThreeBoundMinmaxNumeric.Endpoint22.deny52
    (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
    Sensitivity213981Formal.ThreeBoundMinmaxNumeric.Endpoint22.values52
    Sensitivity213981Formal.ThreeBoundMinmaxNumeric.Endpoint22.bound52
    Sensitivity213981Formal.ThreeBoundEndpoint22Records.annotated)
  Bool.true := @Sensitivity213981Formal.ThreeBoundMinmaxNumeric.Endpoint22.arithmetic_fast52
