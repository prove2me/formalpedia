-- Prove2me | solution 1 for OAI.ShortEgyptian.binary_unitSum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-16T03:35:03.107136+00:00
-- url     : https://prove2.me/submissions/676dc2b1-4049-4464-8f34-dc33044278d8

-- Generated from openai/math@1581d4c lean/OAI/NumberTheory/ShortEgyptian/TerminalExpansion.lean:L25-L49
-- (upload_full_project.md Phase 4): solution for node OAI.ShortEgyptian.binary_unitSum. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_3c.hex_31.Def_ShortEgyptianFractions
import Definitions.hex_b3.hex_24.Def_OAI_NumberTheory_ShortEgyptian_Basic
import Definitions.hex_b1.hex_00.Def_OAI_NumberTheory_ShortEgyptian_FirstDerivative
import Definitions.hex_7a.hex_6d.Def_OAI_NumberTheory_ShortEgyptian_ReciprocalDifferences
import Definitions.hex_c6.hex_de.Def_OAI_NumberTheory_ShortEgyptian_IntervalDifferencing
import Definitions.hex_1b.hex_36.Def_OAI_NumberTheory_ShortEgyptian_IteratedDifferencing
import Definitions.hex_e3.hex_5e.Def_OAI_NumberTheory_ShortEgyptian_ParameterBounds
import Definitions.hex_b6.hex_9c.Def_OAI_NumberTheory_ShortEgyptian_FourierDiscrepancy
import Definitions.hex_f4.hex_b3.Def_OAI_NumberTheory_ShortEgyptian_WindowSpectrum
import Definitions.hex_12.hex_12.Def_OAI_NumberTheory_ShortEgyptian_WindowDiscrepancy
import Definitions.hex_f8.hex_ae.Def_OAI_NumberTheory_ShortEgyptian_EmpiricalDiscrepancy
import Definitions.hex_ae.hex_7f.Def_OAI_NumberTheory_ShortEgyptian_DivisorWeights
import Definitions.hex_e4.hex_7d.Def_OAI_NumberTheory_ShortEgyptian_TruncatedDivisors
import Definitions.hex_3b.hex_df.Def_OAI_NumberTheory_ShortEgyptian_SmoothBounds
import Definitions.hex_92.hex_35.Def_OAI_NumberTheory_ShortEgyptian_DivisorMoments
import Definitions.hex_11.hex_2f.Def_OAI_NumberTheory_ShortEgyptian_PrimeLists
import Definitions.hex_79.hex_d3.Def_OAI_NumberTheory_ShortEgyptian_PrimeProducts
import Definitions.hex_f0.hex_c1.Def_OAI_NumberTheory_ShortEgyptian_HammingDistance
import Definitions.hex_e4.hex_f7.Def_OAI_NumberTheory_ShortEgyptian_SamplePartitions
import Definitions.hex_9d.hex_a4.Def_OAI_NumberTheory_ShortEgyptian_ProductCorrelations
import Definitions.hex_9e.hex_c1.Def_OAI_NumberTheory_ShortEgyptian_ListSelection
import Definitions.hex_cf.hex_95.Def_OAI_NumberTheory_ShortEgyptian_LevelSelection
import Definitions.hex_b6.hex_43.Def_OAI_NumberTheory_ShortEgyptian_ListConstruction
import Definitions.hex_09.hex_aa.Def_OAI_NumberTheory_ShortEgyptian_ScaleGeometry
import Definitions.hex_8a.hex_73.Def_OAI_NumberTheory_ShortEgyptian_ScaleBounds
import Definitions.hex_32.hex_90.Def_OAI_NumberTheory_ShortEgyptian_ResidueSystem

-- ---- from OAI.NumberTheory.ShortEgyptian.TerminalExpansion ----
namespace OAI

namespace ShortEgyptian

attribute [local instance] scaleFinDecidableEq

open scoped BigOperators
open Finset Classical

lemma binary_unitSum (a M u : ℕ) (hM : 0 < M) (hd : 2^a ∣ M) (hu : u ≤ 2^a) :
    ∃ ns : List ℕ, (∀ n ∈ ns, 0 < n) ∧ unitSum ns = (u:ℚ)/M ∧ ns.length ≤ a+1 := by
  induction a generalizing u with
  | zero =>
    have hu' : u = 0 ∨ u = 1 := by norm_num at hu; omega
    rcases hu' with rfl | rfl
    · exact ⟨[],by simp,by simp,by simp⟩
    · exact ⟨[M],by simpa using hM,by simp,by simp⟩
  | succ a ih =>
    have hd' : 2^a ∣ M := (pow_dvd_pow 2 (by omega : a ≤ a+1)).trans hd
    by_cases hsmall : u ≤ 2^a
    · obtain ⟨ns,hns,heq,hlen⟩ := ih u hd' hsmall
      exact ⟨ns,hns,heq,by omega⟩
    · have hpow : 0 < 2^a := by positivity
      have hdpos : 0 < M/2^a := Nat.div_pos (Nat.le_of_dvd hM hd') hpow
      have hur : u-2^a ≤ 2^a := by rw [pow_succ] at hu; omega
      obtain ⟨ns,hns,heq,hlen⟩ := ih (u-2^a) hd' hur
      refine ⟨(M/2^a)::ns,by simpa using And.intro hdpos hns,?_,by simpa using Nat.succ_le_succ hlen⟩
      rw [unitSum_cons,heq]
      have hdiv : ((M/2^a:ℕ):ℚ)*(2:ℚ)^a = M := by exact_mod_cast Nat.div_mul_cancel hd'
      have huQ : (u:ℚ) = (u-2^a:ℕ)+(2:ℚ)^a := by exact_mod_cast (Nat.sub_add_cancel (by omega : 2^a ≤ u)).symm
      have hMq : (M:ℚ) ≠ 0 := by exact_mod_cast hM.ne'
      have hdq : ((M/2^a:ℕ):ℚ) ≠ 0 := by exact_mod_cast hdpos.ne'
      field_simp
      nlinarith

end ShortEgyptian

end OAI

-- ---- platform node ----
open OAI OAI.ShortEgyptian
attribute [local instance] scaleFinDecidableEq
open scoped BigOperators
open Finset Classical


theorem solution : type_of% @_root_.OAI.ShortEgyptian.binary_unitSum := @_root_.OAI.ShortEgyptian.binary_unitSum
