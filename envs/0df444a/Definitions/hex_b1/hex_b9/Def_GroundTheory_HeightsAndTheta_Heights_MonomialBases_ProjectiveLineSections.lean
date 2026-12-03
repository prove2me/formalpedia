-- Prove2me | Definitions.hex_b1.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections
-- name    : GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T02:28:36.517139+00:00
-- url     : https://prove2.me/theorems/b1b913d1-2db6-58d1-b2e4-c151fa11edd3
-- title:
--   Projective Line Sections
-- statement:
--   Definitions and structural lemmas for Projective Line Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh Matrix
open ProjScheme SectionsLatticeFS
noncomputable section
namespace ProjectiveLineSections
def expo (n k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (n - k)
@[simp] lemma expo_zero (n k : ℕ) : expo n k 0 = k := by simp [expo]
@[simp] lemma expo_one (n k : ℕ) : expo n k 1 = n - k := by simp [expo]
lemma degree_fin_two (a : Fin 2 →₀ ℕ) : a.degree = a 0 + a 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
lemma degree_expo {n k : ℕ} (hk : k ≤ n) : (expo n k).degree = n := by
  rw [degree_fin_two, expo_zero, expo_one]; omega
def expoEquiv (n : ℕ) : Fin (n + 1) ≃ {a : Fin 2 →₀ ℕ // a.degree = n} where
  toFun k := ⟨expo n k, degree_expo (Nat.lt_succ_iff.mp k.2)⟩
  invFun a := ⟨a.1 0, by have := degree_fin_two a.1; omega⟩
  left_inv k := Fin.ext (expo_zero n k)
  right_inv a := by
    have h := degree_fin_two a.1
    refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
    fin_cases i
    · simp
    · simp; omega
def monoSection (n : ℕ) (k : Fin (n + 1)) : (self (𝓞 ℚ) 1).H0 (twistN (𝓞 ℚ) 1 n) :=
  polySection (monomial_mem_grading (A := 𝓞 ℚ) (expo n k) (degree_expo (Nat.lt_succ_iff.mp k.2)))
def monoBasis (hb : MonomialBasis.Statement.{0}) (n : ℕ) :
    Module.Basis (Fin (n + 1)) (𝓞 ℚ) ((self (𝓞 ℚ) 1).H0 (twistN (𝓞 ℚ) 1 n)) :=
  (hb (𝓞 ℚ) 1 n).choose.reindex (expoEquiv n).symm
variable (hfin : SectionsLattice.Finite.Statement) (hl2 : SectionsLattice.L2.Statement)
  (hflat : PNFlat.Statement.{0}) (hred : PNReduced.Statement.{0})
  (hf : FSContinuousFrame.Statement.{0}) (hc : FSNormConj.Statement.{0})
  (hs : FSFullSupport.Statement) (hci : FSConjInvariant.Statement)
abbrev bundle (n : ℕ) : HermitianBundle ℚ :=
  fsSectionsHermitian (K := ℚ) (N := 1) hfin hl2 hflat hred hf hc hs hci n
def Degree.Statement : Prop :=
  ∀ (hfin : SectionsLattice.Finite.Statement) (hl2 : SectionsLattice.L2.Statement)
    (hflat : PNFlat.Statement.{0}) (hred : PNReduced.Statement.{0})
    (hf : FSContinuousFrame.Statement.{0}) (hc : FSNormConj.Statement.{0})
    (hs : FSFullSupport.Statement) (hci : FSConjInvariant.Statement) (n : ℕ),
    (bundle hfin hl2 hflat hred hf hc hs hci n).arithDegree =
      (1 / 2) * Real.log (((n + 1).factorial : ℝ) ^ (n + 1) /
        ∏ k ∈ Finset.range (n + 1), ((k.factorial * (n - k).factorial : ℕ) : ℝ))
end ProjectiveLineSections
end
end GroundTheory.Heights₂.Heights


