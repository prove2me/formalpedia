-- Prove2me | solution 1 for GlobalTheory.CM.Test.exists_genFib_dim_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:56:46.088124+00:00
-- url     : https://prove2.me/submissions/bea579e1-e9fc-4e37-a4df-2471c1a030e2

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
import Theorems.hex_0e.hex_91.Thm_GlobalTheory_CM_Test_nonempty_genFib
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Test
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {ε : ℤˣ} {h : D.La → D.La → OK H}
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CM.Test
theorem _root_.solution (hB : Out.PolBaseChangeSt) (hC : CMCurve) :
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (P : Out.PolAV (Sp (𝓞 M))) (F : GenFib P), F.P₀.g = 1 := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ)).natDegree = 2 := by compute_degree!
  have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ)) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; decide
    · intro x hx
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hx
      nlinarith [sq_nonneg x]
  have : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ))) := ⟨hirr⟩
  have hne : (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ)) ≠ 0 := hirr.ne_zero
  have : FiniteDimensional ℚ (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ))) :=
    (AdjoinRoot.powerBasis hne).finite
  have : CharZero (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ))) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  have : NumberField (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ))) := ⟨⟩
  have hfin : Module.finrank ℚ (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ))) = 2 := by
    rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have hroot : AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ)) ^ 2 =
      -((7 : ℕ) : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ))) := by
    have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ))
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
      map_ofNat] at h0
    push_cast
    linear_combination h0
  have hsq : Squarefree 7 := (Nat.prime_iff.mp (by norm_num)).squarefree
  obtain ⟨M, hM, -, P, -, -, hg, -⟩ := hC 7 (by norm_num) hsq (by norm_num)
    (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (7 : ℚ))) hfin ⟨_, hroot⟩
  obtain ⟨F⟩ := nonempty_genFib hB P
  have hfib : F.P₀.g = P.g ∧ IsGrpPullback F.P₀.A P.A (spMap (algebraMap (𝓞 M) M)) F.φ ∧
      LBIso (P.L.pull F.φ) F.P₀.L := F.fib
  exact ⟨M, hM, P, F, hfib.1.trans hg⟩
end GlobalTheory.CM.Test
