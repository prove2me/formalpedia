-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.CobDetect.exists_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:00:41.140376+00:00
-- url     : https://prove2.me/submissions/6d0f2809-939a-4dfc-9b8f-6e3611bfffa0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_64.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMore
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
import Theorems.hex_b0.hex_f0.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_exists_compat
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_proj_mk
import Theorems.hex_ac.hex_11.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_actQ_mk
import Theorems.hex_95.hex_85.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_Sol_proj
import Theorems.hex_d4.hex_d3.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_finite_sol
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_TateTop_Gen_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.CobDetect
variable {G : Type} [Group G] [TopologicalSpace G] {LL : Type} [Field LL] {O : Type} [CommRing O]
    [Algebra O LL] {V : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    {ρ : Representation LL G V} (L : WeaklyAdmissibleFiltrations.Lattice (O := O) ρ) (ϖ : O)
namespace GlobalTheory.CompanionTheory.LocDual.CobDetect
theorem _root_.solution (w : G × G → ↥L.T)
    (hfin : ∀ n, Finite ↥(quotientCocycles L (pw L ϖ n) (stable_pw L ϖ n)))
    (hne : ∀ n, ∃ c, Sol L ϖ w n c)
    (hC : ∀ a : ℕ → ↥L.T, (∀ n, a (n + 1) - a n ∈ pw L ϖ n) → ∃ b, ∀ n, b - a n ∈ pw L ϖ n)
    (hS : ∀ x : ↥L.T, (∀ n, x ∈ pw L ϖ n) → x = 0) :
    ∃ F : G → ↥L.T, (∀ n, IsLocallyConstant fun g => (Submodule.Quotient.mk (F g) : ↥L.T ⧸ pw L ϖ n)) ∧
      ∀ g h, actT L g (F h) - F (g * h) + F g = w (g, h) := by
  haveI : ∀ n, Finite {c // Sol L ϖ w n c} := fun n => finite_sol L ϖ w n (hfin n)
  haveI : ∀ n, Nonempty {c // Sol L ϖ w n c} := fun n =>
    let ⟨c, hc⟩ := hne n
    ⟨⟨c, hc⟩⟩
  obtain ⟨x, hx⟩ := exists_compat (X := fun n => {c // Sol L ϖ w n c})
    (fun n c => ⟨fun g => proj L ϖ n (c.1 g), c.2.proj⟩)
  choose a ha using fun n g => Submodule.Quotient.mk_surjective (pw L ϖ n) ((x n).1 g)
  have step : ∀ g n, a (n + 1) g - a n g ∈ pw L ϖ n := by
    intro g n
    rw [← Submodule.Quotient.eq]
    have h1 : proj L ϖ n ((x (n + 1)).1 g) = (x n).1 g := congrFun (congrArg Subtype.val (hx n)) g
    rw [ha n g, ← h1, ← ha (n + 1) g, proj_mk]
  choose F hF using fun g => hC (fun n => a n g) (step g)
  have hmk : ∀ n g, (Submodule.Quotient.mk (F g) : ↥L.T ⧸ pw L ϖ n) = (x n).1 g := by
    intro n g
    rw [← ha n g]
    exact (Submodule.Quotient.eq _).2 (hF g n)
  refine ⟨F, fun n => ?_, fun g h => ?_⟩
  · simp_rw [hmk n]
    exact (x n).2.1
  · rw [← sub_eq_zero]
    refine hS _ fun n => ?_
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_sub, sub_eq_zero, hmk n, hmk n, ← (x n).2.2 g h, ← hmk n h, actQ_mk]
end GlobalTheory.CompanionTheory.LocDual.CobDetect
