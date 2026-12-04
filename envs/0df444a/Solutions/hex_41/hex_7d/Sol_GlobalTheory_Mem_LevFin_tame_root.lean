-- Prove2me | solution 1 for GlobalTheory.Mem.LevFin.tame_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:18:02.527466+00:00
-- url     : https://prove2.me/submissions/edadb0b2-d87b-468b-ab58-687ae102e53d

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Theorems.hex_b0.hex_a8.Thm_GlobalTheory_Mem_LevFin_root_mul
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f8.hex_8d.Thm_GlobalTheory_GO_ChRoot_unitV_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.CongLevel GlobalTheory.GO.ChRoot
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevFin
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
    {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
    {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace GlobalTheory.Mem.LevFin
theorem _root_.solution {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
    (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (a : 𝓞 E ⧸ P.asIdeal) (j : ℕ) (d : ℕ → E)
    (h : ψ a * ∏ i ∈ Finset.range j, LocE.unitV (χ i) (d i) ≠ 0) :
    IsOfFinOrder (ψ a * ∏ i ∈ Finset.range j, LocE.unitV (χ i) (d i)) := by
  have : Finite (𝓞 E ⧸ P.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ P.ne_bot
  refine root_mul ?_ ?_
  · rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨Nat.card (𝓞 E ⧸ P.asIdeal), Nat.card_pos, ?_⟩
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero', AddChar.map_zero_eq_one]
  · have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h)
    refine Finset.prod_induction _ IsOfFinOrder (fun _ _ => root_mul) IsOfFinOrder.one fun i hi => ?_
    rw [isOfFinOrder_iff_pow_eq_one]
    exact unitV_root _ _ (h2 i hi)
end GlobalTheory.Mem.LevFin
