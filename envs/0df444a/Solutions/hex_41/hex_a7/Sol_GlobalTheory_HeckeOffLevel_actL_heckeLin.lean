-- Prove2me | solution 1 for GlobalTheory.HeckeOffLevel.actL_heckeLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:29.740798+00:00
-- url     : https://prove2.me/submissions/1338c49b-b323-45a4-9585-897f3fd1c44e

import Mathlib
import Definitions.hex_d4.hex_d4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarSectionLift
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistedLevelValues
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_59.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeKeepsAndCommutes
import Theorems.hex_ca.hex_f6.Thm_GlobalTheory_HeckeOffLevel_hasType_heckeLin
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_6d.hex_5b.Thm_GlobalTheory_IdemSupport_commute_of_suppF
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_b6.hex_26.Thm_GlobalTheory_LevSplit_lev_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeOffLevel
variable {D : D7}
variable {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
variable {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
  {S : Finset (HeightOneSpectrum (𝓞 D.host.F))} {Q : HeightOneSpectrum (𝓞 D.host.E)} {d : List ℤ} {Rp : Finset (GA D V)}
namespace GlobalTheory.HeckeOffLevel
theorem _root_.solution (hB : Lev.IsBaseFrame V β Λ N) (hN : ((N : ℕ) : 𝓞 D.host.E) ∉ Q.asIdeal)
    (hP : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ Q ∧ ¬ Lev.IsConjPl PP Q)
    (h : Hecke₂ V (Lev.levG V β L : Set (GA D V)) (Lev.levChi V β L) S Q d Rp) (g0 : G0 L.Pg L.r)
    {Φ : GA D V → ℂ} (hΦ : Lev.HasType V β L Φ) :
    actL V β L g0 (heckeLin V Rp Φ) = heckeLin V Rp (actL V β L g0 Φ) := by
  have hT := hasType_heckeLin hB hN hP h hΦ
  show Lev.actG0 V β L g0 _ = heckeLin V Rp (Lev.actG0 V β L g0 Φ)
  unfold Lev.actG0
  split_ifs with hk
  swap
  · rw [LinearMap.map_zero]
  have hκ := hk.choose_spec
  generalize hk.choose = κ at hκ ⊢
  obtain ⟨e, f, ϖ, α, -, hi, -, -, -, hJ, hχ, -, -, hR, -⟩ := h
  obtain ⟨a1, -, a3⟩ := (GlobalTheory.LevSplit.lev_split V β Λ N (Lev.flagL L) hB).2 Q e f hi hN hP
  obtain ⟨k₁, m₁, k₂, -, s₁, s₂, rfl⟩ := a3 κ ⟨hκ.1, hκ.2.1, Subgroup.mem_top _⟩
  have m₁' : k₁ ∈ Lev.levG V β L := (hJ k₁ s₁).2 ((a1 k₁ s₁).1 m₁)
  have c₁ := hχ k₁ m₁' s₁
  have hff := ((GlobalTheory.IdemSupport.supported_group_and_prime_idempotents V).2.2.1 Q e f hi).1
  have hc : ∀ a, SuppF V f a → a * k₂ = k₂ * a := fun a ha =>
    (GlobalTheory.IdemSupport.commute_of_suppF V (by rw [mul_sub, mul_one, hff, sub_self]) ha s₂).eq
  funext x
  rw [hc k₁ s₁, ← mul_assoc, hT k₁ m₁', c₁, one_mul]
  show _ * ∑ γ ∈ Rp, _ = ∑ γ ∈ Rp, _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  beta_reduce
  rw [← mul_assoc (x * γ), hΦ k₁ m₁', c₁, one_mul, mul_assoc x, mul_assoc x, hc γ (hR γ hγ)]
end GlobalTheory.HeckeOffLevel
