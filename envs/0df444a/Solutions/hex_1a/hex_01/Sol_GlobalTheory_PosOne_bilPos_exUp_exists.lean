-- Prove2me | solution 1 for GlobalTheory.PosOne.bilPos_exUp_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:01:16.665906+00:00
-- url     : https://prove2.me/submissions/21ccd371-e92e-405c-a6c0-94b75804ff3a

import Mathlib
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralMulOfSupport
import Definitions.hex_f1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatSelfAverageHeisenbergStatement
import Definitions.hex_a7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiTargetBilinearFormIntegralStatement
import Definitions.hex_e5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBilinearPositionMiddleVertexStatement
import Definitions.hex_7a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearIsQuotIntTIntStatement
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricPositionsDoubleIntegralExistsUnique
import Theorems.hex_c7.hex_71.Thm_GlobalTheory_RootEx_Exchange_exchange_isPos
import Theorems.hex_9d.hex_f7.Thm_GlobalTheory_RootEx_Unfolding_omR_mul
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_RootEx_Unfolding_omR_smooth
import Theorems.hex_24.hex_ba.Thm_GlobalTheory_RootEx_Unfolding_omR_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.PosOne
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO rescale)
open GlobalTheory.RootEx.Unfolding (omR omR_val omR_mul omR_smooth)
noncomputable section
open GlobalTheory GlobalTheory.PosOne
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
namespace GlobalTheory.PosOne
theorem _root_.solution {p : ℕ} (h1 : 1 ≤ p) (h2 : p < c) {ψ : AddChar k Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) (ν : Measure k) [ν.IsAddHaarMeasure] {μ : kˣ →* ℂˣ}
    {σ : Representation ℂ (GL (n ⊕ Fin c) k) A} (hσ : IsSmoothRep σ)
    {b : SB (Matrix n n' k) →ₗ[ℂ] A →ₗ[ℂ] ℂ} (hb : BilPos ψ μ p σ b) :
    ∃ B : SB (Matrix n n' k) →ₗ[ℂ] A →ₗ[ℂ] ℂ, BilPos ψ μ (p + 1) σ B ∧
      ∀ Ψ v, B Ψ v = exUp ν p σ (b Ψ) v := by
  let π : Representation ℂ (GL n k) (SB (Matrix n n' k)) :=
    (omR μ).comp (MonoidHom.inr (GL n' k) (GL n k))
  have hπv : ∀ g (Ψ : SB (Matrix n n' k)), (π g Ψ).1 = om μ 1 g Ψ.1 := fun _ _ => rfl
  have hpos : IsPos ψ p π σ b := ⟨hb.1, fun g φ v => hb.2 g φ (π g φ) v (hπv g φ)⟩
  obtain ⟨B, hB, hBpos⟩ :=
    ((GlobalTheory.RootEx.Exchange.exchange_isPos k n c p h1 h2 ψ hψ hψ1 ν A σ hσ).2.2 _ π b).1 hpos
  refine ⟨B, ⟨hBpos.1, fun g Ψ Ψ₁ v hΨ => ?_⟩, hB⟩
  have e : Ψ₁ = π g Ψ := Subtype.ext (by rw [hΨ, hπv])
  rw [e]
  exact hBpos.2 g Ψ v
end GlobalTheory.PosOne
