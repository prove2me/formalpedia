-- Prove2me | solution 1 for GlobalTheory.RationalValues.exists_ext_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:23:25.276159+00:00
-- url     : https://prove2.me/submissions/b1d045a2-2a6a-4d18-a93a-9dec209f3b7d

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.RationalValues
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
  Formalism.L2.Host Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.RationalValues
theorem _root_.solution {Γ H W K X : Type} [Group H] [Group Γ] {ι : Γ →* H} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [Field K] [NumberField K] [StarRing K] {S : CSD K} {σ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W} {J : Subgroup H} {χ : J →* ℂˣ}
    (P : Bridge.ClassPres ι S σ ρ J χ) (c0 : X → W) (h₁ : ∀ x, ∃ v, P.coef x = c0 v) (h₂ : ∀ γ v, ∃ v', c0 v' = ρ γ (c0 v))
    (f : S.Forms) (g : H) : ∃ k v, P.extL f g = (χ k : ℂ) • c0 v := by
  obtain ⟨v, hv⟩ := h₁ (f.1 (P.decC g))
  obtain ⟨v', hv'⟩ := h₂ (P.decG g) v
  exact ⟨P.decK g, v', by rw [hv', ← hv]; rfl⟩
end GlobalTheory.RationalValues
