-- Prove2me | solution 1 for GlobalTheory.LocMod.Witness.hyp_flatFB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:40:27.86183+00:00
-- url     : https://prove2.me/submissions/a66d6286-4000-4b55-bece-487bb0258cd3

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_9b.hex_39.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ReflectionBoostMatrixConjTransposeMulSelf
import Definitions.hex_f3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearOfBilinearSchwartzBruhatProduct
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Theorems.hex_db.hex_b2.Thm_GlobalTheory_LocMod_Witness_exists_isChar
import Theorems.hex_34.hex_5c.Thm_GlobalTheory_LocMod_Witness_exists_isModel
import Theorems.hex_68.hex_a6.Thm_GlobalTheory_LocMod_Witness_xi_ne
import Theorems.hex_45.hex_00.Thm_GlobalTheory_LocMod_Witness_hz_ne
import Theorems.hex_ec.hex_e2.Thm_GlobalTheory_LocMod_Witness_exists_core
import Theorems.hex_47.hex_d1.Thm_GlobalTheory_LocMod_Witness_exists_jac
import Theorems.hex_ae.hex_ca.Thm_GlobalTheory_LocMod_Witness_exists_bes
import Theorems.hex_86.hex_33.Thm_GlobalTheory_WeilTieCompare_exists_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
open GlobalTheory.LocMod.Witness
open GlobalTheory.SplitHalf
open scoped Topology
variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {S T : HSp D}
  (FS : Frame k S.rank Y') (FT : Frame k T.rank Y)
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
include hS hT
omit hS hT
namespace GlobalTheory.LocMod.Witness
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ} (J : JacLev D (σ + 1)) (B : BesLev D σ) (st : StepFB ψ J B)
    {s : k} (hs : s ≠ 0) (G₀ : Frame k J.W₀.rank Y') (FA : Frame k B.A.rank Y) :
    ∃ (ψk : AddChar k Circle) (FW : Frame k J.W.rank (Y' ⊕ Fin (2 * σ + 1 + 1))) (F₀ : Frame k B.V₀.rank (Y ⊕ Unit))
      (FV : Frame k B.V.rank (Y ⊕ Fin (2 * σ + 1))),
      p.IsChar ψ ψk ∧ p.IsJacFrame J s (-p.xi ^ 2 * p.hz B) G₀ FW ∧ p.IsCoreFrame B (s * p.xi) FA F₀ ∧
        p.IsBesFrame B (s * p.xi) FA FV ∧ ∃ Tm, p.IsModel ψ FW FV Tm ∧ Tm ≠ 0 := by
  obtain ⟨ψk, h0⟩ := exists_isChar p st.weil.std
  have hx := xi_ne p
  obtain ⟨F₀, h1⟩ := exists_core p B (mul_ne_zero hs hx) FA
  obtain ⟨FV, h2⟩ := exists_bes p B (mul_ne_zero hs hx) FA
  obtain ⟨FW, h3⟩ := exists_jac p J hs (mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hx)) (hz_ne p B)) G₀
  exact ⟨ψk, FW, F₀, FV, h0, h3, h1, h2, exists_isModel p FW FV st.weil.std⟩
end GlobalTheory.LocMod.Witness
