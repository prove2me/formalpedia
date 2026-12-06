-- Prove2me | solution 1 for GlobalTheory.TypeAsm.FibCard.fibCardC
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:57:47.701741+00:00
-- url     : https://prove2.me/submissions/d2be1788-b981-491a-b663-3f89050dd158

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_62.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqCHolds
import Definitions.hex_c2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProofStatement
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_9a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameClassTermCountLeCardAut
import Theorems.hex_07.hex_c1.Thm_GlobalTheory_T_equivFramesSameSecondLatticeFiber_proof
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_TypeAsm_FibCard_ind_exists
import Theorems.hex_ab.hex_c0.Thm_GlobalTheory_TypeAsm_FibCard_nlam_of_same
import Theorems.hex_da.hex_1c.Thm_GlobalTheory_TypeAsm_FibCard_perp_pres
import Theorems.hex_40.hex_5e.Thm_GlobalTheory_TypeAsm_eqC_holds
import Theorems.hex_63.hex_73.Thm_P2M_GlobalTheory_TypeAsm_FibCard_stab_of_fix__ba734bca24ac
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
variable {Λ F}
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
variable {Λ F}
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
variable {Λ F}
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
variable {Λ F}
variable (Λ F)
variable {Λ F}
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
end NLamGrp
end Formalism.L2.SG.Pf
end
end
section
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
namespace Formalism.L2.SG.Pf
section NLamGrp
open Formalism.MainNotions.S.Lat NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} (Λ : Submodule (𝓞 E) S.V)
  {r : ℕ} {T : E} (F : LFlag S r T)
variable {Λ F}
variable (Λ F)
variable {Λ F}
end NLamGrp
end Formalism.L2.SG.Pf
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.FibCard
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : FibCardC := by
  intro D large₂ X Y u hStd t₀ s hs
  show (s.card : ℝ) * ((Nat.card (autLz D (X.Fu u) t₀.lam') : ℝ))⁻¹ ≤ 1
  by_cases hfin : Finite (autLz D (X.Fu u) t₀.lam')
  swap
  · have : Infinite (autLz D (X.Fu u) t₀.lam') := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]; simp
  have H : ∀ t : s, ∃ a : (VS D).V ≃ₗ[D.host.E] (VS D).V, a ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧
      Formalism.HermitianLatticesTheory.gmap a t₀.lam' = t₀.lam' ∧ (∀ c, a ((F0 X u).e c) = (F0 X u).e c) ∧ t₀.lam' = t.1.lam' ∧
      ∃ n ∈ NLam t₀.lam (lf D (X.Fu u)), ∃ n' ∈ NLam t₀.lam' (lf D (X.Fu u)), t.1.lin = n * t₀.lin * a * n' := by
    intro t
    obtain ⟨hl, n, a, hn, ha, hga, hfa, n', hn', he⟩ :=
      GlobalTheory.T.equivFramesSameSecondLatticeFiber_proof D large₂ X Y u hStd t₀ t.1 (hs t.1 t.2).1 (hs t.1 t.2).2
    exact ⟨a, ha, hga, hfa, hl, n, hn, n', hn', he⟩
  choose A hA using H
  have Hφ : ∀ t : s, ∃ φ : WbQ D (X.Fu u) → WbQ D (X.Fu u), ∀ (x : perpS (VS D) (X.Fu u).X)
      (hx : A t x.1 ∈ perpS (VS D) (X.Fu u).X), φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨A t x.1, hx⟩ :=
    fun t => ind_exists u (hA t).1 (hA t).2.2.1
  choose Φ hΦ using Hφ
  have hmem : ∀ t, Φ t ∈ autLz D (X.Fu u) t₀.lam' :=
    fun t => ⟨A t, stab_of_fix' u (hA t).1 (hA t).2.2.1, (hA t).2.1, hΦ t⟩
  let f : s → autLz D (X.Fu u) t₀.lam' := fun t => ⟨Φ t, hmem t⟩
  have hinj : Function.Injective f := by
    intro t₁ t₂ h12
    have hΦe : Φ t₁ = Φ t₂ := congrArg Subtype.val h12
    obtain ⟨hi1, hg1, hf1, hl1, n₁, hn₁, n₁', hn₁', he1⟩ := hA t₁
    obtain ⟨hi2, hg2, hf2, hl2, n₂, hn₂, n₂', hn₂', he2⟩ := hA t₂
    have hsame : ∀ x ∈ perpS (VS D) (X.Fu u).X, A t₂ x - A t₁ x ∈ (X.Fu u).X := by
      intro x hx
      have p1 := perp_pres u hi1 hf1 x hx
      have p2 := perp_pres u hi2 hf2 x hx
      have k1 := hΦ t₁ ⟨x, hx⟩ p1
      have k2 := hΦ t₂ ⟨x, hx⟩ p2
      rw [hΦe, k2] at k1
      have := (Submodule.Quotient.eq _).1 k1
      rw [Submodule.mem_comap] at this
      simpa using this
    have hm := nlam_of_same u hi1 hi2 hg1 hg2 hf1 hf2 hsame
    apply Subtype.ext
    apply GlobalTheory.TypeAsm.eqC_holds D X Y u t₁.1 t₂.1
    · rw [← (hs t₁.1 t₁.2).1, ← (hs t₂.1 t₂.2).1]
    · rw [← hl1, ← hl2]
    · refine ⟨n₂ * n₁⁻¹, ?_, n₁'⁻¹ * ((A t₁)⁻¹ * A t₂) * n₂', ?_, ?_⟩
      · rw [← (hs t₁.1 t₁.2).1]; exact Formalism.L2.SG.Pf.nlam_mul hn₂ (Formalism.L2.SG.Pf.nlam_inv hn₁)
      · rw [← hl1]; exact Formalism.L2.SG.Pf.nlam_mul (Formalism.L2.SG.Pf.nlam_mul (Formalism.L2.SG.Pf.nlam_inv hn₁') hm) hn₂'
      · rw [he1, he2]; group
  have hcard : Nat.card s ≤ Nat.card (autLz D (X.Fu u) t₀.lam') := Nat.card_le_card_of_injective f hinj
  have hs' : Nat.card s = s.card := by simp
  rw [hs'] at hcard
  rcases Nat.eq_zero_or_pos (Nat.card (autLz D (X.Fu u) t₀.lam')) with h0 | hpos
  · rw [h0]; simp
  · have hp : (0 : ℝ) < Nat.card (autLz D (X.Fu u) t₀.lam') := by exact_mod_cast hpos
    rw [← div_eq_mul_inv, div_le_one hp]; exact_mod_cast hcard
