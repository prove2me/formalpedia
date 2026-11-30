-- Prove2me | Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:09:25.193412+00:00
-- url     : https://prove2.me/theorems/aafa5fbc-838d-449c-9d65-5f1af08cc715
-- title:
--   Is Probability Measure Aut Quotient Normalized
-- statement:
--   Definitions and structural lemmas for Is Probability Measure Aut Quotient Normalized, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IsProbabilityMeasureAutQuotientNormalized.lean

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Theorems.hex_e2.hex_12.Thm_Formalism_L2_PjFree_goodEmb_goodOf
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeterssonCompare
open MeasureTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
section Adelic
variable {G : Type} [Group G] (Γ : Subgroup G) {Comp : Type}
abbrev AutQ : Type := Quotient (QuotientGroup.rightRel Γ)
def adel {X : Comp → Data E r} (dict : G → Σ k, Frame (X k).Ψ r) (mu : G → ℂ) : FDSec X →ₗ[ℂ] (G → ℂ) where
  toFun P := fun g => mu g * P (dict g).1 (dict g).2
  map_add' P Q := by funext g; simp [mul_add]
  map_smul' a P := by funext g; simp [mul_left_comm]
def onQ : (G → ℂ) →ₗ[ℂ] (AutQ Γ → ℂ) where
  toFun φ := fun q => φ q.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def MuUnit {X : Comp → Data E r} (dict : G → Σ k, Frame (X k).Ψ r) (mu : G → ℂ) : Prop :=
  (∀ g g', mu (g * g') = mu g * mu g') ∧ (∀ g, ‖mu g‖ = 1) ∧ (∀ γ ∈ Γ, mu γ = 1) ∧
    ∀ g τ i, ‖dmin (X (dict g).1).Gm (dict g).2 τ i‖ = 1
variable {K : Type} [Field K] {C : Type} [AddCommGroup C] [Module K C] (σ : K →+* ℂ)
def jFn {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : G → Σ k, Frame (X k).Ψ r) (mu : G → ℂ) :
    C →ₛₗ[σ] (AutQ Γ → ℂ) :=
  (onQ Γ ∘ₗ adel dict mu).comp rd
variable [MeasurableSpace G] (μ₀ : Measure (AutQ Γ))
open Classical in

def muQ1 : Measure (AutQ Γ) :=
  if μ₀ Set.univ ≠ 0 ∧ μ₀ Set.univ ≠ ⊤ then (μ₀ Set.univ)⁻¹ • μ₀ else Measure.dirac (Quotient.mk _ 1)
instance isProbabilityMeasure_autQuotientNormalized : IsProbabilityMeasure (muQ1 Γ μ₀) := by
  unfold muQ1
  split_ifs with h
  · exact ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h.1 h.2]⟩
  · infer_instance
def JMemL2 {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : G → Σ k, Frame (X k).Ψ r) (mu : G → ℂ) : Prop :=
  ∀ f, MemLp (jFn Γ σ rd dict mu f) 2 (muQ1 Γ μ₀)
def l2NormAlt {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : G → Σ k, Frame (X k).Ψ r) (mu : G → ℂ)
    (h : JMemL2 Γ σ μ₀ rd dict mu) (f : C) : ℝ :=
  ‖(h f).toLp _‖
def L2Definite {X : Comp → Data E r} (rd : C →ₛₗ[σ] FDSec X) (dict : G → Σ k, Frame (X k).Ψ r) (mu : G → ℂ)
    (h : JMemL2 Γ σ μ₀ rd dict mu) : Prop :=
  ∀ f, l2NormAlt Γ σ μ₀ rd dict mu h f = 0 → f = 0
end Adelic
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
section AdelicCusp
variable (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (σ : c.F →+* ℂ) {G : Type} [Group G] [MeasurableSpace G]
  (Γ : Subgroup G) (μ₀ : Measure (AutQ Γ)) (dict : G → Σ k, Frame ((U σ).X k).Ψ r) (mu : G → ℂ)
def CuspL2 : Prop := ∀ a n, Dom a n → JMemL2 Γ σ μ₀ (rdC U σ a n) dict mu
open Classical in

def l2C (x : ℝ) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (h : JMemL2 Γ σ μ₀ (rdC U σ a n) dict mu) (f : Rul Xo c) : ℝ :=
  if hf : f ∈ cusp Xo c U a n then lieFac Dw x a * l2NormAlt Γ σ μ₀ (rdC U σ a n) dict mu h ⟨f, hf⟩ else 0
def L2DefiniteCuspForms (h : CuspL2 U σ Γ μ₀ dict mu) : Prop :=
  ∀ a n (hd : Dom a n), L2Definite Γ σ μ₀ (rdC U σ a n) dict mu (h a n hd)
def JMeas (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ f, AEStronglyMeasurable (jFn Γ σ (rdC U σ a n) dict mu f) (muQ1 Γ μ₀)
def LiesOver : Prop :=
  ∀ F : ∀ k, Frame ((U σ).X k).Ψ r → ℝ≥0∞, (∀ k, Measurable (F k)) →
    (∀ k, ∀ γ ∈ ((U σ).X k).Γ, ∀ x ∈ ((U σ).X k).dom, F k (lact γ x) = F k x) →
    (∀ k, ∀ b ∈ Bor ((U σ).X k).Ψ r, ∀ x ∈ ((U σ).X k).dom, F k (rmul x b) = F k x) →
    (∫⁻ q, F (dict q.out).1 (dict q.out).2 ∂(muQ1 Γ μ₀)) * totVol (U σ) = totInt (U σ) F
structure Tied (x : ℝ) : Prop where
  dom : ∀ g, (dict g).2 ∈ ((U σ).X (dict g).1).dom
  unit : MuUnit Γ dict mu
  xi : ∀ k (τ : E →+* ℂ), ‖τ ((U σ).X k).ξ0‖ = x
  vol : FinVol (U σ)
  lies : LiesOver U σ Γ μ₀ dict
variable {U σ Γ μ₀ dict mu}
end AdelicCusp
section Fundamental
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
  {Λ : Subgroup G} [Countable Λ] {𝓕 : Set G}
end Fundamental
section Model
variable (X : Data E r)
instance secondCountable_Upq (r p : ℕ) : SecondCountableTopology (Upq r p) := by
  haveI : SecondCountableTopology (Matrix (Fin r) (Fin r) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → ℂ))
  haveI : SecondCountableTopology (Matrix (Fin r) (Fin r) ℂ)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  haveI : SecondCountableTopology (GL (Fin r) ℂ) := Units.isEmbedding_embedProduct.secondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
instance haarU_haar (r p : ℕ) : (haarU r p).IsHaarMeasure := by unfold haarU; infer_instance
instance haarR_left : (haarR X).IsMulLeftInvariant := by unfold haarR; infer_instance
end Model
section One
variable {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {σ : c.F →+* ℂ} {G : Type} [Group G] [MeasurableSpace G]
  {Γ : Subgroup G} {μ₀ : Measure (AutQ Γ)} {dict : G → Σ k, Frame ((U σ).X k).Ψ r} {mu : G → ℂ} {x : ℝ}
  {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ}
end One
section All
variable (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) {G : (c.F →+* ℂ) → Type} [∀ σ, Group (G σ)]
  [∀ σ, MeasurableSpace (G σ)] (Γ : ∀ σ, Subgroup (G σ)) (μ₀ : ∀ σ, Measure (AutQ (Γ σ)))
  (dict : ∀ σ, G σ → Σ k, Frame ((U σ).X k).Ψ r) (mu : ∀ σ, G σ → ℂ) (x : ℝ)
def l2At (h : ∀ σ, GoodEmb c σ → CuspL2 U σ (Γ σ) (μ₀ σ) (dict σ) (mu σ)) (σ : c.F →+* ℂ)
    (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hd : Dom a n) : Rul Xo c → ℝ :=
  l2C U (goodOf c σ) (Γ _) (μ₀ _) (dict _) (mu _) x a n (h _ (goodEmb_goodOf _ σ) _ _ hd)
end All
end GlobalTheory.PeterssonCompare


