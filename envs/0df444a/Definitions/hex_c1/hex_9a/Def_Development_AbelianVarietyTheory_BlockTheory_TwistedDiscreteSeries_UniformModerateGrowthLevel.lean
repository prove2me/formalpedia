-- Prove2me | Definitions.hex_c1.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UniformModerateGrowthLevel
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UniformModerateGrowthLevel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:10:32.754163+00:00
-- url     : https://prove2.me/theorems/c19aeece-96a1-5189-9a9f-32af3d22806f
-- title:
--   Uniform Moderate Growth Level
-- statement:
--   Definitions and structural lemmas for Uniform Moderate Growth Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UniformModerateGrowthLevel.lean

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links
open scoped TensorProduct ContDiff
namespace GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {W : HSp D} {S : D.what₂.Tau → SPar}
def IsHolPar (S : D.what₂.Tau → SPar) : Prop :=
  ∀ τ, ∃ (p q : ℕ) (κ : Fin p ⊕ Fin q → ℤ), Formalism.L2.NTheta.HolOK p q κ ∧ S τ = Formalism.L2.NTheta.holPar p q κ
def pMinus (M : DSModel W S) (τ : D.what₂.Tau) : Set (Matrix (Fin W.rank) (Fin W.rank) ℂ) :=
  {Z | ∀ a b, ¬ (M.ε τ a = false ∧ M.ε τ b = true) → (M.fr τ * Z * (M.fr τ)⁻¹) a b = 0}
abbrev KMap (M : DSModel W S) : Type :=
  MultilinearMap ℂ (fun τ : D.what₂.Tau => lowT M τ) (GA D W → ℂ)
variable (W) in

structure IsLevel (J : Subgroup (GA D W)) (χ : GA D W → ℂ) : Prop where
  fin : J ≤ GfC W
  opn : ∃ O : Subgroup (GA D W), IsOpen (O : Set (GA D W)) ∧ ∀ k ∈ O, k ∈ GfC W → k ∈ J
  mul : ∀ k ∈ J, ∀ k' ∈ J, χ (k * k') = χ k * χ k'
  unit : ∀ k ∈ J, ‖χ k‖ = 1
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable (W) in

def IsSmoothFn (φ : GA D W → ℂ) : Prop :=
  ∀ (k : ℕ) (τs : Fin k → D.what₂.Tau) (Xs : Fin k → Matrix (Fin W.rank) (Fin W.rank) ℂ),
    (∀ i, Xs i ∈ lieAt W (τs i)) → ∀ g,
      ContDiff ℝ ∞ fun t : Fin k → ℝ => φ (g * (List.ofFn fun i => oneP θ W (τs i) (Xs i) (t i)).prod)
variable (W) in

def IsUnifModGrowth (φ : GA D W → ℂ) : Prop :=
  ∃ N : ℕ, ∀ l : List (D.what₂.Tau × Matrix (Fin W.rank) (Fin W.rank) ℂ), (∀ p ∈ l, p.2 ∈ lieAt W p.1) →
    ∀ x, ∃ C : ℝ, ∀ g ∈ GinfC W,
      ‖(l.foldr (fun p f => Rder θ W p.1 p.2 f) φ) (x * g)‖ ≤ C * normInf θ W g ^ N
open Classical in

structure IsHolCuspKMap (M : DSModel W S) (J : Set (GA D W)) (χ : GA D W → ℂ) (U : KMap M) : Prop where
  cont : ∀ e, Continuous (U e)
  left : ∀ e, ∀ γ ∈ GQ W, ∀ g, U e (γ * g) = U e g
  lev : ∀ e, ∀ k ∈ J, ∀ g, U e (g * k) = χ k * U e g
  smooth : ∀ e, IsSmoothFn W θ (U e)
  growth : ∀ e, IsUnifModGrowth W θ (U e)
  cusp : ∀ e, IsCuspFun W (U e)
  equiv : ∀ τ, ∀ k ∈ Formalism.REAL.Kset (M.ε τ), ∀ (e : ∀ τ', lowT M τ') (w : lowT M τ),
    ((w : M.sm τ) : M.H τ) = M.σ τ k ((e τ : M.sm τ) : M.H τ) →
      U (Function.update e τ w) = rTr W (atTau θ W τ ((M.fr τ)⁻¹ * k * M.fr τ)) (U e)
  hol : ∀ τ, ∀ Z ∈ pMinus M τ, ∀ e, RderC θ W τ Z (U e) = 0
def RestrictsTo (M : DSModel W S) (T : MMap M) (U : KMap M) : Prop :=
  ∀ e : ∀ τ, lowT M τ, T (fun τ => (e τ : M.sm τ)) = U e
def HolExtend : Prop :=
  ∀ (D : D7) (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)), IsInfFam θ →
    ∀ (W : HSp D) (S : D.what₂.Tau → SPar), IsHolPar S →
    ∀ (M : DSModel W S) (J : Subgroup (GA D W)) (χ : GA D W → ℂ), IsLevel W J χ →
    ∀ U : KMap M, IsHolCuspKMap θ M (J : Set (GA D W)) χ U →
      ∃ T : MMap M, IsMultMap θ M (J : Set (GA D W)) χ T ∧ RestrictsTo M T U
end GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions
end


