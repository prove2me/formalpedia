-- Prove2me | Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
-- name    : Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:07.123385+00:00
-- url     : https://prove2.me/theorems/960c7f2b-7192-5a2e-8cf7-ae8d781afe01
-- title:
--   Admissible Pure Tensor Schwartz
-- statement:
--   Definitions and structural lemmas for Admissible Pure Tensor Schwartz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/AdmissiblePureTensorSchwartz.lean

import Definitions.hex_9d.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_Cross
import Definitions.hex_3c.hex_76.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedMultiplicityOneProportional
import Definitions.hex_c7.hex_78.Def_Development_WeilBound_ThetaLifts_LocalTheory_SplitInv2
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
section Gen
variable {κ : Type} [Fintype κ]
end Gen
variable {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ Y W}
variable (B M) in

def SS : ∀ v : Pl F, Submodule ℂ (Fl F v n d) := Function.update (fun _ => SB _) B.v₁ (Submodule.span ℂ (M.SoLoc B.ψ B.τ₁))
structure Hyp : Prop where
  acts : ActsEx
  weil : WeilConv
  soc : SoCont
  dec : KDecay
  coinv : KCoinv
  kills : Kills
  kills0 : Kills0
  op : ArchOp
  lie : ArchLie
  uniq : ArchUniq
  inj : InjPure
  split : SplitEx
  sinv : SplitInv2
  levi : LeviEx
  ev0 : EvZero
  dense : PolDense
  fac : FacNe
  unim : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' → ∀ Φ ∈ schA F _, ∀ g, M.I om (om (g, 1) Φ) = M.I om Φ
section Mk
variable {om : Rep σ Y W} {χX χW : Chr F E} {r s r' s' : ℕ} {P : Type} [AddCommGroup P] [Module ℂ P] {Q : Pl F → Type}
  [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] {pi : SInf F (Fin n × Fin d) →ₗ[ℂ] P} {p : ∀ v, Fl F v n d →ₗ[ℂ] Q v}
  {n₂ : ℕ} {Y₂ : Spc F E n₂} {M₂ : Model σ Y₂ W} {om₂ : Rep σ Y₂ W} {χX₂ χW₂ : Chr F E} {r₂ s₂ r₂' s₂' : ℕ}
  {pi₂ : SInf F (Fin n₂ × Fin d) →ₗ[ℂ] P} {p₂ : ∀ v, Fl F v n₂ d →ₗ[ℂ] Q v}
end Mk
variable {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {R : RealMaps F a a'}
  {Rf : FinMaps F a a'}
end PositivityTheory.ThKG.Loc
end


