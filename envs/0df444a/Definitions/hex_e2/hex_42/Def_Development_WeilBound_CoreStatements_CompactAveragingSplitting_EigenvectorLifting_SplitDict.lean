-- Prove2me | Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
-- name    : Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:28:47.013287+00:00
-- url     : https://prove2.me/theorems/e242689e-1d1d-5d11-ad56-f3227541046d
-- title:
--   Split Dict
-- statement:
--   Definitions and structural lemmas for Split Dict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitDict.lean

import Definitions.hex_ac.hex_1c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitLoc
import Definitions.hex_25.hex_1b.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_FinSplit
import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThK.SplitDict
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip
open PositivityTheory.KCo PositivityTheory.ThK.SplitLoc GlobalTheory.SplitWeil
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
def intInd {m n : ℕ} (v : Pl F) : Matrix (Fin m) (Fin n) (Fv F v) → ℂ :=
  Set.indicator {Y | ∀ i j, Y i j ∈ v.adicCompletionIntegers F} 1
def DictAt (B : Base F E) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (v : Pl F)
    (τ : E →ₐ[F] Fv F v) : Prop :=
  ∃ (b : GL (Fin a) (Fv F v)) (b' : GL (Fin a') (Fv F v)) (c : GL (Fin (a + a')) (Fv F v))
    (ι : ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin a) (Fin (a + a')) (Fv F v) → ℂ))
    (ι' : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] (Matrix (Fin a') (Fin (a + a')) (Fv F v) → ℂ))
    (gl : UA σ G.V.J → GL (Fin a) (Fv F v)) (gl' : UA σ G.V'.J → GL (Fin a') (Fv F v))
    (hl : UA σ G.W.J → GL (Fin (a + a')) (Fv F v)),
    G.M.IsLinW B.ψ τ b c ι ∧ G.M'.IsLinBar B.ψ τ b' c ι' ∧
    (∀ hv : v ∈ B.P, τ = B.τ ⟨v, hv⟩ → b = G.V.bas v ∧ b' = G.V'.bas v ∧ c = G.W.bas v) ∧
    ι (G.M.vac v) = intInd v ∧ ι' (G.M'.vac v) = intInd v ∧
    (∀ g ∈ UAt σ G.V (evFin F v), Reads v ι (om (g, 1)) (omA (chrW X.ν τ) (chrW X.β τ) (gl g) 1)) ∧
    (∀ h ∈ UAt σ G.W (evFin F v), Reads v ι (om (1, h)) (omA (chrW X.ν τ) (chrW X.β τ) 1 (hl h))) ∧
    (∀ g ∈ UAt σ G.V' (evFin F v), Reads v ι' (om' (g, 1)) (omB (chrW X.ν τ) (chrW X.α τ) (gl' g) 1)) ∧
    (∀ h ∈ UAt σ G.W (evFin F v), Reads v ι' (om' (1, h)) (omB (chrW X.ν τ) (chrW X.α τ) 1 (hl h))) ∧
    (∀ x, ∃ h ∈ UAt σ G.W (evFin F v), hl h = x)
def Dict : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) om om', IsTriple B G X om om' → ∀ (v : Pl F) (τ : E →ₐ[F] Fv F v),
      DictAt B G X om om' v τ
def IndIwasawa : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a a' : ℕ)
    (α β : kˣ →* ℂˣ), ∀ F ∈ indSp a a' α β, (∀ h ∈ GlobalTheory.SplitWeil.KO k (Fin (a + a')), F h = 0) → F = 0
def RamNonzero : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k]
    [BorelSpace k] (a a' : ℕ) (ϖ : kˣ) (α β ν : kˣ →* ℂˣ), HidaSetting a a' ϖ α β ν → ¬ IsUnram ν →
    ∃ Φ ∈ GlobalTheory.SplitWeil.SB _, pRam a a' ϖ ν β Φ ≠ 0
end PositivityTheory.ThK.SplitDict


