-- Prove2me | Definitions.hex_90.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastDat
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastDat
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T00:11:23.705519+00:00
-- url     : https://prove2.me/theorems/90a1dc47-21c6-511d-b075-7cb0a4908285
-- title:
--   Last Dat
-- statement:
--   Definitions and structural lemmas for Last Dat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LastDat.lean

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
noncomputable section
namespace GlobalTheory.LastSeeSaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n n' n'' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n''] [DecidableEq n'']
def BiForm (p : GlobalTheory.LocMod.Place D k) (ψ : AddChar (AF D.host.F) ℂ) {A S A' : HSp D} (FA : GlobalTheory.LocMod.Frame k A.rank n')
    (FS : GlobalTheory.LocMod.Frame k S.rank n) (FA' : GlobalTheory.LocMod.Frame k A'.rank n'') (Ξ : SB (Matrix n n' k × Matrix n'' n k))
    (C : WO A S → WO S A' → ℂ) : Prop :=
  ∃ Λ, p.IsBiModel ψ FA FS FA' Λ ∧ C = Λ Ξ
def BiOne (p : GlobalTheory.LocMod.Place D k) (ψ : AddChar (AF D.host.F) ℂ) {A S A' : HSp D} (FA : GlobalTheory.LocMod.Frame k A.rank n')
    (FS : GlobalTheory.LocMod.Frame k S.rank n) (FA' : GlobalTheory.LocMod.Frame k A'.rank n'') (C : WO A S → WO S A' → ℂ) : Prop :=
  ∃ Λ, p.IsBiModel ψ FA FS FA' Λ ∧ ∃ (O₁ : SB (Matrix n n' k)) (O₂ : SB (Matrix n'' n k))
    (O : SB (Matrix n n' k × Matrix n'' n k)), GlobalTheory.LocMod.IsOne O₁ ∧ GlobalTheory.LocMod.IsOne O₂ ∧
      (∀ q, O.1 q = O₁.1 q.1 * O₂.1 q.2) ∧ C = Λ O
def lastDat {u : D.what₂.Word} (d : Dat D u) {ι : Type} (o : OffDat d k ι) (j : ℕ) (h : j + 2 * 0 + 2 = D.R.m)
    (P₁ : Formalism.IndefR.Links.PolF D (d.st (j + 1)).V.rank (d.st j).V.rank)
    (P₂ : Formalism.IndefR.Links.PolF D d.top.st.V.rank (d.st (j + 1)).V.rank) :
    WO (D.sp.X j) (D.sp.X (j + 1)) → WO (D.sp.X (j + 1)) (D.sp.X (j + 1 + 1)) → ℂ :=
  lastBi (d.bes j 0 h).o (d.oT (j + 1 + 1) h) (o.τ j h) (xiBF d j 0 h P₁ 1) (xiTop d j h P₂)
end GlobalTheory.LastSeeSaw
end


