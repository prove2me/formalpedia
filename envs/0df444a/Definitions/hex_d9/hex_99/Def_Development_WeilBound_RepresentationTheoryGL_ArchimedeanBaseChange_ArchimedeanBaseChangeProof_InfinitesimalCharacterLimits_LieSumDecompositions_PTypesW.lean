-- Prove2me | Definitions.hex_d9.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesW
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesW
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:34:06.799871+00:00
-- url     : https://prove2.me/theorems/d999f08d-9188-57ce-9a0f-1535f4fed587
-- title:
--   PTypes W
-- statement:
--   Definitions and structural lemmas for PTypes W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTypesW.lean

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_06.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapB
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
section Inv
variable {n : ℕ}
def lt (X : Submodule ℂ (Kinf E n → ℂ)) : Submodule ℂ (Kinf E n → ℂ) :=
  ⨅ k₀ : Kinf E n, X.comap (LinearMap.funLeft ℂ ℂ (fun k => k₀ * k))
def rsp (X : Submodule ℂ (Kinf E n → ℂ)) : Submodule ℂ (Kinf E n → ℂ) :=
  Submodule.span ℂ {v | ∃ w ∈ X, ∃ k : Kinf E n, v = fun k₀ => w (k₀ * k)}
end Inv
def DL (r s : ℕ) (X : Submodule ℂ (Kinf E (r + s) → ℂ)) : Submodule ℂ (Kinf E r → ℂ) :=
  Submodule.span ℂ {v | ∃ w ∈ lt X, ∃ k : Kinf E (r + s), v = fun k₁ => w (Slice1.levK E r s k₁ * k)}
def DR (r s : ℕ) (X : Submodule ℂ (Kinf E (r + s) → ℂ)) : Submodule ℂ (Kinf E s → ℂ) :=
  Submodule.span ℂ {v | ∃ w ∈ lt X, ∃ k : Kinf E (r + s), v = fun k₂ => w (Slice2.levK E r s k₂ * k)}
def topW (N : ℕ) (W : Submodule ℂ (Kinf E N → ℂ)) (n : ℕ) : Submodule ℂ (Kinf E n → ℂ) :=
  if h : n = N then h ▸ W else ⊥
def Wf (N : ℕ) (W : Submodule ℂ (Kinf E N → ℂ)) (n : ℕ) : Submodule ℂ (Kinf E n → ℂ) :=
  rsp (lt (topW N W n ⊔ (⨆ (s : Fin (N + 1)) (_ : 0 < (s : ℕ) ∧ n + s ≤ N), DL n s (Wf N W (n + s))) ⊔
    (⨆ (s : Fin (N + 1)) (_ : 0 < (s : ℕ) ∧ (s : ℕ) + n ≤ N), DR s n (Wf N W (s + n)))))
termination_by N - n
decreasing_by all_goals omega
def w_pre (N : ℕ) (W : Submodule ℂ (Kinf E N → ℂ)) (n : ℕ) : Submodule ℂ (Kinf E n → ℂ) :=
  topW N W n ⊔ (⨆ (s : Fin (N + 1)) (_ : 0 < (s : ℕ) ∧ n + s ≤ N), DL n s (Wf N W (n + s))) ⊔
    (⨆ (s : Fin (N + 1)) (_ : 0 < (s : ℕ) ∧ (s : ℕ) + n ≤ N), DR s n (Wf N W (s + n)))
variable {N : ℕ} {W : Submodule ℂ (Kinf E N → ℂ)}
def w_castK {a b : ℕ} (h : a = b) (k : Kinf E a) : Kinf E b := h ▸ k
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
end


