-- Prove2me | solution 1 for PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.whittaker_support_tilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:51:55.199932+00:00
-- url     : https://prove2.me/submissions/46e61ce9-702b-463a-90cd-e5f9cc0bb83b

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Definitions.hex_62.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_SuperDiagUSingle
import Definitions.hex_41.hex_d5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_WhittakerSupportTildeOf
import Theorems.hex_fe.hex_bd.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_WhittakerInverseTranspose_whittaker_support_tilde_of
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_39.hex_2e.Thm_PositivityTheory_LocalParametersCuspidal_DepthZeroGlueing_whittaker_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option linter.unusedSectionVars false
namespace PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
theorem _root_.solution {m : ℕ} (π : IrrRep (GL (Fin (m + 1)) k)) (hπ : IsCuspidal π.ρ)
    (ψ : AddChar k Circle) (hψ : IsLevelOne ψ) (l : Module.Dual ℂ π.V) (hl : IsFunctional ψ π.ρ l)
    (v : π.V) (hv : v ∈ fixed π.ρ (KOne k (Fin (m + 1)))) (g : GL (Fin m) k)
    (hg : l (π.ρ (tilde (corner g)) v) ≠ 0) : valuation k ((GeneralLinearGroup.det g : kˣ) : k) = 1 :=
  WhittakerInverseTranspose.whittaker_support_tilde_of (fun π hπ ψ hψ l hl v hv g hg => whittaker_support π hπ ψ hψ l hl v hv g hg)
    π hπ ψ hψ l hl v hv g hg
end PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing
