-- Prove2me | Definitions.hex_71.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FormsSubsetFormsOnEmpty
-- name    : Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FormsSubsetFormsOnEmpty
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:59:19.804724+00:00
-- url     : https://prove2.me/theorems/71979cdd-edaa-53ce-b241-0293f386a71e
-- title:
--   Forms Subset Forms On Empty
-- statement:
--   Definitions and structural lemmas for Forms Subset Forms On Empty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FormsSubsetFormsOnEmpty.lean

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_99.hex_88.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RationalUnipotentLeParabolicStatement
import Definitions.hex_fd.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermModerateGrowthInheritedStatement
import Definitions.hex_6e.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermParabolicKFiniteStatement
import Definitions.hex_14.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermSmoothModerateGrowthStatement
import Definitions.hex_5d.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FiniteDimensionalOfParts
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin.Rg
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev
section Main
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {m : ℕ}
  {X Y : Matrix (Fin V.rank) (Fin m) D.host.E} {U : Subgroup (GA D V)}
  {ε : D.what₂.Tau → Fin V.rank → Bool} {fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
  {W : D.what₂.Tau → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)]
  {ρ : ∀ τ, Representation ℂ (Formalism.REAL.KG (ε τ)) (W τ)} {c : D.what₂.Tau → ℕ → ℂ}
end Main
end GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin.Rg


