-- Prove2me | Definitions.hex_e9.hex_ce.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairU
-- name    : Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairU
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:30:18.564975+00:00
-- url     : https://prove2.me/theorems/e9ce0d96-07f6-5b96-97d9-b190cdc298f6
-- title:
--   Locpair U
-- statement:
--   Definitions and structural lemmas for Locpair U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocalThetaKernels/LocpairU.lean

import Definitions.hex_ea.hex_9e.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locpair
import Definitions.hex_2b.hex_7f.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairUnit
import Definitions.hex_88.hex_f9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_MaxDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open MeasureTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] {ψ : AddChar (AF F) ℂ}
  [LocallyCompactSpace (Fv F v)]
section Gen
variable {G : Type} [Group G] {om : G →* Module.End ℂ ((κ → AF F) → ℂ)} {omv : G →* Module.End ℂ ((κ → Fv F v) → ℂ)}
end Gen
variable [IsModuleTopology (Fv F v) (Ev E v)] {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)}
  {JAv : Matrix α α (Ev E v)} {JBv : Matrix β β (Ev E v)} {co : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ}
  {dv : Darboux (symp (R := Fv F v) (cV σ v) (-1) JAv JBv) κ} {om : UG (cA σ) JB →* Module.End ℂ ((κ → AF F) → ℂ)}
  {omv : UG (cV σ v) JBv →* Module.End ℂ ((κ → Fv F v) → ℂ)}
end PositivityTheory.ThKH.Locpair


