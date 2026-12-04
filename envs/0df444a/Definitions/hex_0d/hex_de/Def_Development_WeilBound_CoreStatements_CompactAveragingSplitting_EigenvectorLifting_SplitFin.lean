-- Prove2me | Definitions.hex_0d.hex_de.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitFin
-- name    : Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitFin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T04:36:34.383251+00:00
-- url     : https://prove2.me/theorems/0dde99c3-aeda-5473-8886-254af6c363bf
-- title:
--   Split Fin
-- statement:
--   Definitions and structural lemmas for Split Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitFin.lean

import Definitions.hex_a7.hex_66.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitAsm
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
namespace PositivityTheory.ThK.SplitAsm
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip
open PositivityTheory.KCo PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitDict PositivityTheory.ThK ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
local instance measFv (v : Pl F) : MeasurableSpace (Fv F v) := borel _
local instance borelFv (v : Pl F) : BorelSpace (Fv F v) := ⟨rfl⟩
open Classical in

def oneMaps (v : Pl F) (P : Type) [AddCommGroup P] [Module ℂ P]
    (p : ((Fin a × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] P) (p' : ((Fin a' × Fin (a + a') → Fv F v) → ℂ) →ₗ[ℂ] P) :
    FinMaps F a a' where
  Pi := fun _ => P
  p := fun v' => if h : v' = v then h ▸ p else 0
  p' := fun v' => if h : v' = v then h ▸ p' else 0
def IntEq : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (x : Fv F v), x ∈ 𝒪[Fv F v] ↔ x ∈ v.adicCompletionIntegers F
end PositivityTheory.ThK.SplitAsm


