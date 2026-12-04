-- Prove2me | Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T19:20:51.554746+00:00
-- url     : https://prove2.me/theorems/5bb2df0d-ff33-59fb-b523-da3d255d8c0b
-- title:
--   Bockstein Base Change P
-- statement:
--   Definitions and structural lemmas for Bockstein Base Change P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinBaseChangeP.lean

import Mathlib
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_aa.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_StmtPhi
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
def GlueL : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
  (Amp : ∀ M : Model l K, E.LineData M.X → Prop), B.CompatH l → E.RIn l → E.FirstChernUniqueEtale → (∀ M D, Amp M D → Etale D.f) →
    (∀ M : Model l K, M.Sm → ∃ D, Amp M D) → (dat Amp).Laws Model.Sm
def GlueE : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
  (Amp : ∀ M : Model l K, E.LineData M.X → Prop), E.EtMap l K → Nonempty (EMap Model.Sm (dat Amp))
def GlueB : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
  (Amp : ∀ M : Model l K, E.LineData M.X → Prop), B.Main l → B.Compat l → B.FirstChernCompatible l →
    ∃ (β : BMap Model.Sm (dat Amp)) (β₁ : BPhi β), @β₁.pull = @datPull l _ K Amp
def BocksteinBaseChangeP : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K],
  ∃ Amp : ∀ M : Model l K, E.LineData M.X → Prop, (∀ M D, Amp M D → Etale D.f) ∧ (∀ M : Model l K, M.Sm → ∃ D, Amp M D) ∧
    Nonempty (PMap Model.Sm (dat Amp)) ∧ ∀ r : Res l K, Nonempty (FMap Model.Sm r.perC r.iso (dat Amp) (datPull Amp))
end CrystallineSemistableComparison


