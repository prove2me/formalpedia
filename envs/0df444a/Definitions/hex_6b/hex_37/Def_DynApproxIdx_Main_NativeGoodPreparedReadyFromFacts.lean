-- Prove2me | Definitions.hex_6b.hex_37.Def_DynApproxIdx_Main_NativeGoodPreparedReadyFromFacts
-- name    : DynApproxIdx_Main_NativeGoodPreparedReadyFromFacts
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T05:57:34.918075+00:00
-- url     : https://prove2.me/theorems/6b37ba47-f8fc-5e32-94a9-e61724ac0c03
-- title:
--   Ordinary readiness and an origin floor imply prepared readiness
-- statement:
--   Ordinary readiness after old-side publication and the certified provenance floor together provide every field of the origin-aware prepared callback used by the compiler schedule.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's paired patch executor and origin-aware compiler schedule.

import Definitions.hex_02.hex_be.Def_DynApproxIdx_Main_NativeParseLevelsCompilerScheduleReadyNoLetter

namespace DynApproxIdx.Main.NativeGoodPreparedReadyFromFacts
open DynBrooks TemporarySideJournal NativeParseLevelsCompilerScheduleReadyNoLetter
open NativeExecuteEditLayer NativeExecutePatchPair NativeExecutePatchPairOrigin NativePrepareEditPatchBuffers
open SignatureArena SignatureProvenance OrderedNameTable

/-- Ordinary prepared pair readiness plus the certified provenance floor assemble the full
origin-aware callback required by the compiler schedule. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ : ℕ) (p : NativeExecuteEditLayer.Plan)
    (u z : DynBrooks.Config bits),
    NativePrepareEditPatchBuffers.Result p.op p.current.U p.current.cut p.oldMiddle p.newMiddle
      p.current.original p.decode p.name p.before p.after p.current.widths p.current.sides
      (TemporarySideJournal.observe u) (TemporarySideJournal.observe z) →
    (Ready σ p.radix p.current.top p.root .old p.edges p.left p.current.widths p.current.sides
      p.dictionary p.vocabulary z ∧
     ReadyAfterOld σ p.radix p.current.top p.edges p.left p.right p.current.widths p.current.sides
      p.dictionary p.vocabulary z) →
    (∀ i ∈ SignatureProvenance.optional ((SignatureArena.observe z).put 50 p.root)
      50 p.dictionary, 160 ≤ i) →
    PreparedReady σ p u z

end DynApproxIdx.Main.NativeGoodPreparedReadyFromFacts


