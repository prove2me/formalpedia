-- Prove2me | Definitions.hex_cf.hex_18.Def_DynApproxIdx_Main_NativeParseLevelsTextImageScheduleFeasible
-- name    : DynApproxIdx_Main_NativeParseLevelsTextImageScheduleFeasible
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T04:09:14.772191+00:00
-- url     : https://prove2.me/theorems/cf1803a9-4b36-50df-a683-21e46108205c
-- title:
--   Carry local text and a sound parse image through a feasible edit schedule
-- statement:
--   When each pending plan is tied to its source tree in a sound parse image and its actual runner witness satisfies the layout bounds for that execution, the full origin-aware schedule preserves the sound image and the localized edit relation through the final state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_f7.hex_24.Def_DynApproxIdx_Main_NativeParseLevelsTextEffectFeasible
import Definitions.hex_7f.hex_95.Def_DynApproxIdx_Main_NativeParseLevelsScheduleStable
import Definitions.hex_1f.hex_5d.Def_DynApproxIdx_Main_NativeEditOriginScheduleOfPlans

namespace DynApproxIdx.Main.NativeParseLevelsTextImageScheduleFeasible
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeParseLevels NativeParseLevelsSoundAdvance NativeParseLevelsTextEffectFeasible
open NativeParseLevelsTextLift
open NativeRunEditDirectory NativeRunEditDirectoryOrigin NativeEditDirectoryStepOrigin
open NativeEditOriginScheduleOfPlans NativeEditScheduleOfPlans NativeEditLayerMeaning
open NativeExecuteEditLayer NativeNumericFormation OrderedNameTable MeasuredParseEndpoints
open NativeMeasuredSplice NativePermanentSideArguments
open NativeLazyParseSide (Cache)
open LocalParseSplice (applies)
open Classical

/-- A remaining-level state keeps a sound physical parse image and carries the current
localized patch to the corresponding transformed text. -/
def Invariant {w : ℕ} (edit : LocalParseSplice.Patch) (j : ℕ)
    (x y : Tokens) (s : Config w) : Prop :=
  applies edit x y ∧
  ∃ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
      (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
      (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ),
    ImageWithSound ops arenas D H top U rows xs dones decs names (SignatureArena.observe s) ∧
    ∀ mo, highReady (minSource D H) (dones mo)

/-- The compiler-facing premises for the current plan identify its source tree in the
image and supply the actual runner layout. -/
def HeadReady {w : ℕ} (K : Context w)
    (Pending : List Plan → LocalParseSplice.Patch → ℕ → Tokens → Tokens → Config w → Prop) : Prop :=
  ∀ (p : Plan) (ps : List Plan) (edit : LocalParseSplice.Patch) (j : ℕ)
    (x y : Tokens) (s : Config w) (N base : ℕ) (W : Workspace) (cache : Cache)
    (ops : ℕ → FragmentPass) (arenas : Pass → Arena)
    (D H top U : ℕ) (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ),
    Pending (p::ps) edit j x y s →
    NativeEditDirectoryStepOrigin.Ready K.σ N base p W cache K.ω s →
    ImageWithSound ops arenas D H top U rows xs dones decs names (SignatureArena.observe s) →
    (∀ mo, highReady (minSource D H) (dones mo)) →
    ∃ (hi : ℕ) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ),
      p.op = ops j ∧ p.current.original = xs j ∧ p.decode = decs j ∧
      p.current.top = top ∧ p.current.U = U ∧ j < H ∧ H = K.H ∧
      FitsEffect K N p W cache s ops arenas D H U rows xs dones decs names j hi dec name

/-- If each pending plan has the compiler's image/layout witness, then the origin-aware
schedule carries both the physical parse image and the localized text patch to its end. -/
def Spec : Prop :=
  ∀ (w : ℕ) (K : Context w) (finish : Acceptance w)
    (Pending : List Plan → LocalParseSplice.Patch → ℕ → Tokens → Tokens → Config w → Prop),
    NativeEditOriginScheduleOfPlans.Steps K finish Pending → HeadReady K Pending →
    ∀ (ps : List Plan) (edit : LocalParseSplice.Patch) (j : ℕ)
      (x y : Tokens) (s : Config w),
      Pending ps edit j x y s → Invariant edit j x y s →
      NativeRunEditDirectoryOrigin.Schedule K
        (fun e d => finish e d ∧ ∃ x y, Invariant e K.H x y d)
        (layersOf ps) edit j x y s (timeOf ps) (slackOf ps)

end DynApproxIdx.Main.NativeParseLevelsTextImageScheduleFeasible


