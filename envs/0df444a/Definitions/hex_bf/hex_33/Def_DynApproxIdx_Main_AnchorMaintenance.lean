-- Prove2me | Definitions.hex_bf.hex_33.Def_DynApproxIdx_Main_AnchorMaintenance
-- name    : DynApproxIdx_Main_AnchorMaintenance
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T08:41:48.183823+00:00
-- url     : https://prove2.me/theorems/bf33936c-e8ee-5edb-ae6d-7cad176c1f77
-- title:
--   Level-tagged row repairs and native private anchor drivers
-- statement:
--   A row repair describes a consecutive splice at each parse level, with unique owner identifiers and a pivot in the edited region. A canonical cut is measured by the total preceding width plus the within-row offset. The logical repair erases and reinserts the refreshed bands, moving surviving endpoints and retaining their immutable words. The native driver contract uses the numerical splice data and a time allowance based on the sizes of the replaced rows and bands.
-- source:
--   Derived from the local run repair and paired anchor construction of Dynamic Approximate Text Indexing, Sections 7–9. Connects NativeAnchorCatalogPatch.Indexed to the private paired dictionary.

import Definitions.hex_9f.hex_3d.Def_DynApproxIdx_Main_PrivateServiceAssembly
import Definitions.hex_e5.hex_21.Def_DynApproxIdx_Main_NativeAnchorCatalogPatch

namespace DynApproxIdx.Main.AnchorGeometry
open NativeAnchorCatalogPatch.Indexed
def key (r : Record) := Nat.pair r.key.1 r.key.2
def keys (rs : List Record) := (rs.map key).toFinset
def affected (alpha reach : ℕ) (pre patch post : List Row) :=
  changed alpha reach (pre.reverse.take (2*reach)) patch (post.take (2*reach))

def canonicalCut (rows : List Row) (k : Key) : ℕ :=
  let test := fun a : Row => decide (a.id ≠ k.1)
  widths (rows.takeWhile test) +
    (k.2 + 1) * (((rows.dropWhile test).head?.map (fun a => a.item.2)).getD 0)

end DynApproxIdx.Main.AnchorGeometry

namespace DynApproxIdx.Main.AnchorMaintenance
open PrivateServiceAssembly NativeAnchorCatalogPatch.Indexed AnchorGeometry

/-- One local row replacement at each parse level. The level tags
distinguish identical owner and offset keys in separate catalogs. -/
structure Repairs where
  levels : Finset ℕ
  alpha : ℕ
  reach : ℕ
  pre : ℕ → List Row
  old : ℕ → List Row
  new : ℕ → List Row
  post : ℕ → List Row

def Repairs.catalog (R : Repairs) (mid : ℕ → List Row) (l : ℕ) : List Record :=
  records R.alpha R.reach (R.pre l ++ mid l ++ R.post l)

def Repairs.changed (R : Repairs) (mid : ℕ → List Row) (l : ℕ) : Finset ℕ :=
  keys (affected R.alpha R.reach (R.pre l) (mid l) (R.post l))

def Repairs.tagged (R : Repairs) (sets : ℕ → Finset ℕ) : Finset ℕ :=
  R.levels.biUnion fun l => (sets l).image (Nat.pair l)

def Repairs.domain (R : Repairs) (mid : ℕ → List Row) :=
  R.tagged fun l => keys (R.catalog mid l)

def Repairs.erase (R : Repairs) := R.tagged (R.changed R.old)
def Repairs.add (R : Repairs) := R.tagged (R.changed R.new)

def Repairs.limit (R : Repairs) :=
  ∑ l ∈ R.levels, ((R.old l).length + (R.new l).length + 4 * R.reach) * (2 * (R.alpha+1))

def Repairs.Unique (R : Repairs) :=
  ∀ l ∈ R.levels, ((R.pre l ++ R.old l ++ R.post l).map Row.id).Nodup ∧
    ((R.pre l ++ R.new l ++ R.post l).map Row.id).Nodup

def identifier (l : ℕ) (r : Record) := Nat.pair l (key r)

def Placed (D : Table) (l : ℕ) (r : Record) :=
  let i := identifier l r
  D.level i = l ∧ D.lo i + r.left = D.cut i ∧ D.cut i + r.right = D.hi i

def Represents (D : Table) (R : Repairs) (mid : ℕ → List Row) (T : List ℕ) :=
  D.live = R.domain mid ∧ D.valid T ∧ ∀ l ∈ R.levels, ∀ r ∈ R.catalog mid l, Placed D l r

/-- New numerical widths and cut positions are needed only for refreshed keys. -/
structure Fresh where
  cut : ℕ → ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ

def Fresh.Fits (X : Fresh) (R : Repairs) (U : List ℕ) :=
  ∀ l ∈ R.levels, ∀ r ∈ R.catalog R.new l,
    let i := identifier l r
    i ∈ R.add → X.left i = r.left ∧ X.right i = r.right ∧
      r.left ≤ X.cut i ∧ X.cut i + r.right ≤ U.length

def Apart (D : Table) (o : Op) (i : ℕ) : Prop :=
  match o with
  | .ins p _ => D.hi i ≤ p ∨ p ≤ D.lo i
  | .del p => D.hi i ≤ p ∨ p < D.lo i
  | .qry _ _ => False

def moved (D : Table) (o : Op) (i j : ℕ) :=
  match o with
  | .ins p _ => if D.hi i ≤ p then j else j+1
  | .del p => if D.hi i ≤ p then j else j-1
  | .qry _ _ => j

/-- Keep the immutable words of every surviving key. Spell only the new
pairs. This denotes a logical table transition, without a linear scan. -/
def repair (D : Table) (R : Repairs) (X : Fresh) (o : Op) (U : List ℕ) : Table :=
  ⟨R.domain R.new,
   fun i => if i ∈ R.add then (Nat.unpair i).1 else D.level i,
   fun i => if i ∈ R.add then X.cut i - X.left i else moved D o i (D.lo i),
   fun i => if i ∈ R.add then X.cut i else moved D o i (D.cut i),
   fun i => if i ∈ R.add then X.cut i + X.right i else moved D o i (D.hi i),
   fun i => if i ∈ R.add then
     ((PMEdits.Main.frag U (X.cut i-X.left i) (X.cut i)).reverse,
       PMEdits.Main.frag U (X.cut i) (X.cut i+X.right i))
     else D.words i⟩

end DynApproxIdx.Main.AnchorMaintenance

namespace DynApproxIdx.Main.AnchorMaintenance
open PrivateServiceAssembly NativeAnchorCatalogPatch.Indexed AnchorGeometry

def Repairs.rows (R : Repairs) (mid : ℕ → List Row) (l : ℕ) :=
  R.pre l ++ mid l ++ R.post l

def Canonical (D : Table) (R : Repairs) (mid : ℕ → List Row) :=
  ∀ l ∈ R.levels, ∀ r ∈ R.catalog mid l,
    D.cut (identifier l r) = canonicalCut (R.rows mid l) r.key

def Aligned (R : Repairs) (o : Op) (l : ℕ) :=
  match o with
  | .ins p _ => widths (R.pre l) ≤ p ∧ p ≤ widths (R.pre l ++ R.old l) ∧
      widths (R.new l) = widths (R.old l) + 1
  | .del p => widths (R.pre l) ≤ p ∧ p < widths (R.pre l ++ R.old l) ∧
      widths (R.old l) = widths (R.new l) + 1
  | .qry _ _ => False

/-- A local edit certificate describes row geometry, without any claim
about surviving words or the domain and correctness of the next table. -/
structure Edit (D : Table) (R : Repairs) (X : Fresh) (T : List ℕ) (o : Op) : Prop where
  valid : o.Valid T
  edit : ∀ κ P, o ≠ .qry κ P
  unique : R.Unique
  before : Represents D R R.old T
  centers : Canonical D R R.old
  size : ∀ l ∈ R.levels, widths (R.rows R.old l) = T.length
  pivot : ∀ l ∈ R.levels, Aligned R o l
  nonemptyLeft : ∀ l ∈ R.levels, ∀ r ∈ R.catalog R.old l, 0 < r.left
  fresh : ∀ l ∈ R.levels, ∀ r ∈ R.catalog R.new l,
    let i := identifier l r
    i ∈ R.add → X.left i = r.left ∧ X.right i = r.right ∧
      X.cut i = canonicalCut (R.rows R.new l) r.key

end DynApproxIdx.Main.AnchorMaintenance

open DynBrooks DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM hiding Op
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

namespace DynApproxIdx.Main.AnchorMaintenance
open DynApproxIdx.Main.PrivateServiceAssembly
open DynApproxIdx.Main.IndexEntry

open DynApproxIdx.Main.FixedScaleController (Initialized observe)
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc overhead Result)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Stable Invariant)
open DynApproxIdx.Main.NativeFallbackQueryOperation (machineOf hardPc)
open DynApproxIdx.Main.NativeGoodPathSupport (combined)
open DynApproxIdx.Main.NativeGoodHandlerCoreWindow (AfterGate slotPc Reentry Step)

open DynApproxIdx.Main.FlatIndex (isQuery wrap nextPc)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (editHistory)
open DynApproxIdx.Main.NativeRestrictedTrace (OperationResult)
open DynApproxIdx.Main.ReplayArray

/-- Edit data consists of row replacements and numerical information for
fresh keys. The caller may use the proved next-table invariant to establish
the private memory relation after the operation. -/
def EditRun (D : Table) (T U : List ℕ) (o : Op) (post : Table → Prop)
    (time B : ℝ) (bad : Prop) : Prop :=
  ∃ (R : Repairs) (X : Fresh) (base rate : ℝ),
    let E := repair D R X o (o.apply T)
    U = o.apply T ∧ Edit D R X T o ∧
    (Represents E R R.new U → Canonical E R R.new → post E) ∧
    (¬bad → 0 ≤ base ∧ 1 ≤ rate ∧ time ≤ base + rate * R.limit ∧
      base + rate * R.limit ≤ B)

/-- A native query leaves the paired dictionary intact. A native edit
returns by the row repair interface, without assuming a paired Patch. -/
def Normal (D : Table) (T U : List ℕ) (o : Op) (post : Table → Prop)
    (k : ℕ) (out : List ℕ) (time B : ℝ) (bad : Prop) : Prop :=
  match o with
  | .qry κ P => post D ∧ U = T ∧ Observed D T P κ k out time B bad
  | _ => EditRun D T U o post time B bad

def Driver {w : ℕ} (f : ℕ → Program) (η : ℕ → BitVec w) (I : Rep w)
    (σ : List Op) (s k i : ℕ) (o : Op) (bad : Prop) (S B : ℝ) : Prop :=
  ∀ (R : Program) (pc : ℕ) (x : Config w) (D : Table), x.pc = pc → At R pc (f pc) →
    Args s k (textAt σ i).length o x →
    I (editHistory σ i) (textAt σ i) D x.coinPos (slice s x.mem) →
    ∃ u v : ℕ, Segment R η x s u S ∧ Segment R η (run R η x u) s v S ∧
      let y := run R η (run R η x u) v
      let post := fun E => I (editHistory σ (i+1)) (textAt σ (i+1)) E y.coinPos (slice s y.mem)
      y.input = [] ∧
      ((∃ out, y.pc = startPc 0 0 ∧ y.output = x.output ++ out ∧
        Normal D (textAt σ i) (textAt σ (i+1)) o post k out ((u : ℝ) + v) B bad) ∨
       (post D ∧ textAt σ (i+1) = textAt σ i ∧
        ∃ κ P, o = .qry κ P ∧ bad ∧ y.output = x.output ∧ y.pc = pc+(f pc).length ∧
          PreparedPattern s k (textAt σ i).length κ P (observe y).mem))

def DriverFamily (c : ℝ) (e : ℕ) (a : ℝ) (ed qu : ℕ → Program) (A : ℝ) (d : ℕ) : Prop :=
  0 < A ∧ ∀ k : ℕ, 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ → 4^k < s →
    ∀ w : ℕ, d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
    let L := Real.logb 2 s
    let F := c^k * L^k / (Nat.factorial k : ℝ)
    let space := A * s * F * L^e
    ∃ (fault : ℕ → Set (ℕ → BitVec w)) (I : (ℕ → BitVec w) → Rep w),
      (∀ i < σ.length, coinMeasure w (fault i) ≤ ENNReal.ofReal ((s : ℝ)^(-a))) ∧
      (∀ η, ∃ D : Table, D.live = ∅ ∧ I η [] [] D 0 (fun _ => 0)) ∧
      ∀ η i o, σ[i]? = some o →
        (∀ D coins m, I η (editHistory σ i) (textAt σ i) D coins m →
          LeReal {j | m j ≠ 0}.encard space) ∧
        ((∀ κ P, o = .qry κ P → directCount k (textAt σ i).length P.length κ = none) →
          Driver (if isQuery o then qu else ed) η (I η) σ s k i o (η ∈ fault i) space
            (A * (F + queryCharge k σ i) * L^e))

def Native : Prop :=
  Need_native_range_tree_build_fragment →
  Need_native_range_tree_erase_report_fragments →
  Need_native_range_tree_first_witness_fragment →
  Need_native_dyadic_apply_point_deletes →
  Need_native_dyadic_current_singleton →
  Need_native_dyadic_reclaim_slot_slice →
  Need_native_dyadic_resume_range_build →
  Need_static_one_sided_errata_oracle_index →
  AggregateBounds →
  ∃ c : ℝ, 192 ≤ c ∧ ∃ e : ℕ, ∀ a : ℝ, 0 < a →
    ∃ (ed qu : ℕ → Program) (A : ℝ) (d : ℕ), DriverFamily c e a ed qu A d

end DynApproxIdx.Main.AnchorMaintenance


