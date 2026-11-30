-- Prove2me | Definitions.hex_8a.hex_1e.Def_RDR_HookContent_Forward
-- name    : RDR_HookContent_Forward
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:33:57.333343+00:00
-- url     : https://prove2.me/theorems/8a1efe79-09f8-54f8-8f09-bb6fbd3375d5
-- title:
--   Typed finite hook-content output and bounded tableau coordinates
-- statement:
--   For a Young diagram $\nu$ and a nonnegative alphabet bound $b$, a bounded semistandard tableau assigns labels in $\{0,\ldots,b-1\}$ to the cells, weakly increasing along rows and strictly increasing down columns. Its finite cell coordinates are included with their constructor and projection APIs.
--
--   The forward hook-content map takes a content tabloid with entries $1+i-j\le C(i,j)\le b$ to a bounded tableau and a hook tabloid:
--
--   $$C\longmapsto(T,H),\qquad T(i,j)=\operatorname{HC}(C)_1(i,j)-1.$$
--
--   This is the actual finite algorithm with its output packaged into the corresponding types. Its constructor uses the separately proved forward-validity certificate. The interface permits uniformity and circuit-output statements to refer to the same tableau data.
-- source:
--   Krattenthaler, Another involution principle-free bijective proof of Stanley’s hook-content formula, JCTA 88 (1999), arXiv:math/9807068, Definition JT and Algorithm HC, preprint pp. 4–5; supporting tableau interface for Lowe–Tan, STOC 2027 submission #994, §5.2.

import Definitions.hex_1a.hex_6a.Def_RDR_HookContent_Core
import Theorems.hex_57.hex_aa.Thm_RandomDimReduction_Channel_HookContent_algorithm_validity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace RandomDimReduction.Channel
attribute [local instance] Classical.propDecidable Classical.decEq
abbrev BoundedSemistandard (nu : YoungDiagram) (t : ℕ) :=
  {T : SemistandardYoungTableau nu // ∀ i j,(i,j)∈nu → T i j < t}


def boundedSemistandardCells {nu : YoungDiagram} {t : ℕ} (T : BoundedSemistandard nu t) : nu.cells → Fin t :=
  fun c=>⟨T.val c.val.1 c.val.2,T.property c.val.1 c.val.2 c.property⟩
lemma boundedSemistandardCells_injective (nu : YoungDiagram) (t : ℕ) :
    Function.Injective (@boundedSemistandardCells nu t) := by
  intro T U he
  apply Subtype.ext
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hc : (i,j)∈nu.cells
  · exact congrArg Fin.val (congrFun he ⟨(i,j),hc⟩)
  · rw [SemistandardYoungTableau.zeros _ hc,SemistandardYoungTableau.zeros _ hc]
instance boundedSemistandardFinite (nu : YoungDiagram) (t : ℕ) : Finite (BoundedSemistandard nu t) :=
  Finite.of_injective boundedSemistandardCells (boundedSemistandardCells_injective nu t)
instance boundedSemistandardFintype (nu : YoungDiagram) (t : ℕ) : Fintype (BoundedSemistandard nu t) :=Fintype.ofFinite _
def semistandardOfCells (nu : YoungDiagram) (d : ℕ) (f : nu.cells → Fin d)
    (hrow : ∀ a b : nu.cells,a.val.1=b.val.1 → a.val.2 < b.val.2 → f a ≤ f b)
    (hcol : ∀ a b : nu.cells,a.val.2=b.val.2 → a.val.1 < b.val.1 → f a < f b) :
    BoundedSemistandard nu d := by
  let T : SemistandardYoungTableau nu :=
    {entry:=fun i j=>if h : (i,j)∈nu.cells then (f ⟨(i,j),h⟩).val else 0
     row_weak':=by
       intro i a b hab hb
       have ha : (i,a)∈nu.cells:=nu.up_left_mem le_rfl hab.le hb
       change (i,b)∈nu.cells at hb
       rw [dif_pos ha,dif_pos hb]
       exact hrow ⟨(i,a),ha⟩ ⟨(i,b),hb⟩ rfl hab
     col_strict':=by
       intro a b j hab hb
       have ha : (a,j)∈nu.cells:=nu.up_left_mem hab.le le_rfl hb
       change (b,j)∈nu.cells at hb
       rw [dif_pos ha,dif_pos hb]
       exact hcol ⟨(a,j),ha⟩ ⟨(b,j),hb⟩ rfl hab
     zeros':=by intro i j hn;change (i,j)∉nu.cells at hn;exact dif_neg hn}
  refine ⟨T,?_⟩
  intro i j hc
  change (i,j)∈nu.cells at hc
  change (if h : (i,j)∈nu.cells then (f ⟨(i,j),h⟩).val else 0) < d
  rw [dif_pos hc]
  exact (f ⟨(i,j),hc⟩).isLt
lemma semistandardOfCells_cells (nu : YoungDiagram) (d : ℕ) (f : nu.cells → Fin d)
    (hrow : ∀ a b : nu.cells,a.val.1=b.val.1 → a.val.2 < b.val.2 → f a ≤ f b)
    (hcol : ∀ a b : nu.cells,a.val.2=b.val.2 → a.val.1 < b.val.1 → f a < f b) :
    boundedSemistandardCells (semistandardOfCells nu d f hrow hcol)=f := by
  funext c
  apply Fin.ext
  simp only [boundedSemistandardCells,semistandardOfCells]
  change (if h : (c.val.1,c.val.2)∈nu.cells then (f ⟨(c.val.1,c.val.2),h⟩).val else 0)=(f c).val
  rw [dif_pos c.property]
lemma youngCell_row_lt_card (lam : YoungDiagram) (c : ℕ×ℕ) (hc : c∈lam.cells) :
    c.1 < lam.cells.card := by
  have hr : c.1 < lam.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
  rw [YoungDiagram.colLen_eq_card] at hr
  have hb : (lam.col c.2).card ≤ lam.cells.card := Finset.card_le_card (Finset.filter_subset _ _)
  exact hr.trans_le hb
lemma youngCell_col_lt_card (lam : YoungDiagram) (c : ℕ×ℕ) (hc : c∈lam.cells) :
    c.2 < lam.cells.card := by
  have hr : c.2 < lam.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp hc
  rw [YoungDiagram.rowLen_eq_card] at hr
  have hb : (lam.row c.1).card ≤ lam.cells.card := Finset.card_le_card (Finset.filter_subset _ _)
  exact hr.trans_le hb
namespace HookContent
lemma algorithm_regionOrdered (B : ℕ) (nu : YoungDiagram) (C : Filling B) :
    RegionOrdered (processedRegion B nu 0) (shiftedFilling (algorithm (diagramHookGrid B nu) C).1) := algorithm_validity.1 B nu C
lemma shiftedGrid_row_weak {B : ℕ} (nu : YoungDiagram) (T : Filling B)
    (h : RegionOrdered (processedRegion B nu 0) (shiftedFilling T))
    (row : Fin B) (a b : Fin B) (hab : a.val ≤ b.val) (hb : (row.val,b.val)∈nu) :
    T (row,a) ≤ T (row,b) := by
  exact algorithm_validity.2.2.2.1 nu T h row a b hab hb
lemma shiftedGrid_col_strict {B : ℕ} (nu : YoungDiagram) (T : Filling B)
    (h : RegionOrdered (processedRegion B nu 0) (shiftedFilling T))
    (a b : HookGrid B) (ha : (a.1.val,a.2.val)∈nu) (hb : (b.1.val,b.2.val)∈nu)
    (hc : a.2=b.2) (hr : a.1.val < b.1.val) : T a < T b := by
  exact algorithm_validity.2.2.2.2 nu T h a b ha hb hc hr
def IsHookTabloid {B : ℕ} (nu : YoungDiagram) (H : Filling B) : Prop :=
  ∀ c : HookGrid B,(c.1.val,c.2.val)∈nu →
    (c.2.val : ℤ)+1-(nu.rowLen c.1.val : ℤ) ≤ H c ∧
      H c ≤ (nu.colLen c.2.val : ℤ)-(c.1.val : ℤ)-1
lemma algorithm_hookBounds {B : ℕ} (nu : YoungDiagram) (C : Filling B) :
    IsHookTabloid nu (algorithm (diagramHookGrid B nu) C).2 := algorithm_validity.2.2.1 nu C
def diagramCellGrid {nu : YoungDiagram} {B : ℕ} (hB : nu.cells.card ≤ B) (c : nu.cells) : HookGrid B :=
  (⟨c.val.1,(youngCell_row_lt_card nu c.val c.property).trans_le hB⟩,
   ⟨c.val.2,(youngCell_col_lt_card nu c.val c.property).trans_le hB⟩)


def gridTableauLabels {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B) (T : Filling B)
    (hbound : ∀ c : HookGrid B,(c.1.val,c.2.val)∈nu → 1 ≤ T c ∧ T c ≤ (b : ℤ)) : nu.cells → Fin b :=
  fun c=>⟨(T (diagramCellGrid hB c)-1).toNat,(Int.toNat_lt (by have hh:=hbound (diagramCellGrid hB c) c.property;omega)).mpr
    (by have hh:=hbound (diagramCellGrid hB c) c.property;omega)⟩
lemma gridTableauLabels_row {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B) (T : Filling B)
    (ho : RegionOrdered (processedRegion B nu 0) (shiftedFilling T))
    (hbound : ∀ c : HookGrid B,(c.1.val,c.2.val)∈nu → 1 ≤ T c ∧ T c ≤ (b : ℤ))
    (a c : nu.cells) (hr : a.val.1=c.val.1) (hc : a.val.2 < c.val.2) :
    gridTableauLabels hB T hbound a ≤ gridTableauLabels hB T hbound c := by
  have hrow : (diagramCellGrid hB a).1=(diagramCellGrid hB c).1:=Fin.ext hr
  have hmem : ((diagramCellGrid hB a).1.val,(diagramCellGrid hB c).2.val)∈nu := by
    change (a.val.1,c.val.2)∈nu
    rw [hr]
    exact c.property
  have hh:=shiftedGrid_row_weak nu T ho (diagramCellGrid hB a).1 (diagramCellGrid hB a).2 (diagramCellGrid hB c).2 hc.le hmem
  have he : ((diagramCellGrid hB a).1,(diagramCellGrid hB c).2)=diagramCellGrid hB c:=Prod.ext hrow rfl
  rw [he] at hh
  change (T (diagramCellGrid hB a)-1).toNat ≤ (T (diagramCellGrid hB c)-1).toNat
  exact Int.toNat_le_toNat (sub_le_sub_right hh 1)
lemma gridTableauLabels_col {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B) (T : Filling B)
    (ho : RegionOrdered (processedRegion B nu 0) (shiftedFilling T))
    (hbound : ∀ c : HookGrid B,(c.1.val,c.2.val)∈nu → 1 ≤ T c ∧ T c ≤ (b : ℤ))
    (a c : nu.cells) (hc : a.val.2=c.val.2) (hr : a.val.1 < c.val.1) :
    gridTableauLabels hB T hbound a < gridTableauLabels hB T hbound c := by
  have hh:=shiftedGrid_col_strict nu T ho (diagramCellGrid hB a) (diagramCellGrid hB c) a.property c.property (Fin.ext hc) hr
  have hlow:=(hbound (diagramCellGrid hB a) a.property).1
  change (T (diagramCellGrid hB a)-1).toNat < (T (diagramCellGrid hB c)-1).toNat
  exact (Int.toNat_lt_toNat (by omega)).mpr (sub_lt_sub_right hh 1)
def integerGridTableau {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B) (T : Filling B)
    (ho : RegionOrdered (processedRegion B nu 0) (shiftedFilling T))
    (hbound : ∀ c : HookGrid B,(c.1.val,c.2.val)∈nu → 1 ≤ T c ∧ T c ≤ (b : ℤ)) :
    BoundedSemistandard nu b :=
  semistandardOfCells nu b (gridTableauLabels hB T hbound)
    (gridTableauLabels_row hB T ho hbound) (gridTableauLabels_col hB T ho hbound)
lemma integerGridTableau_cells {nu : YoungDiagram} {B b : ℕ} (hB : nu.cells.card ≤ B) (T : Filling B)
    (ho : RegionOrdered (processedRegion B nu 0) (shiftedFilling T))
    (hbound : ∀ c : HookGrid B,(c.1.val,c.2.val)∈nu → 1 ≤ T c ∧ T c ≤ (b : ℤ)) :
    boundedSemistandardCells (integerGridTableau hB T ho hbound)=gridTableauLabels hB T hbound :=
  semistandardOfCells_cells nu b _ (gridTableauLabels_row hB T ho hbound) (gridTableauLabels_col hB T ho hbound)
abbrev ContentTabloid (nu : YoungDiagram) (b : ℕ) :=
  (c : nu.cells) → Set.Icc (1+(c.val.1 : ℤ)-(c.val.2 : ℤ)) (b : ℤ)


abbrev HookTabloid (nu : YoungDiagram) :=
  (c : nu.cells) → Set.Icc ((c.val.2 : ℤ)+1-(nu.rowLen c.val.1 : ℤ))
    ((nu.colLen c.val.2 : ℤ)-(c.val.1 : ℤ)-1)
def extendContent {nu : YoungDiagram} {b B : ℕ} (C : ContentTabloid nu b) : Filling B :=
  fun d=>if hd : (d.1.val,d.2.val)∈nu.cells then (C ⟨(d.1.val,d.2.val),hd⟩).val else 0
lemma extendContent_bounds {nu : YoungDiagram} {b B : ℕ} (C : ContentTabloid nu b) :
    IsContentTabloid (diagramHookGrid B nu) b (extendContent C) := by
  intro c hc
  have hm : (c.1.val,c.2.val)∈nu.cells:=of_decide_eq_true hc
  unfold extendContent
  rw [dif_pos hm]
  exact (C ⟨(c.1.val,c.2.val),hm⟩).property
lemma forward_output_bounds {nu : YoungDiagram} {b B : ℕ} (C : ContentTabloid nu b) :
    ∀ c : HookGrid B,(c.1.val,c.2.val)∈nu →
      1 ≤ (algorithm (diagramHookGrid B nu) (extendContent C)).1 c ∧
      (algorithm (diagramHookGrid B nu) (extendContent C)).1 c ≤ (b : ℤ) := by
  exact algorithm_validity.2.1 nu (extendContent C) b (extendContent_bounds C)

def forward {nu : YoungDiagram} {b B : ℕ} (hB : nu.cells.card ≤ B) (C : ContentTabloid nu b) :
    BoundedSemistandard nu b × HookTabloid nu :=
  (integerGridTableau hB (algorithm (diagramHookGrid B nu) (extendContent C)).1
    (algorithm_regionOrdered B nu (extendContent C)) (forward_output_bounds C),
   fun c=>⟨(algorithm (diagramHookGrid B nu) (extendContent C)).2 (diagramCellGrid hB c),
     algorithm_hookBounds nu (extendContent C) (diagramCellGrid hB c) c.property⟩)
lemma forward_tableau_cells {nu : YoungDiagram} {b B : ℕ} (hB : nu.cells.card ≤ B) (C : ContentTabloid nu b) :
    boundedSemistandardCells (forward hB C).1=
      gridTableauLabels hB (algorithm (diagramHookGrid B nu) (extendContent C)).1 (forward_output_bounds C) :=
  integerGridTableau_cells hB _ (algorithm_regionOrdered B nu (extendContent C)) (forward_output_bounds C)
end HookContent
end RandomDimReduction.Channel


