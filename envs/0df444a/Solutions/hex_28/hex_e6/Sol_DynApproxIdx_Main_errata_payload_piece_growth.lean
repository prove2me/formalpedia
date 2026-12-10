-- Prove2me | solution 1 for DynApproxIdx.Main.errata_payload_piece_growth
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:05:23.896506+00:00
-- url     : https://prove2.me/submissions/9ddaa179-363f-452e-8c50-6279533bd49a

import Definitions.hex_61.hex_7c.Def_DynApproxIdx_Main_ErrataPayloadPieceBound
import Theorems.hex_ce.hex_da.Thm_DynApproxIdx_Main_native_materialize_catalog_slice_window

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPayload
open DynApproxIdx.Main.NativeCatalogSlice (Slice)
open DynApproxIdx.Main.NativeCatalogSliceWindow (window extent spell)
open DynApproxIdx.Main.NativeAnchorKeyCompare (endpoint oriented)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem spellLength (back : Bool) (xs : List Slice) (good : NativeErrataSliceCopies.valid back xs) :
    (spell back xs).length=extent xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := good x (List.mem_cons_self ..)
    have width : (NativeCatalogSlice.view back x).length=x.size := by
      cases back <;> simp only [NativeCatalogSlice.view,oriented,endpoint,if_true,if_false,Bool.false_eq_true,List.length_take,
        List.length_reverse,List.length_drop] at * <;> omega
    change (NativeCatalogSlice.view back x++spell back xs).length=x.size+extent xs
    rw [List.length_append,width,ih (fun y mem=>good y (List.mem_cons_of_mem _ mem))]

private theorem emptyWindow (back : Bool) (xs : List Slice) (l r : ℕ) (ord : r ≤ l) :
    window back xs l r=[] := by
  induction xs generalizing l r with
  | nil => rfl
  | cons x xs ih =>
    rw [window,if_neg (by omega)]
    exact ih _ _ (by omega)

private theorem insertion (back : Bool) (ref key : NativeLexCatalogOrder.Key) (d : ℕ) :
    material back ref key d .insertion =
      window back key.slices 0 d ++ window back ref.slices d (d+1) ++ window back key.slices d (key.text back).length := by
  unfold material
  simp [tasks,pieces,Piece.task,Piece.key,NativeCatalogSliceTask.task,NativeCatalogSliceTask.Cut.index,
    NativeCatalogSliceBatch.result,List.append_assoc]

private theorem deletion (back : Bool) (ref key : NativeLexCatalogOrder.Key) (d : ℕ) :
    material back ref key d .deletion =
      window back key.slices 0 d ++ window back key.slices (d+1) (key.text back).length := by
  unfold material
  simp [tasks,pieces,Piece.task,Piece.key,NativeCatalogSliceTask.task,NativeCatalogSliceTask.Cut.index,
    NativeCatalogSliceBatch.result]

private theorem substitution (back : Bool) (ref key : NativeLexCatalogOrder.Key) (d : ℕ) :
    material back ref key d .substitution =
      window back key.slices 0 d ++ window back ref.slices d (d+1) ++ window back key.slices (d+1) (key.text back).length := by
  unfold material
  simp [tasks,pieces,Piece.task,Piece.key,NativeCatalogSliceTask.task,NativeCatalogSliceTask.Cut.index,
    NativeCatalogSliceBatch.result,List.append_assoc]

private theorem windowsSize (back : Bool) (xs : List Slice) (l r : ℕ) :
    (window back xs l r).length ≤ xs.length := by
  induction xs generalizing l r with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [window]
    split
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih _ _)
    · exact (ih _ _).trans (Nat.le_succ _)

private theorem beforeAfter (back : Bool) (xs : List Slice) (u v r : ℕ) (order : u ≤ v) :
    (window back xs 0 u).length+(window back xs v r).length ≤ xs.length+1 := by
  induction xs generalizing u v r with
  | nil => simp [window]
  | cons x xs ih =>
    by_cases inside : u ≤ x.size
    · have before : (window back (x::xs) 0 u).length ≤ 1 := by
        rw [window]
        have empty : window back xs (0-x.size) (u-x.size)=[] := by
          exact emptyWindow back xs (0-x.size) (u-x.size) (by omega)
        rw [empty]
        split <;> simp
      have after:=windowsSize back (x::xs) v r
      omega
    · have low : ¬min x.size v < min x.size r := by omega
      have later : window back (x::xs) v r=window back xs (v-x.size) (r-x.size) := by
        rw [window,if_neg low]
      have early : (window back (x::xs) 0 u).length ≤ 1+(window back xs 0 (u-x.size)).length := by
        rw [window,Nat.zero_sub]
        split <;> simp
      have rest:=ih (u-x.size) (v-x.size) (r-x.size) (by omega)
      rw [later]
      simp only [List.length_cons]
      omega

private theorem positiveWindow (back : Bool) (xs : List Slice) (l r : ℕ) (y : Slice)
    (hy : y∈window back xs l r) : 0 < y.size := by
  induction xs generalizing l r with
  | nil => simp [window] at hy
  | cons x xs ih =>
    rw [window] at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | tail
      · change 0 < min x.size r-min x.size l
        omega
      · exact ih _ _ tail
    · exact ih _ _ hy

private theorem lengthExtent (xs : List Slice) (p : ∀x∈xs,0 < x.size) : xs.length ≤ extent xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have head:=p x (List.mem_cons_self ..)
    have rest:=ih (fun x mem=>p x (List.mem_cons_of_mem _ mem))
    change xs.length+1 ≤ x.size+extent xs
    omega

private theorem oneLetter (back : Bool) (xs : List Slice) (d : ℕ) (ok : NativeErrataSliceCopies.valid back xs) :
    (window back xs d (d+1)).length ≤ 1 := by
  let ys:=window back xs d (d+1)
  have cut:=native_materialize_catalog_slice_window.1 back xs d (d+1) (by omega) ok
  have sem : spell back ys=((spell back xs).drop d).take 1 := by simpa [ys,show d+1-d=1 by omega] using cut.1
  have real : (spell back ys).length=extent ys := spellLength back ys cut.2.2
  have labels := lengthExtent ys (fun y mem=>positiveWindow back xs d (d+1) y mem)
  have atMost : (spell back ys).length≤1 := by rw [sem,List.length_take];omega
  change ys.length ≤ 1
  omega

theorem solution : ErrataPayloadPieceBound.Spec := by
  refine ⟨beforeAfter,oneLetter,?_⟩
  intro back ref key d f refOk
  have letter:=oneLetter back ref.slices d refOk
  cases f
  · rw [insertion]
    have count:=beforeAfter back key.slices d d (key.text back).length (by omega)
    simp only [List.length_append]
    omega
  · rw [deletion,List.length_append]
    exact beforeAfter back key.slices d (d+1) (key.text back).length (by omega)
  · rw [substitution]
    have count:=beforeAfter back key.slices d (d+1) (key.text back).length (by omega)
    simp only [List.length_append]
    omega
  · change (window back key.slices d (key.text back).length++[]).length≤_
    rw [List.append_nil]
    simpa using windowsSize back key.slices d (key.text back).length
  · change (window back key.slices (d+1) (key.text back).length++[]).length≤_
    rw [List.append_nil]
    simpa using windowsSize back key.slices (d+1) (key.text back).length
