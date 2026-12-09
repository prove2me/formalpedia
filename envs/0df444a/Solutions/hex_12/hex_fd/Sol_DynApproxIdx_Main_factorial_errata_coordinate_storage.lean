-- Prove2me | solution 1 for DynApproxIdx.Main.factorial_errata_coordinate_storage
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:59:53.5959+00:00
-- url     : https://prove2.me/submissions/10011a36-72e3-45b0-994d-e8c894acc7cb

import Definitions.hex_04.hex_3b.Def_DynApproxIdx_Main_StaticCatalogWork
import Theorems.hex_eb.hex_90.Thm_DynApproxIdx_Main_amortize_prepared_errata_family
import Theorems.hex_1c.hex_a9.Thm_DynApproxIdx_Main_prepared_errata_light_child_halving
import Theorems.hex_c9.hex_a9.Thm_DynApproxIdx_Main_factorial_errata_rank_recurrence
open DynApproxIdx.Main ErrataDivergence BatchedErrata ErrataBuckets StaticCatalogs SubstitutionCoordinates StaticBucketStorage
open MajorityReference PreparedLightChildren ErrataRankCharge PreparedStorageWork StaticCatalogWork ErrataRankBudget IndexedErrata
private theorem sum_cat (id : ℕ) (f : List Entry → ℕ) (X Y : List (List Entry)) :
    storage id f (X++Y)=storage id f X+storage id f Y := by simp [storage]
private theorem sum_congr {α : Type} (ls : List α) (f g : α → ℕ)
    (h : ∀ a∈ls,f a=g a) : (ls.map f).sum=(ls.map g).sum :=
  congrArg List.sum (List.map_congr_left h)
private theorem sum_le {α : Type} (ls : List α) (f g : α → ℕ)
    (h : ∀ a∈ls,f a≤g a) : (ls.map f).sum≤(ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))
private theorem sum_scale {α : Type} (ls : List α) (f : α → ℕ) (n : ℕ) :
    (ls.map (fun x => n*f x)).sum = n*(ls.map f).sum := by induction ls <;> simp_all [Nat.mul_add]
private theorem sum_add {α : Type} (ls : List α) (f g : α → ℕ) :
    (ls.map (fun x => f x+g x)).sum = (ls.map f).sum+(ls.map g).sum := by induction ls <;> simp_all <;> omega
private theorem sum_flat (id : ℕ) (F : List Entry → ℕ) (ds : List (List Entry)) (f : List Entry → List (List Entry)) :
    storage id F (ds.flatMap f)=(ds.map fun x => storage id F (f x)).sum := by
  induction ds with
  | nil => simp [storage]
  | cons x ds ih => simp only [List.flatMap_cons,sum_cat,ih,List.map_cons,List.sum_cons]
private theorem copies_cat (id : ℕ) (db : List (List Entry)) : storage id (fun _ => 1) db=copiesOf id db.flatten := by
  induction db with
  | nil => simp [storage,copiesOf]
  | cons a db ih =>
    simp only [storage,List.map_cons,List.sum_cons,Nat.mul_one] at ih ⊢
    simp [copiesOf,List.countP_append] at *
private theorem storage_le (id : ℕ) (dbs : List (List Entry)) (f g : List Entry → ℕ)
    (le : ∀ s∈dbs,f s≤g s) : storage id f dbs ≤ storage id g dbs :=
  sum_le _ _ _ (fun s hs => Nat.mul_le_mul_left _ (le s hs))
private theorem storage_const (id : ℕ) (dbs : List (List Entry)) (n : ℕ) :
    storage id (fun _ => n) dbs=storage id (fun _ => 1) dbs*n := by
  induction dbs with
  | nil => simp [storage]
  | cons s dbs ih => simp only [storage,List.map_cons,List.sum_cons,Nat.mul_one,Nat.add_mul] at ih ⊢;rw [ih]
private theorem inc_eq (F : ℕ → ℕ) (xs : List Entry) :
    inclusive F xs=prior F xs+F (rank xs.length+2) := Finset.sum_range_succ ..
private theorem storage_inc (id : ℕ) (F : ℕ → ℕ) (dbs : List (List Entry)) :
    storage id (inclusive F) dbs = storage id (prior F) dbs+storage id (fun s => F (rank s.length+2)) dbs := by
  simp only [storage,inc_eq,Nat.mul_add,sum_add]
private theorem shift (F : ℕ → ℕ) (j : ℕ) :
    reserve (fun i => F (i+2)) j + reserve F 2 = reserve F (j+2) := by
  induction j with
  | zero => simp [reserve]
  | succ j ih =>
    change reserve (fun i => F (i+2)) (j+1) + _ = _
    have a : reserve (fun i => F (i+2)) (j+1)=reserve (fun i => F (i+2)) j+F (j+2) := Finset.sum_range_succ ..
    have b : reserve F (j+1+2)=reserve F (j+2)+F (j+2) := Finset.sum_range_succ ..
    omega

private theorem reserve_mono (F : ℕ → ℕ) : Monotone (reserve F) :=
  fun _ _ hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (by simp)

private theorem child_credit (id : ℕ) (F : ℕ → ℕ) (xs : List Entry) (gs : List (List Entry))
    (small : ∀ s∈gs,2*s.length≤xs.length) (pop : storage id (fun _ => 1) gs≤copiesOf id xs) :
    storage id (inclusive F) gs ≤ copiesOf id xs*prior F xs := by
  apply le_trans _ (Nat.mul_le_mul_right _ pop)
  rw [←storage_const]
  unfold storage
  apply sum_le
  intro s hs
  by_cases z : s=[]
  · simp [z,copiesOf]
  · have half := small s hs
    have m := Nat.log_mono_right (show s.length*2 ≤ xs.length by omega) (b:=2)
    rw [Nat.log_mul_base (by decide : 1<2) (List.length_pos_iff.mpr z).ne'] at m
    exact Nat.mul_le_mul_left _ (reserve_mono _ m)

private theorem step_eq (mode : Bool) (lower : List Entry → List (List Entry)) (f : ℕ) (xs : List Entry) :
    let g := familyFor mode (heavy (xs.map Prod.snd)) xs
    layerFor mode lower (f+1) xs =
      [xs]++g.direct++g.lower.flatMap lower++g.child.flatMap (layerFor mode lower f) := by
  cases mode <;> rfl

private theorem full_layer (mode : Bool) (id : ℕ) (lower : List Entry → List (List Entry))
    (F : ℕ → ℕ) (mon : Monotone F) (one : ∀ i,1≤F i)
    (hl : ∀ xs,storage id (fun _ => 1) (lower xs)≤copiesOf id xs*F (rank xs.length))
    (m : ℕ) (xs : List Entry) :
    storage id (fun _ => 1) (layerFor mode lower m xs) ≤
      24*copiesOf id xs*(prior F xs+inclusive F xs) := by
  induction m generalizing xs with
  | zero =>
    have eq : layerFor mode lower 0 xs=[xs] := by cases mode <;> rfl
    have pos : 1 ≤ inclusive F xs := by
      rw [inc_eq];exact (one _).trans (Nat.le_add_left _ _)
    have h := Nat.mul_le_mul_left (copiesOf id xs) pos
    rw [eq];simp only [storage,List.map_cons,List.sum_cons,List.sum_nil,List.map_nil,Nat.add_zero,Nat.mul_one]
    nlinarith
  | succ m ih =>
    let r := heavy (xs.map Prod.snd)
    let g := familyFor mode r xs
    let W := copiesOf id xs
    let low := storage id (fun s => F (rank s.length)) g.lower
    let p := storage id (prior F) g.child
    let i := storage id (inclusive F) g.child
    let d := storage id (fun _ => 1) ([xs]++g.direct)
    obtain ⟨cnt,pay⟩ := amortize_prepared_errata_family mode xs id r F mon one
    change d+low+24*p ≤ 24*W*inclusive F xs at pay
    have charge : i ≤ W*prior F xs := child_credit id F xs g.child (fun s hs => (prepared_errata_light_child_halving mode xs s hs).1) cnt
    have lowerBound : storage id (fun _ => 1) (g.lower.flatMap lower)≤low := by
      rw [sum_flat]
      apply sum_le;intro s _;exact hl s
    have childBound : storage id (fun _ => 1) (g.child.flatMap (layerFor mode lower m)) ≤ 24*(p+i) := by
      rw [sum_flat,Nat.mul_add]
      change _ ≤ 24*(g.child.map _).sum+24*(g.child.map _).sum
      rw [←sum_scale,←sum_scale,←sum_add]
      apply sum_le;intro s _
      exact (ih s).trans_eq (by ring)
    rw [step_eq]
    change storage id _ ((([xs]++g.direct)++g.lower.flatMap lower)++g.child.flatMap _) ≤ _
    rw [sum_cat,sum_cat]
    change d+_+_ ≤ 24*W*(prior F xs+inclusive F xs)
    nlinarith only [lowerBound,childBound,charge,pay]

private theorem bound_pos (k j : ℕ) : 1≤catalogBound k j := by cases k <;> simp [catalogBound]
private theorem bound_mono (k : ℕ) : Monotone (catalogBound k) := by
  intro i j le;cases k with
  | zero => rfl
  | succ k =>
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 48 (reserve_mono (catalogBound k) (show i+3≤j+3 by omega))) 1

private theorem prepared (mode : Bool) (id k m : ℕ) (xs : List Entry) :
    storage id (fun _ => 1) (prepareFor mode k m xs) ≤ copiesOf id xs*catalogBound k (rank xs.length) := by
  induction k generalizing m xs with
  | zero =>
    have eq : prepareFor mode 0 m xs=[xs.mergeSort (fun a b => decide (a.2≤b.2))] := by cases mode <;> rfl
    have cp : copiesOf id (xs.mergeSort (fun a b => decide (a.2≤b.2)))=copiesOf id xs :=
      (List.mergeSort_perm ..).countP_congr (by simp)
    rw [eq];simp [storage,cp,catalogBound]
  | succ k ih =>
    let j := rank xs.length
    let F := catalogBound k
    let G := fun i => F (i+2)
    have eq : prepareFor mode (k+1) m xs=layerFor mode (prepareFor mode k (if mode then m else m+1)) m xs := by cases mode <;> rfl
    rw [eq]
    apply (full_layer mode id _ F (bound_mono _) (bound_pos _) (ih _) ..).trans
    have inc : reserve G (j+1) ≤ reserve F (j+3) := by have a := shift F (j+1); change reserve G (j+1) + reserve F 2 = reserve F (j+3) at a; omega
    have prev := reserve_mono G (show j≤j+1 by omega)
    change 24*copiesOf id xs*(reserve G j+reserve G (j+1)) ≤ copiesOf id xs*(1+48*reserve F (j+3))
    rw [Nat.mul_right_comm 24]
    calc
      _ = copiesOf id xs*(24*(reserve G j+reserve G (j+1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem positions_count (id off : ℕ) (xs : List Entry) : (positions id off xs).length=copiesOf id xs := by
  induction xs generalizing off with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.1=id <;> simp [positions,copiesOf,List.countP_cons,h,ih]

theorem solution (substitutions : Bool) (k m id : ℕ) (xs : List Entry) (L : ℕ)
    (hk : k≤L) (hL : rank xs.length≤L) :
    let coordsFor := if substitutions then coordsH else coords
    (coordsFor k m xs id).length=storage id (fun _ => 1) (prepareFor substitutions k m xs) ∧
    (coordsFor k m xs id).length * k.factorial ≤ copiesOf id xs * (196^k*L^k) := by
  let c := if substitutions then coordsH else coords
  have eq : (c k m xs id).length=storage id (fun _ => 1) (prepareFor substitutions k m xs) := by
    rw [copies_cat]
    cases substitutions <;> exact positions_count ..
  have ranked : RankedWork catalogBound 48 2 1 0 := by
    constructor
    · intro j;simp [catalogBound]
    · intro l j;simp [catalogBound,reserve]
  have fac := (factorial_errata_rank_recurrence _ _ _ _ _ ranked k (rank xs.length)).2 L hk hL
  change _∧(c k m xs id).length*k.factorial ≤ _
  refine ⟨eq,?_⟩
  rw [eq]
  calc
    _ ≤ (copiesOf id xs*catalogBound k (rank xs.length))*k.factorial :=
      Nat.mul_le_mul_right _ (prepared ..)
    _ = _ := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using fac)
