-- Prove2me | Definitions.hex_a5.hex_85.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_C
-- name    : SubsetSumPartialMatch_SubsetSum_C32Lib_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:05:56.224531+00:00
-- url     : https://prove2.me/theorems/a585abca-8e18-456e-87a1-86bc9ab0c05a
-- title:
--   C32 library C: product of edge rows, output appending, positions from the stack, Gosper enumeration
-- statement:
--   Supporting library for Corollary 3.2 (uniform edge listing). It contains RAM blocks, each with a cost-annotated specification: the cartesian product of $d$ edge rows read from constant tables; the appending of (name, coefficient) pairs to the output array; the computation of block codes from the positions found by the stack; and the enumeration of the $N$-bit masks with $d$ ones by Gosper's hack.
-- source:
--   Subset Sum via Partial Match, Corollary 3.2 and its proof, pp. 17-18 (balanced construction of Theorem 3.1)

import Mathlib
import Definitions.hex_84.hex_4b.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_B


/-!
# C32 part H: the product expansion step
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

/-- Arrays `jN`, `jC` hold the pairs of `l`. -/
def ArrRep (m : Mem) (jN jC : ℕ) (l : List (ℤ × ℤ)) : Prop :=
  ∀ w < l.length, m (ad jN w) = (l.getD w (0, 0)).1 ∧ m (ad jC w) = (l.getD w (0, 0)).2

/-- The table row at base `rb`: arrays 3 (names) and 4 (coefficients). -/
def RowRep (m : Mem) (rb : ℕ) (row : List (ℕ × ℤ)) : Prop :=
  ∀ v < row.length, m (ad 3 (rb + v)) = ((row.getD v (0, 0)).1 : ℤ) ∧
    m (ad 4 (rb + v)) = (row.getD v (0, 0)).2

theorem getD_snoc2 {α : Type} (l : List α) (a d : α) (w : ℕ) (hw : w ≤ l.length) :
    (l ++ [a]).getD w d = if w < l.length then l.getD w d else a := by
  split_ifs with h
  · exact List.getD_append l [a] d w h
  · have : w = l.length := by omega
    subst this; simp

theorem ArrRep.snoc {m m' : Mem} {jN jC : ℕ} {l : List (ℤ × ℤ)} (h : ArrRep m jN jC l)
    (hk : ∀ w < l.length, m' (ad jN w) = m (ad jN w) ∧ m' (ad jC w) = m (ad jC w)) (a : ℤ × ℤ)
    (h1 : m' (ad jN l.length) = a.1) (h2 : m' (ad jC l.length) = a.2) :
    ArrRep m' jN jC (l ++ [a]) := by
  intro w hw
  simp only [List.length_append, List.length_singleton] at hw
  rw [getD_snoc2 _ _ _ _ (by omega)]
  split_ifs with hw'
  · rw [(hk w hw').1, (hk w hw').2]; exact h w hw'
  · have : w = l.length := by omega
    subst this; exact ⟨h1, h2⟩

theorem ArrRep.fr {m m' : Mem} {jN jC : ℕ} {l : List (ℤ × ℤ)} (h : ArrRep m jN jC l)
    {rs js : List ℕ} (hF : Fr rs js m m') (hrs : ∀ r ∈ rs, r < 64) (hjN : jN < 16) (hjC : jC < 16)
    (hjs : ∀ j ∈ js, j < 16 ∧ j ≠ jN ∧ j ≠ jC) : ArrRep m' jN jC l := by
  intro w hw
  rw [hF.arr hjN (fun j hj => ⟨(hjs j hj).1, (hjs j hj).2.1⟩) w hrs,
    hF.arr hjC (fun j hj => ⟨(hjs j hj).1, (hjs j hj).2.2⟩) w hrs]
  exact h w hw

/-- The pairs contributed by one entry `p`. -/
def gx (Mb : ℕ) (row : List (ℕ × ℤ)) (p : ℤ × ℤ) : List (ℤ × ℤ) :=
  row.map fun q => (p.1 + (q.1 : ℤ) * (Mb : ℤ), p.2 * q.2)

def innerBody : Block :=
  I (.add 48 37 47) ;; Block.straight (rd 49 3 48) ;; Block.straight (rd 50 4 48) ;;
    I (.mul 51 49 41) ;; I (.add 51 51 44) ;; I (.mul 52 45 50) ;; Block.straight (wr 8 40 51) ;;
    Block.straight (wr 9 40 52) ;; I (.add 40 40 9) ;; I (.add 47 47 9)

def innerRegs : List ℕ := [40, 46, 47, 48, 49, 50, 51, 52, 62, 63]

def innerT : ℕ := 1 + (5 + (5 + (1 + (1 + (1 + (5 + (5 + (1 + 1))))))))

theorem getD_mem {α : Type} {l : List α} {w : ℕ} {d : α} (h : w < l.length) : l.getD w d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem rq_inner {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (p : ℤ × ℤ) (row : List (ℕ × ℤ)) (Mb rb : ℕ) (Pre : List (ℤ × ℤ))
    (hb : 16 * (Pre.length + row.length + rb) + 300 ≤ Γ)
    (hq : ∀ q ∈ row, ((q.1 : ℤ) * Mb).natAbs ≤ Γ ∧ (p.1 + (q.1 : ℤ) * Mb).natAbs ≤ Γ ∧
      (p.2 * q.2).natAbs ≤ Γ)
    (m : Mem) (h37 : m 37 = rb) (h41 : m 41 = Mb) (h44 : m 44 = p.1) (h45 : m 45 = p.2)
    (h40 : m 40 = Pre.length) (h9 : m 9 = 1) (h46 : m 46 = row.length) (h47 : m 47 = 0)
    (hR : RowRep m rb row) (hA : ArrRep m 8 9 Pre) :
    RQ W (forLoop 46 9 innerBody) m (fun m' => m' 40 = (Pre ++ gx Mb row p).length ∧
      ArrRep m' 8 9 (Pre ++ gx Mb row p) ∧ Fr innerRegs [8, 9] m m' ∧ m' 9 = 1)
      (row.length * (innerT + 3) + 1) := by
  let Inv : ℕ → Mem → Prop := fun v m' => m' 40 = ((Pre.length + v : ℕ) : ℤ) ∧ m' 47 = (v : ℤ) ∧
    ArrRep m' 8 9 (Pre ++ (gx Mb row p).take v) ∧ Fr innerRegs [8, 9] m m'
  have hfr : ∀ {m' : Mem} {r : ℕ}, Fr innerRegs [8, 9] m m' → r < 64 → r ∉ innerRegs → m' r = m r :=
    fun h hr hn => fr_reg' h hr hn
  refine (RQ.for (T := innerT) (by norm_num) (by norm_num) (by norm_num) row.length
    (hwl _ (by simp; omega)) Inv ?_ ?_ ⟨by rw [h40]; simp, by rw [h47]; simp, by simpa using hA,
      Fr.refl _ _ _⟩ h46 h9).mono (fun m' ⟨⟨i40, _, iA, iF⟩, _, i9⟩ => ⟨?_, ?_, iF, i9⟩) le_rfl
  · intro v m' x ⟨a, b, c, d⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num), a], by rw [Function.update_of_ne (by norm_num), b],
      c.fr (Fr.upd_reg (rs := [46]) (js := []) (by simp) x) (by simp) (by norm_num) (by norm_num) (by simp),
      d.trans (Fr.upd_reg (by simp [innerRegs]) x)⟩
  · intro v hv m' ⟨i40, i47, iA, iF⟩ i46 i9
    have j37 : m' 37 = rb := by rw [hfr iF (by norm_num) (by simp [innerRegs]), h37]
    have j41 : m' 41 = Mb := by rw [hfr iF (by norm_num) (by simp [innerRegs]), h41]
    have j44 : m' 44 = p.1 := by rw [hfr iF (by norm_num) (by simp [innerRegs]), h44]
    have j45 : m' 45 = p.2 := by rw [hfr iF (by norm_num) (by simp [innerRegs]), h45]
    have hqv := hq _ (getD_mem (d := (0, 0)) hv)
    set q := row.getD v (0, 0) with hqd
    have jR : m' (ad 3 (rb + v)) = (q.1 : ℤ) ∧ m' (ad 4 (rb + v)) = q.2 := by
      rw [fr_arr' iF (by norm_num) (by simp) (by simp) (by simp [innerRegs]),
        fr_arr' iF (by norm_num) (by simp) (by simp) (by simp [innerRegs])]
      exact hR v hv
    refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n1 ⟨f1, p1⟩ => ?_
    · rw [j37, i47]; omega
    have f1' : n1 48 = ((rb + v : ℕ) : ℤ) := by rw [f1, j37, i47]; push_cast; ring
    refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 f1' (hwl _ ?_))
      fun n2 ⟨f2, p2⟩ => ?_
    · unfold ad; simp; omega
    have f2' : n2 49 = (q.1 : ℤ) := by rw [f2, p1 _ (ad_ne_reg (by norm_num)), jR.1]
    have g48 : n2 48 = ((rb + v : ℕ) : ℤ) := by rw [p2 48 (by norm_num) (by norm_num) (by norm_num), f1']
    refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 g48 (hwl _ ?_))
      fun n3 ⟨f3, p3⟩ => ?_
    · unfold ad; simp; omega
    have f3' : n3 50 = q.2 := by
      rw [f3, p2 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
        p1 _ (ad_ne_reg (by norm_num)), jR.2]
    have g49 : n3 49 = (q.1 : ℤ) := by rw [p3 49 (by norm_num) (by norm_num) (by norm_num), f2']
    have g41 : n3 41 = Mb := by
      rw [p3 41 (by norm_num) (by norm_num) (by norm_num), p2 41 (by norm_num) (by norm_num) (by norm_num),
        p1 41 (by norm_num), j41]
    refine RQ.seq (rq_mul (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n4 ⟨f4, p4⟩ => ?_
    · rw [g49, g41]; exact hqv.1
    have g44 : n4 44 = p.1 := by
      rw [p4 44 (by norm_num), p3 44 (by norm_num) (by norm_num) (by norm_num),
        p2 44 (by norm_num) (by norm_num) (by norm_num), p1 44 (by norm_num), j44]
    refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n5 ⟨f5, p5⟩ => ?_
    · rw [f4, g49, g41, g44, add_comm]; exact hqv.2.1
    have f5' : n5 51 = p.1 + (q.1 : ℤ) * Mb := by rw [f5, f4, g49, g41, g44]; ring
    have g45 : n5 45 = p.2 := by
      rw [p5 45 (by norm_num), p4 45 (by norm_num), p3 45 (by norm_num) (by norm_num) (by norm_num),
        p2 45 (by norm_num) (by norm_num) (by norm_num), p1 45 (by norm_num), j45]
    have g50 : n5 50 = q.2 := by rw [p5 50 (by norm_num), p4 50 (by norm_num), f3']
    refine RQ.seq (rq_mul (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n6 ⟨f6, p6⟩ => ?_
    · rw [g45, g50]; exact hqv.2.2
    have f6' : n6 52 = p.2 * q.2 := by rw [f6, g45, g50]
    have g40 : n6 40 = ((Pre.length + v : ℕ) : ℤ) := by
      rw [p6 40 (by norm_num), p5 40 (by norm_num), p4 40 (by norm_num),
        p3 40 (by norm_num) (by norm_num) (by norm_num), p2 40 (by norm_num) (by norm_num) (by norm_num),
        p1 40 (by norm_num), i40]
    have hlen : (Pre ++ (gx Mb row p).take v).length = Pre.length + v := by
      simp [gx]; omega
    refine RQ.seq (rq_wr (by norm_num) (by norm_num) (by norm_num) hW8 g40 (hwl _ ?_))
      fun n7 ⟨f7, p7⟩ => ?_
    · unfold ad; simp; omega
    have g40' : n7 40 = ((Pre.length + v : ℕ) : ℤ) := by
      rw [p7 40 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), g40]
    refine RQ.seq (rq_wr (by norm_num) (by norm_num) (by norm_num) hW8 g40' (hwl _ ?_))
      fun n8 ⟨f8, p8⟩ => ?_
    · unfold ad; simp; omega
    have g9 : n8 9 = 1 := by
      rw [p8 9 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
        p7 9 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), p6 9 (by norm_num),
        p5 9 (by norm_num), p4 9 (by norm_num), p3 9 (by norm_num) (by norm_num) (by norm_num),
        p2 9 (by norm_num) (by norm_num) (by norm_num), p1 9 (by norm_num), i9]
    refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n9 ⟨f9, p9⟩ => ?_
    · rw [p8 40 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), g40', g9]; omega
    have g47 : n9 47 = v := by
      rw [p9 47 (by norm_num), p8 47 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
        p7 47 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), p6 47 (by norm_num),
        p5 47 (by norm_num), p4 47 (by norm_num), p3 47 (by norm_num) (by norm_num) (by norm_num),
        p2 47 (by norm_num) (by norm_num) (by norm_num), p1 47 (by norm_num), i47]
    have g9' : n9 9 = 1 := by rw [p9 9 (by norm_num), g9]
    refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_))
      (fun n10 ⟨f10, p10⟩ => ?_) le_rfl
    · rw [g47, g9']; omega
    have hF : Fr innerRegs [8, 9] m' n10 :=
      ((((((((((only1_fr (by simp [innerRegs]) p1).trans
        (only3_fr_reg (by simp [innerRegs]) (by simp [innerRegs]) (by simp [innerRegs]) p2)).trans
        (only3_fr_reg (by simp [innerRegs]) (by simp [innerRegs]) (by simp [innerRegs]) p3)).trans
        (only1_fr (by simp [innerRegs]) p4)).trans (only1_fr (by simp [innerRegs]) p5)).trans
        (only1_fr (by simp [innerRegs]) p6)).trans
        (only3_fr_arr (by simp) (by simp [innerRegs]) (by simp [innerRegs]) p7)).trans
        (only3_fr_arr (by simp) (by simp [innerRegs]) (by simp [innerRegs]) p8)).trans
        (only1_fr (by simp [innerRegs]) p9)).trans (only1_fr (by simp [innerRegs]) p10))
    have htake : (gx Mb row p).take (v + 1) = (gx Mb row p).take v ++ [(p.1 + (q.1 : ℤ) * Mb, p.2 * q.2)] := by
      have hv' : v < (gx Mb row p).length := by simp [gx]; exact hv
      rw [List.take_add_one, List.getElem?_eq_getElem hv']
      simp [gx, hqd, List.getElem?_eq_getElem hv]
    refine ⟨⟨?_, ?_, ?_, iF.trans hF⟩, ?_, ?_⟩
    · rw [p10 40 (by norm_num), f9, p8 40 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), g40', g9]
      push_cast; ring
    · rw [f10, g47, g9']; push_cast; ring
    · have hF6 : Fr innerRegs [] m' n6 :=
        (((((only1_fr (by simp [innerRegs]) p1).trans
          (only3_fr_reg (by simp [innerRegs]) (by simp [innerRegs]) (by simp [innerRegs]) p2)).trans
          (only3_fr_reg (by simp [innerRegs]) (by simp [innerRegs]) (by simp [innerRegs]) p3)).trans
          (only1_fr (by simp [innerRegs]) p4)).trans (only1_fr (by simp [innerRegs]) p5)).trans
          (only1_fr (by simp [innerRegs]) p6)
      have k10 : ∀ a, 64 ≤ a → n10 a = n8 a := fun a ha => by rw [p10 a (by omega), p9 a (by omega)]
      have k8 : ∀ a, 64 ≤ a → a ≠ ad 8 (Pre.length + v) → a ≠ ad 9 (Pre.length + v) → n8 a = n6 a :=
        fun a ha h1 h2 => by rw [p8 a h2 (by omega) (by omega), p7 a h1 (by omega) (by omega)]
      have k6 : ∀ a, 64 ≤ a → n6 a = m' a := fun a ha =>
        hF6 a (fun h => by simp [innerRegs] at h; omega) (by simp)
      rw [htake, ← List.append_assoc]
      refine iA.snoc (fun w hw => ?_) _ ?_ ?_
      · rw [hlen] at hw
        rw [k10 _ (ad_ge _ _), k10 _ (ad_ge _ _), k8 _ (ad_ge _ _), k8 _ (ad_ge _ _), k6 _ (ad_ge _ _),
          k6 _ (ad_ge _ _)]
        · exact ⟨rfl, rfl⟩
        all_goals exact ad_ne_ad (by norm_num) (by norm_num) (by omega)
      · rw [hlen, k10 _ (ad_ge _ _), p8 _ (ad_ne_ad (by norm_num) (by norm_num) (by omega))
          (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)), f7, p6 51 (by norm_num), f5']
      · rw [hlen, k10 _ (ad_ge _ _), f8, p7 52 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), f6']
    · rw [p10 46 (by norm_num), p9 46 (by norm_num), p8 46 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
        p7 46 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), p6 46 (by norm_num), p5 46 (by norm_num),
        p4 46 (by norm_num), p3 46 (by norm_num) (by norm_num) (by norm_num),
        p2 46 (by norm_num) (by norm_num) (by norm_num), p1 46 (by norm_num)]
    · rw [p10 9 (by norm_num), g9']
  · rw [i40]; simp [gx]
  · have : (gx Mb row p).take row.length = gx Mb row p := List.take_of_length_le (by simp [gx])
    rw [this] at iA; exact iA

end SubsetSumPartialMatch.SubsetSum.C32

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

def outerBody : Block :=
  Block.straight (rd 44 6 43) ;; Block.straight (rd 45 7 43) ;; I (.const 47 0) ;; I (.const 46 0) ;;
    I (.add 46 46 38) ;; forLoop 46 9 innerBody ;; I (.add 43 43 9)

def outerRegs : List ℕ := [40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 62, 63]

def outerT (D : ℕ) : ℕ := 5 + (5 + (1 + (1 + (1 + ((D * (innerT + 3) + 1) + 1)))))

theorem flatMap_take_succ {α β : Type} (l : List α) (f : α → List β) (u : ℕ) (hu : u < l.length) :
    (l.take (u + 1)).flatMap f = (l.take u).flatMap f ++ f l[u] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hu, List.flatMap_append]; simp

theorem rq_outer {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (l : List (ℤ × ℤ)) (row : List (ℕ × ℤ)) (Mb rb D : ℕ) (hD : row.length ≤ D)
    (hb : 16 * ((l.flatMap (gx Mb row)).length + l.length + row.length + rb) + 300 ≤ Γ)
    (hq : ∀ p ∈ l, ∀ q ∈ row, ((q.1 : ℤ) * Mb).natAbs ≤ Γ ∧ (p.1 + (q.1 : ℤ) * Mb).natAbs ≤ Γ ∧
      (p.2 * q.2).natAbs ≤ Γ)
    (m : Mem) (h37 : m 37 = rb) (h38 : m 38 = row.length) (h41 : m 41 = Mb) (h40 : m 40 = 0)
    (h43 : m 43 = 0) (h9 : m 9 = 1) (h42 : m 42 = l.length)
    (hR : RowRep m rb row) (hA : ArrRep m 6 7 l) :
    RQ W (forLoop 42 9 outerBody) m (fun m' => m' 40 = (l.flatMap (gx Mb row)).length ∧
      ArrRep m' 8 9 (l.flatMap (gx Mb row)) ∧ Fr outerRegs [8, 9] m m' ∧ m' 9 = 1)
      (l.length * (outerT D + 3) + 1) := by
  set g := gx Mb row with hg
  let Inv : ℕ → Mem → Prop := fun u m' => m' 43 = (u : ℤ) ∧
    m' 40 = (((l.take u).flatMap g).length : ℤ) ∧ ArrRep m' 8 9 ((l.take u).flatMap g) ∧
    Fr outerRegs [8, 9] m m'
  have hfr : ∀ {m' : Mem} {r : ℕ}, Fr outerRegs [8, 9] m m' → r < 64 → r ∉ outerRegs → m' r = m r :=
    fun h hr hn => fr_reg' h hr hn
  have hlenle : ∀ u, ((l.take u).flatMap g).length ≤ (l.flatMap g).length := by
    intro u
    conv_rhs => rw [← List.take_append_drop u l]
    rw [List.flatMap_append, List.length_append]; omega
  refine (RQ.for (T := outerT D) (by norm_num) (by norm_num) (by norm_num) l.length
    (hwl _ (by simp; omega)) Inv ?_ ?_ ⟨by rw [h43]; simp, by rw [h40]; simp,
      by intro w hw; simp at hw, Fr.refl _ _ _⟩ h42 h9).mono
    (fun m' ⟨⟨_, i40, iA, iF⟩, _, i9⟩ => ⟨by rw [i40, List.take_of_length_le le_rfl],
      by rw [List.take_of_length_le le_rfl] at iA; exact iA, iF, i9⟩) le_rfl
  · intro u m' x ⟨a, b, c, d⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num), a], by rw [Function.update_of_ne (by norm_num), b],
      c.fr (Fr.upd_reg (rs := [42]) (js := []) (by simp) x) (by simp) (by norm_num) (by norm_num) (by simp),
      d.trans (Fr.upd_reg (by simp [outerRegs]) x)⟩
  · intro u hu m' ⟨i43, i40, iA, iF⟩ i42 i9
    have hA' := hA u hu
    set p := l.getD u (0, 0) with hpd
    have hp : p ∈ l := getD_mem hu
    have j6 : m' (ad 6 u) = p.1 := by rw [fr_arr' iF (by norm_num) (by simp) (by simp) (by simp [outerRegs])]; exact hA'.1
    have j7 : m' (ad 7 u) = p.2 := by rw [fr_arr' iF (by norm_num) (by simp) (by simp) (by simp [outerRegs])]; exact hA'.2
    have hPu := hlenle u
    have hlu : ((l.take (u + 1)).flatMap g).length ≤ (l.flatMap g).length := hlenle (u + 1)
    rw [flatMap_take_succ l g u hu] at hlu
    simp only [List.length_append] at hlu
    refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 i43 (hwl _ ?_)) fun n1 ⟨f1, p1⟩ => ?_
    · unfold ad; simp; omega
    have g43 : n1 43 = u := by rw [p1 43 (by norm_num) (by norm_num) (by norm_num), i43]
    refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 g43 (hwl _ ?_)) fun n2 ⟨f2, p2⟩ => ?_
    · unfold ad; simp; omega
    refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun n3 ⟨f3, p3⟩ => ?_
    refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun n4 ⟨f4, p4⟩ => ?_
    have hF4 : Fr outerRegs [] m' n4 :=
      (((only3_fr_reg (by simp [outerRegs]) (by simp [outerRegs]) (by simp [outerRegs]) p1).trans
        (only3_fr_reg (by simp [outerRegs]) (by simp [outerRegs]) (by simp [outerRegs]) p2)).trans
        (only1_fr (by simp [outerRegs]) p3)).trans (only1_fr (by simp [outerRegs]) p4)
    have g38 : n4 38 = row.length := by
      rw [fr_reg' hF4 (by norm_num) (by simp [outerRegs]), hfr iF (by norm_num) (by simp [outerRegs]), h38]
    refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n5 ⟨f5, p5⟩ => ?_
    · rw [f4, g38]; simp; omega
    have hF5 : Fr outerRegs [] m' n5 := hF4.trans (only1_fr (by simp [outerRegs]) p5)
    have fr5 : ∀ r, r < 64 → r ∉ outerRegs → n5 r = m r := fun r hr hn => by
      rw [fr_reg' hF5 hr hn, hfr iF hr hn]
    have g44 : n5 44 = p.1 := by
      rw [p5 44 (by norm_num), p4 44 (by norm_num), p3 44 (by norm_num),
        p2 44 (by norm_num) (by norm_num) (by norm_num), f1, j6]
    have g45 : n5 45 = p.2 := by
      rw [p5 45 (by norm_num), p4 45 (by norm_num), p3 45 (by norm_num), f2,
        p1 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)), j7]
    have g40 : n5 40 = (((l.take u).flatMap g).length : ℤ) := by
      rw [p5 40 (by norm_num), p4 40 (by norm_num), p3 40 (by norm_num),
        p2 40 (by norm_num) (by norm_num) (by norm_num), p1 40 (by norm_num) (by norm_num) (by norm_num), i40]
    have k5 : ∀ a, 64 ≤ a → n5 a = m' a := fun a ha =>
      hF5 a (fun h => by simp [outerRegs] at h; omega) (by simp)
    have hR5 : RowRep n5 rb row := fun v hv => by
      rw [k5 _ (ad_ge _ _), k5 _ (ad_ge _ _), fr_arr' iF (by norm_num) (by simp) (by simp) (by simp [outerRegs]),
        fr_arr' iF (by norm_num) (by simp) (by simp) (by simp [outerRegs])]
      exact hR v hv
    have hA5 : ArrRep n5 8 9 ((l.take u).flatMap g) := fun w hw => by
      rw [k5 _ (ad_ge _ _), k5 _ (ad_ge _ _)]; exact iA w hw
    have g37 : n5 37 = rb := by rw [fr5 37 (by norm_num) (by simp [outerRegs]), h37]
    have g41 : n5 41 = Mb := by rw [fr5 41 (by norm_num) (by simp [outerRegs]), h41]
    have g9 : n5 9 = 1 := by rw [fr5 9 (by norm_num) (by simp [outerRegs]), h9]
    refine RQ.seq (rq_inner hW8 hwl p row Mb rb ((l.take u).flatMap g) (by omega) (hq p hp) n5
      g37 g41 g44 g45 g40 g9 (by rw [f5, f4, g38]; simp)
      (by rw [p5 47 (by norm_num), p4 47 (by norm_num), f3]) hR5 hA5 |>.mono (fun _ h => h)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hD) 1)) fun n6 ⟨f6, hA6, hF6, g9'⟩ => ?_
    refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_))
      (fun n7 ⟨f7, p7⟩ => ?_) le_rfl
    · rw [fr_reg' hF6 (by norm_num) (by simp [innerRegs]), g9', p5 43 (by norm_num), p4 43 (by norm_num),
        p3 43 (by norm_num), p2 43 (by norm_num) (by norm_num) (by norm_num), g43]; omega
    have hF : Fr outerRegs [8, 9] m' n7 :=
      ((hF5.mono (by simp) (by simp)).trans (hF6.mono (by simp [innerRegs, outerRegs]) (by simp))).trans
        (only1_fr (by simp [outerRegs]) p7)
    have hpu : l[u] = p := by rw [hpd, List.getD_eq_getElem _ _ hu]
    refine ⟨⟨?_, ?_, ?_, iF.trans hF⟩, ?_, ?_⟩
    · rw [f7, fr_reg' hF6 (by norm_num) (by simp [innerRegs]), g9', p5 43 (by norm_num), p4 43 (by norm_num),
        p3 43 (by norm_num), p2 43 (by norm_num) (by norm_num) (by norm_num), g43]; push_cast; ring
    · rw [p7 40 (by norm_num), f6, flatMap_take_succ l g u hu, hpu]
    · rw [flatMap_take_succ l g u hu, hpu]
      intro w hw
      rw [p7 _ (ad_ne_reg (by norm_num)), p7 _ (ad_ne_reg (by norm_num))]
      exact hA6 w hw
    · rw [p7 42 (by norm_num), fr_reg' hF6 (by norm_num) (by simp [innerRegs]), p5 42 (by norm_num),
        p4 42 (by norm_num), p3 42 (by norm_num), p2 42 (by norm_num) (by norm_num) (by norm_num),
        p1 42 (by norm_num) (by norm_num) (by norm_num)]
    · rw [p7 9 (by norm_num), g9']

end SubsetSumPartialMatch.SubsetSum.C32

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

def copyBack : Block :=
  I (.const 55 0) ;; I (.const 54 0) ;; I (.add 54 54 40) ;;
    forLoop 54 9 (Block.straight (rd 56 8 55) ;; Block.straight (wr 6 55 56) ;;
      Block.straight (rd 57 9 55) ;; Block.straight (wr 7 55 57) ;; I (.add 55 55 9))

def cbRegs : List ℕ := [54, 55, 56, 57, 62, 63]

def cbCost (L : ℕ) : ℕ := 1 + (1 + (1 + (L * ((5 + (5 + (5 + (5 + 1)))) + 3) + 1)))

theorem rq_copyBack {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (l : List (ℤ × ℤ)) (hb : 16 * l.length + 300 ≤ Γ) (m : Mem) (h40 : m 40 = l.length)
    (h9 : m 9 = 1) (hA : ArrRep m 8 9 l) :
    RQ W copyBack m (fun m' => ArrRep m' 6 7 l ∧ Fr cbRegs [6, 7] m m' ∧ m' 9 = 1) (cbCost l.length) := by
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m1 ⟨e1, o1⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m2 ⟨e2, o2⟩ => ?_
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m3 ⟨e3, o3⟩ => ?_
  · rw [e2, o2 40 (by norm_num), o1 40 (by norm_num), h40]; simp; omega
  have hF3 : Fr cbRegs [6, 7] m m3 := ((only1_fr (by simp [cbRegs]) o1).trans
    (only1_fr (by simp [cbRegs]) o2)).trans (only1_fr (by simp [cbRegs]) o3)
  let Inv : ℕ → Mem → Prop := fun j m' => m' 55 = (j : ℤ) ∧ ArrRep m' 6 7 (l.take j) ∧
    Fr cbRegs [6, 7] m m'
  refine (RQ.for (T := 5 + (5 + (5 + (5 + 1)))) (by norm_num) (by norm_num) (by norm_num) l.length
    (hwl _ (by simp; omega)) Inv ?_ ?_ ⟨by rw [o3 55 (by norm_num), o2 55 (by norm_num), e1]; simp,
      by intro w hw; simp at hw, hF3⟩ (by rw [e3, e2, o2 40 (by norm_num), o1 40 (by norm_num), h40]; simp)
      (by rw [fr_reg' hF3 (by norm_num) (by simp [cbRegs]), h9])).mono
    (fun m' ⟨⟨_, iA, iF⟩, _, i9⟩ => ⟨by rw [List.take_of_length_le le_rfl] at iA; exact iA, iF, i9⟩) le_rfl
  · intro j m' x ⟨a, b, c⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num), a],
      b.fr (Fr.upd_reg (rs := [54]) (js := []) (by simp) x) (by simp) (by norm_num) (by norm_num) (by simp),
      c.trans (Fr.upd_reg (by simp [cbRegs]) x)⟩
  · intro j hj m' ⟨i55, iA, iF⟩ i54 i9
    have hA' : m' (ad 8 j) = (l.getD j (0, 0)).1 ∧ m' (ad 9 j) = (l.getD j (0, 0)).2 := by
      rw [fr_arr' iF (by norm_num) (by simp) (by simp) (by simp [cbRegs]),
        fr_arr' iF (by norm_num) (by simp) (by simp) (by simp [cbRegs])]
      exact hA j hj
    refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 i55 (hwl _ ?_)) fun n1 ⟨f1, p1⟩ => ?_
    · unfold ad; simp; omega
    have g55 : n1 55 = j := by rw [p1 55 (by norm_num) (by norm_num) (by norm_num), i55]
    refine RQ.seq (rq_wr (by norm_num) (by norm_num) (by norm_num) hW8 g55 (hwl _ ?_)) fun n2 ⟨f2, p2⟩ => ?_
    · unfold ad; simp; omega
    have g55' : n2 55 = j := by rw [p2 55 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), g55]
    refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 g55' (hwl _ ?_)) fun n3 ⟨f3, p3⟩ => ?_
    · unfold ad; simp; omega
    have g55'' : n3 55 = j := by rw [p3 55 (by norm_num) (by norm_num) (by norm_num), g55']
    refine RQ.seq (rq_wr (by norm_num) (by norm_num) (by norm_num) hW8 g55'' (hwl _ ?_)) fun n4 ⟨f4, p4⟩ => ?_
    · unfold ad; simp; omega
    have g9 : n4 9 = 1 := by
      rw [p4 9 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), p3 9 (by norm_num) (by norm_num) (by norm_num),
        p2 9 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), p1 9 (by norm_num) (by norm_num) (by norm_num), i9]
    have g55''' : n4 55 = j := by rw [p4 55 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), g55'']
    refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) (fun n5 ⟨f5, p5⟩ => ?_) le_rfl
    · rw [g55''', g9]; omega
    have hF : Fr cbRegs [6, 7] m' n5 :=
      ((((only3_fr_reg (by simp [cbRegs]) (by simp [cbRegs]) (by simp [cbRegs]) p1).trans
        (only3_fr_arr (by simp) (by simp [cbRegs]) (by simp [cbRegs]) p2)).trans
        (only3_fr_reg (by simp [cbRegs]) (by simp [cbRegs]) (by simp [cbRegs]) p3)).trans
        (only3_fr_arr (by simp) (by simp [cbRegs]) (by simp [cbRegs]) p4)).trans
        (only1_fr (by simp [cbRegs]) p5)
    have hlen : (l.take j).length = j := by simp; omega
    have k5 : ∀ a, 64 ≤ a → n5 a = n4 a := fun a ha => p5 a (by omega)
    refine ⟨⟨?_, ?_, iF.trans hF⟩, ?_, ?_⟩
    · rw [f5, g55''', g9]; push_cast; ring
    · rw [List.take_add_one, List.getElem?_eq_getElem hj]
      simp only [Option.toList_some]
      refine iA.snoc (fun w hw => ?_) _ ?_ ?_
      · rw [hlen] at hw
        rw [k5 _ (ad_ge _ _), k5 _ (ad_ge _ _),
          p4 _ (ad_ne_ad (by norm_num) (by norm_num) (by omega)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
          p4 _ (ad_ne_ad (by norm_num) (by norm_num) (by omega)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
          p3 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
          p3 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
          p2 _ (ad_ne_ad (by norm_num) (by norm_num) (by omega)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
          p2 _ (ad_ne_ad (by norm_num) (by norm_num) (by omega)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
          p1 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
          p1 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num))]
        exact ⟨rfl, rfl⟩
      · have hg : l.getD j (0, 0) = l[j] := List.getD_eq_getElem _ _ hj
        rw [hlen, k5 _ (ad_ge _ _), p4 _ (ad_ne_ad (by norm_num) (by norm_num) (by omega))
          (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
          p3 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)), f2, f1, hA'.1, hg]
      · have hg : l.getD j (0, 0) = l[j] := List.getD_eq_getElem _ _ hj
        rw [hlen, k5 _ (ad_ge _ _), f4, f3, p2 _ (ad_ne_ad (by norm_num) (by norm_num) (by omega))
          (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
          p1 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)), hA'.2, hg]
    · rw [p5 54 (by norm_num), p4 54 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
        p3 54 (by norm_num) (by norm_num) (by norm_num), p2 54 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
        p1 54 (by norm_num) (by norm_num) (by norm_num)]
    · rw [p5 9 (by norm_num), g9]

def expB : Block :=
  I (.mul 37 32 15) ;; Block.straight (rd 38 5 32) ;; I (.const 40 0) ;; I (.const 43 0) ;;
    I (.const 42 0) ;; I (.add 42 42 39) ;; forLoop 42 9 outerBody ;; copyBack ;; I (.const 39 0) ;;
    I (.add 39 39 40) ;; I (.mul 41 41 15)

def expRegs : List ℕ :=
  [37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 62, 63]

def expCost (D L L' : ℕ) : ℕ :=
  1 + (5 + (1 + (1 + (1 + (1 + ((L * (outerT D + 3) + 1) + (cbCost L' + (1 + (1 + 1)))))))))

theorem rq_expB {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (l : List (ℤ × ℤ)) (row : List (ℕ × ℤ)) (Mb B code D : ℕ) (hD : row.length ≤ D) (hB : 1 ≤ B)
    (hb : 16 * ((l.flatMap (gx Mb row)).length + l.length + row.length + code * B) + 300 ≤ Γ)
    (hMB : Mb * B ≤ Γ)
    (hq : ∀ p ∈ l, ∀ q ∈ row, ((q.1 : ℤ) * Mb).natAbs ≤ Γ ∧ (p.1 + (q.1 : ℤ) * Mb).natAbs ≤ Γ ∧
      (p.2 * q.2).natAbs ≤ Γ)
    (m : Mem) (h32 : m 32 = code) (h15 : m 15 = B) (h39 : m 39 = l.length) (h41 : m 41 = Mb)
    (h9 : m 9 = 1) (hTN : m (ad 5 code) = row.length) (hR : RowRep m (code * B) row)
    (hA : ArrRep m 6 7 l) :
    RQ W expB m (fun m' => m' 39 = (l.flatMap (gx Mb row)).length ∧
      ArrRep m' 6 7 (l.flatMap (gx Mb row)) ∧ m' 41 = Mb * B ∧ Fr expRegs [6, 7, 8, 9] m m' ∧
      m' 9 = 1) (expCost D l.length (l.flatMap (gx Mb row)).length) := by
  refine RQ.seq (rq_mul (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m1 ⟨e1, o1⟩ => ?_
  · rw [h32, h15, ← Nat.cast_mul, Int.natAbs_natCast]; omega
  have g32 : m1 32 = code := by rw [o1 32 (by norm_num), h32]
  refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 g32 (hwl _ ?_)) fun m2 ⟨e2, o2⟩ => ?_
  · unfold ad; simp
    have : code ≤ code * B := Nat.le_mul_of_pos_right _ hB
    omega
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m3 ⟨e3, o3⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m4 ⟨e4, o4⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m5 ⟨e5, o5⟩ => ?_
  have hF5 : Fr expRegs [] m m5 := ((((only1_fr (by simp [expRegs]) o1).trans
    (only3_fr_reg (by simp [expRegs]) (by simp [expRegs]) (by simp [expRegs]) o2)).trans
    (only1_fr (by simp [expRegs]) o3)).trans (only1_fr (by simp [expRegs]) o4)).trans
    (only1_fr (by simp [expRegs]) o5)
  have k5 : ∀ a, 64 ≤ a → m5 a = m a := fun a ha =>
    hF5 a (fun h => by simp [expRegs] at h; omega) (by simp)
  have f39 : m5 39 = l.length := by
    rw [o5 39 (by norm_num), o4 39 (by norm_num), o3 39 (by norm_num),
      o2 39 (by norm_num) (by norm_num) (by norm_num), o1 39 (by norm_num), h39]
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m6 ⟨e6, o6⟩ => ?_
  · rw [e5, f39]; simp; omega
  have hF6 : Fr expRegs [] m m6 := hF5.trans (only1_fr (by simp [expRegs]) o6)
  have k6 : ∀ a, 64 ≤ a → m6 a = m a := fun a ha => by rw [o6 a (by omega), k5 a ha]
  have g37 : m6 37 = ((code * B : ℕ) : ℤ) := by
    rw [o6 37 (by norm_num), o5 37 (by norm_num), o4 37 (by norm_num), o3 37 (by norm_num),
      o2 37 (by norm_num) (by norm_num) (by norm_num), e1, h32, h15]; push_cast; ring
  have g38 : m6 38 = row.length := by
    rw [o6 38 (by norm_num), o5 38 (by norm_num), o4 38 (by norm_num), o3 38 (by norm_num), e2,
      o1 _ (ad_ne_reg (by norm_num)), hTN]
  have g41 : m6 41 = Mb := by
    rw [o6 41 (by norm_num), o5 41 (by norm_num), o4 41 (by norm_num), o3 41 (by norm_num),
      o2 41 (by norm_num) (by norm_num) (by norm_num), o1 41 (by norm_num), h41]
  have g40 : m6 40 = 0 := by rw [o6 40 (by norm_num), o5 40 (by norm_num), o4 40 (by norm_num), e3]
  have g43 : m6 43 = 0 := by rw [o6 43 (by norm_num), o5 43 (by norm_num), e4]
  have g9 : m6 9 = 1 := by rw [fr_reg' hF6 (by norm_num) (by simp [expRegs]), h9]
  have g42 : m6 42 = l.length := by rw [e6, e5, f39]; simp
  have hR6 : RowRep m6 (code * B) row := fun v hv => by rw [k6 _ (ad_ge _ _), k6 _ (ad_ge _ _)]; exact hR v hv
  have hA6 : ArrRep m6 6 7 l := fun w hw => by rw [k6 _ (ad_ge _ _), k6 _ (ad_ge _ _)]; exact hA w hw
  refine RQ.seq (rq_outer hW8 hwl l row Mb (code * B) D hD (by omega) hq m6 g37 g38 g41 g40 g43 g9 g42
    hR6 hA6) fun m7 ⟨f40, hA7, hF7, h79⟩ => ?_
  refine RQ.seq (rq_copyBack hW8 hwl (l.flatMap (gx Mb row)) (by omega) m7 f40 h79 hA7) fun m8 ⟨hA8, hF8, h89⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m9 ⟨e9, o9⟩ => ?_
  have h840 : m9 40 = (l.flatMap (gx Mb row)).length := by
    rw [o9 40 (by norm_num), fr_reg' hF8 (by norm_num) (by simp [cbRegs]), f40]
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m10 ⟨e10, o10⟩ => ?_
  · rw [e9, h840, zero_add, Int.natAbs_natCast]; omega
  have h1041 : m10 41 = Mb := by
    rw [o10 41 (by norm_num), o9 41 (by norm_num), fr_reg' hF8 (by norm_num) (by simp [cbRegs]),
      fr_reg' hF7 (by norm_num) (by simp [outerRegs]), g41]
  have h1015 : m10 15 = B := by
    rw [o10 15 (by norm_num), o9 15 (by norm_num), fr_reg' hF8 (by norm_num) (by simp [cbRegs]),
      fr_reg' hF7 (by norm_num) (by simp [outerRegs]), fr_reg' hF6 (by norm_num) (by simp [expRegs]), h15]
  refine RQ.mono (rq_mul (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) (fun m11 ⟨e11, o11⟩ => ?_) le_rfl
  · rw [h1041, h1015, ← Nat.cast_mul, Int.natAbs_natCast]; exact hMB
  have hF : Fr expRegs [6, 7, 8, 9] m m11 :=
    (((((hF6.mono (by simp) (by simp)).trans (hF7.mono (by simp [outerRegs, expRegs]) (by simp))).trans
      (hF8.mono (by simp [cbRegs, expRegs]) (by simp))).trans (only1_fr (by simp [expRegs]) o9)).trans
      (only1_fr (by simp [expRegs]) o10)).trans (only1_fr (by simp [expRegs]) o11)
  refine ⟨?_, fun w hw => ?_, ?_, hF, ?_⟩
  · rw [o11 39 (by norm_num), e10, e9, h840, zero_add]
  · rw [o11 _ (ad_ne_reg (by norm_num)), o11 _ (ad_ne_reg (by norm_num)), o10 _ (ad_ne_reg (by norm_num)),
      o10 _ (ad_ne_reg (by norm_num)), o9 _ (ad_ne_reg (by norm_num)), o9 _ (ad_ne_reg (by norm_num))]
    exact hA8 w hw
  · rw [e11, h1041, h1015]
  · rw [fr_reg' hF (by norm_num) (by simp [expRegs]), h9]

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part J: the product over all blocks, appending to the output
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

theorem prodL_succ (ℓ : ℕ → List (ℕ × ℤ)) (B b : ℕ) :
    prodL ℓ B (b + 1) = (prodL ℓ B b).flatMap (gx (B ^ b) (ℓ b)) := by
  rw [prodL]; congr 1

def prodLoop (k : ℕ) : Block :=
  I (.const 39 1) ;; I (.const 41 1) ;; I (.const 30 0) ;; I (.const 44 0) ;; I (.const 45 1) ;;
    I (.const 43 0) ;; Block.straight (wr 6 43 44) ;; Block.straight (wr 7 43 45) ;; I (.const 53 0) ;;
    I (.add 53 53 4) ;; forLoop 53 9 (codeB k ;; expB ;; I (.add 30 30 9))

def prodRegs : List ℕ := [28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
  48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 62, 63]

def prodCost (k D d L : ℕ) : ℕ :=
  1 + (1 + (1 + (1 + (1 + (1 + (5 + (5 + (1 + (1 + (d * ((codeCost k + (expCost D L L + 1)) + 3) + 1))))))))))

theorem expCost_mono {D L L' A : ℕ} (hL : L ≤ A) (hL' : L' ≤ A) : expCost D L L' ≤ expCost D A A := by
  unfold expCost cbCost
  have h1 := Nat.mul_le_mul_right (outerT D + 3) hL
  have h2 := Nat.mul_le_mul_right ((5 + (5 + (5 + (5 + 1)))) + 3) hL'
  omega

/-- The code of block `b`. -/
def codeOf (k β : ℕ) (pos dig : ℕ → ℕ) (b : ℕ) : ℕ := ∑ t ∈ Finset.range k, dig (pos (k * b + t)) * β ^ t

theorem rq_prodLoop {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (k β B N d D Lmax : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (pos dig : ℕ → ℕ)
    (hβ : 1 ≤ β) (hB : 1 ≤ B) (hkd : k * d ≤ N) (hN : 16 * N + 300 ≤ Γ) (hβk : β ^ k ≤ Γ)
    (hpos : ∀ q < N, pos q < N) (hdig : ∀ p, dig p < β) (hD : ∀ c, (rowOf c).length ≤ D)
    (hL : ∀ b ≤ d, (prodL (fun b => rowOf (codeOf k β pos dig b)) B b).length ≤ Lmax)
    (hb1 : 16 * (Lmax + Lmax + D + β ^ k * B) + 300 ≤ Γ) (hdW : d ≤ Γ)
    (hb2 : ∀ b < d, B ^ (b + 1) ≤ Γ ∧
      ∀ p ∈ prodL (fun b => rowOf (codeOf k β pos dig b)) B b, ∀ q ∈ rowOf (codeOf k β pos dig b),
        ((q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧ (p.1 + (q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧
        (p.2 * q.2).natAbs ≤ Γ)
    (m : Mem) (h4 : m 4 = d) (h11 : m 11 = k) (h13 : m 13 = β) (h15 : m 15 = B) (h9 : m 9 = 1)
    (hP : ∀ q < N, m (ad 2 q) = pos q) (hDg : ∀ p < N, m (ad 11 p) = dig p)
    (hT : ∀ c < β ^ k, m (ad 5 c) = (rowOf c).length ∧ RowRep m (c * B) (rowOf c)) :
    RQ W (prodLoop k) m (fun m' =>
      m' 39 = (prodL (fun b => rowOf (codeOf k β pos dig b)) B d).length ∧
      ArrRep m' 6 7 (prodL (fun b => rowOf (codeOf k β pos dig b)) B d) ∧
      Fr prodRegs [6, 7, 8, 9] m m' ∧ m' 9 = 1) (prodCost k D d Lmax) := by
  set ℓ := fun b => rowOf (codeOf k β pos dig b) with hℓ
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp; try omega))) fun m1 ⟨e1, o1⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp; try omega))) fun m2 ⟨e2, o2⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp; try omega))) fun m3 ⟨e3, o3⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp; try omega))) fun m4 ⟨e4, o4⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp; try omega))) fun m5 ⟨e5, o5⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp; try omega))) fun m6 ⟨e6, o6⟩ => ?_
  refine RQ.seq (rq_wr (n := 0) (by norm_num) (by norm_num) (by norm_num) hW8 (by rw [e6]; simp)
    (hwl _ (by unfold ad; simp; omega))) fun m7 ⟨e7, o7⟩ => ?_
  have g43 : m7 43 = 0 := by rw [o7 43 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), e6]
  refine RQ.seq (rq_wr (n := 0) (by norm_num) (by norm_num) (by norm_num) hW8 (by rw [g43]; simp)
    (hwl _ (by unfold ad; simp; omega))) fun m8 ⟨e8, o8⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp; try omega))) fun m9 ⟨e9, o9⟩ => ?_
  have hF9 : Fr prodRegs [6, 7] m m9 := ((((((((only1_fr (by simp [prodRegs]) o1).trans
    (only1_fr (by simp [prodRegs]) o2)).trans (only1_fr (by simp [prodRegs]) o3)).trans
    (only1_fr (by simp [prodRegs]) o4)).trans (only1_fr (by simp [prodRegs]) o5)).trans
    (only1_fr (by simp [prodRegs]) o6)).trans
    (only3_fr_arr (by simp) (by simp [prodRegs]) (by simp [prodRegs]) o7)).trans
    (only3_fr_arr (by simp) (by simp [prodRegs]) (by simp [prodRegs]) o8)).trans
    (only1_fr (by simp [prodRegs]) o9)
  have f4 : m9 4 = d := by rw [fr_reg' hF9 (by norm_num) (by simp [prodRegs]), h4]
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m10 ⟨e10, o10⟩ => ?_
  · rw [e9, f4]; simp; omega
  have hF10 : Fr prodRegs [6, 7] m m10 := hF9.trans (only1_fr (by simp [prodRegs]) o10)
  let Inv : ℕ → Mem → Prop := fun b m' => m' 30 = (b : ℤ) ∧ m' 39 = ((prodL ℓ B b).length : ℤ) ∧
    m' 41 = ((B ^ b : ℕ) : ℤ) ∧ ArrRep m' 6 7 (prodL ℓ B b) ∧ Fr prodRegs [6, 7, 8, 9] m m'
  have hfr : ∀ {m' : Mem} {r : ℕ}, Fr prodRegs [6, 7, 8, 9] m m' → r < 64 → r ∉ prodRegs →
      m' r = m r := fun h hr hn => fr_reg' h hr hn
  have hfa : ∀ {m' : Mem} {j : ℕ}, Fr prodRegs [6, 7, 8, 9] m m' → j < 16 → j ∉ [6, 7, 8, 9] →
      ∀ i, m' (ad j i) = m (ad j i) := fun h hj hn i => fr_arr' h hj hn (by simp) (by simp [prodRegs]) i
  refine (RQ.for (T := codeCost k + (expCost D Lmax Lmax + 1)) (by norm_num) (by norm_num)
    (by norm_num) d (hwl _ (by simp; try omega)) Inv ?_ ?_ ⟨?_, ?_, ?_, ?_, hF10.mono (by simp) (by simp)⟩
    (by rw [e10, e9, f4]; simp) (by rw [fr_reg' hF10 (by norm_num) (by simp [prodRegs]), h9])).mono
    (fun m' ⟨⟨_, i39, _, iA, iF⟩, _, i9⟩ => ⟨i39, iA, iF, i9⟩) le_rfl
  · intro b m' x ⟨a1, a2, a3, a4, a5⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num), a1], by rw [Function.update_of_ne (by norm_num), a2],
      by rw [Function.update_of_ne (by norm_num), a3],
      a4.fr (Fr.upd_reg (rs := [53]) (js := []) (by simp) x) (by simp) (by norm_num) (by norm_num) (by simp),
      a5.trans (Fr.upd_reg (by simp [prodRegs]) x)⟩
  · intro b hb m' ⟨i30, i39, i41, iA, iF⟩ i53 i9
    obtain ⟨hBb, hq⟩ := hb2 b hb
    have hkb : k * b + k ≤ N := by
      have : k * (b + 1) ≤ k * d := Nat.mul_le_mul_left _ hb
      rw [Nat.mul_succ] at this; omega
    refine RQ.seq (rq_codeB hW8 hwl k β b N hβ hkb hN hβk pos dig hpos hdig m'
      (by rw [hfr iF (by norm_num) (by simp [prodRegs]), h11]) i30
      (by rw [hfr iF (by norm_num) (by simp [prodRegs]), h13]) i9
      (fun q hq => by rw [hfa iF (by norm_num) (by simp) q, hP q hq])
      (fun p hp => by rw [hfa iF (by norm_num) (by simp) p, hDg p hp])) fun n1 ⟨f32, hF1⟩ => ?_
    have hc : codeOf k β pos dig b < β ^ k := sum_digits_lt β _ (fun t => hdig _) k
    have hcB : codeOf k β pos dig b * B ≤ β ^ k * B := Nat.mul_le_mul_right _ hc.le
    have hT' := hT _ hc
    have k1 : ∀ a, 64 ≤ a → n1 a = m' a := fun a ha =>
      hF1 a (fun h => by simp [codeRegs] at h; omega) (by simp)
    have hDb : (ℓ b).length ≤ D := hD _
    have hLb := hL b hb.le
    have hLb1 := hL (b + 1) hb
    rw [prodL_succ] at hLb1
    refine RQ.seq (rq_expB hW8 hwl (prodL ℓ B b) (ℓ b) (B ^ b) B (codeOf k β pos dig b) D (hD _) hB
      (by omega) (by rw [← pow_succ]; exact hBb) hq n1 f32
      (by rw [fr_reg' hF1 (by norm_num) (by simp [codeRegs]), hfr iF (by norm_num) (by simp [prodRegs]), h15])
      (by rw [fr_reg' hF1 (by norm_num) (by simp [codeRegs]), i39])
      (by rw [fr_reg' hF1 (by norm_num) (by simp [codeRegs]), i41])
      (by rw [fr_reg' hF1 (by norm_num) (by simp [codeRegs]), i9])
      (by rw [k1 _ (ad_ge _ _), hfa iF (by norm_num) (by simp), hT'.1])
      (fun v hv => by
        rw [k1 _ (ad_ge _ _), k1 _ (ad_ge _ _), hfa iF (by norm_num) (by simp),
          hfa iF (by norm_num) (by simp)]
        exact hT'.2 v hv)
      (fun w hw => by rw [k1 _ (ad_ge _ _), k1 _ (ad_ge _ _)]; exact iA w hw) |>.mono (fun _ h => h)
      (Nat.add_le_add_right (expCost_mono hLb hLb1) 0))
      fun n2 ⟨f39, hA2, f41, hF2, f9⟩ => ?_
    refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) (fun n3 ⟨f3, o3'⟩ => ?_) le_rfl
    · rw [fr_reg' hF2 (by norm_num) (by simp [expRegs]), fr_reg' hF1 (by norm_num) (by simp [codeRegs]), i30, f9]
      omega
    have hF : Fr prodRegs [6, 7, 8, 9] m' n3 :=
      ((hF1.mono (by simp [codeRegs, prodRegs]) (by simp)).trans (hF2.mono (by simp [expRegs, prodRegs]) (by simp))).trans
        (only1_fr (by simp [prodRegs]) o3')
    refine ⟨⟨?_, ?_, ?_, ?_, iF.trans hF⟩, ?_, ?_⟩
    · rw [f3, fr_reg' hF2 (by norm_num) (by simp [expRegs]), fr_reg' hF1 (by norm_num) (by simp [codeRegs]), i30, f9]
      push_cast; ring
    · rw [o3' 39 (by norm_num), f39, prodL_succ]
    · rw [o3' 41 (by norm_num), f41, pow_succ]; push_cast; ring
    · rw [prodL_succ]
      intro w hw
      rw [o3' _ (ad_ne_reg (by norm_num)), o3' _ (ad_ne_reg (by norm_num))]
      exact hA2 w hw
    · rw [o3' 53 (by norm_num), fr_reg' hF2 (by norm_num) (by simp [expRegs]),
        fr_reg' hF1 (by norm_num) (by simp [codeRegs])]
    · rw [o3' 9 (by norm_num), f9]
  · rw [o10 30 (by norm_num), o9 30 (by norm_num), o8 30 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
      o7 30 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), o6 30 (by norm_num), o5 30 (by norm_num),
      o4 30 (by norm_num), e3]; simp
  · rw [o10 39 (by norm_num), o9 39 (by norm_num), o8 39 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
      o7 39 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), o6 39 (by norm_num), o5 39 (by norm_num),
      o4 39 (by norm_num), o3 39 (by norm_num), o2 39 (by norm_num), e1]; simp [prodL]
  · rw [o10 41 (by norm_num), o9 41 (by norm_num), o8 41 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
      o7 41 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), o6 41 (by norm_num), o5 41 (by norm_num),
      o4 41 (by norm_num), o3 41 (by norm_num), e2]; simp
  · intro w hw
    simp only [prodL, List.length_singleton] at hw
    have hw0 : w = 0 := by omega
    subst hw0
    simp only [prodL, List.getD_cons_zero]
    rw [o10 _ (ad_ne_reg (by norm_num)), o10 _ (ad_ne_reg (by norm_num)), o9 _ (ad_ne_reg (by norm_num)),
      o9 _ (ad_ne_reg (by norm_num)), e8, o8 _ (ad_ne_ad (by norm_num) (by norm_num) (by omega))
      (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)), e7,
      o7 45 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), o6 44 (by norm_num), o5 44 (by norm_num),
      e4, o6 45 (by norm_num), e5]
    simp

end SubsetSumPartialMatch.SubsetSum.C32

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

/-- The output array 10 holds `O`, its length in register 8. -/
def OutRep (m : Mem) (O : List ℤ) : Prop :=
  m 8 = O.length ∧ ∀ u < O.length, m (ad 10 u) = O.getD u 0

def appendB : Block :=
  I (.mul 60 5 6) ;; I (.const 59 0) ;; I (.const 58 0) ;; I (.add 58 58 39) ;;
    forLoop 58 9 (Block.straight (rd 44 6 59) ;; Block.straight (rd 45 7 59) ;; I (.add 44 44 60) ;;
      Block.straight (wr 10 8 44) ;; I (.add 8 8 9) ;; Block.straight (wr 10 8 45) ;; I (.add 8 8 9) ;;
      I (.add 59 59 9))

def appRegs : List ℕ := [8, 44, 45, 58, 59, 60, 62, 63]

def appCost (L : ℕ) : ℕ :=
  1 + (1 + (1 + (1 + (L * ((5 + (5 + (1 + (5 + (1 + (5 + (1 + 1))))))) + 3) + 1))))

/-- The output words of one removal set: name `p.1 + Md x` and coefficient `p.2`. -/
def outW (Mx : ℤ) (l : List (ℤ × ℤ)) : List ℤ := l.flatMap fun p => [p.1 + Mx, p.2]

theorem OutRep.snoc {m m' : Mem} {O : List ℤ} (h : OutRep m O) (a : ℤ)
    (hk : ∀ u < O.length, m' (ad 10 u) = m (ad 10 u)) (h1 : m' (ad 10 O.length) = a)
    (h8 : m' 8 = O.length + 1) : OutRep m' (O ++ [a]) := by
  refine ⟨by rw [h8]; simp, fun u hu => ?_⟩
  simp only [List.length_append, List.length_singleton] at hu
  rw [getD_snoc2 _ _ _ _ (by omega)]
  split_ifs with hu'
  · rw [hk u hu']; exact h.2 u hu'
  · have : u = O.length := by omega
    subst this; exact h1

theorem outW_take_len (l : List (ℤ × ℤ)) (Mx : ℤ) (u : ℕ) :
    ((l.take u).flatMap (fun p : ℤ × ℤ => [p.1 + Mx, p.2])).length = 2 * min u l.length := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    cases u with
    | zero => simp
    | succ u => simp [ih]; omega

theorem rq_appendB {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (l : List (ℤ × ℤ)) (O : List ℤ) (Md x : ℕ) (hMx : Md * x ≤ Γ)
    (hb : 16 * (O.length + 2 * l.length) + 300 ≤ Γ)
    (hq : ∀ p ∈ l, (p.1 + ((Md * x : ℕ) : ℤ)).natAbs ≤ Γ)
    (m : Mem) (h5 : m 5 = Md) (h6 : m 6 = x) (h39 : m 39 = l.length) (h9 : m 9 = 1)
    (hA : ArrRep m 6 7 l) (hO : OutRep m O) :
    RQ W appendB m (fun m' => OutRep m' (O ++ outW ((Md * x : ℕ) : ℤ) l) ∧ Fr appRegs [10] m m' ∧
      m' 9 = 1) (appCost l.length) := by
  set Mx : ℤ := ((Md * x : ℕ) : ℤ) with hMxd
  refine RQ.seq (rq_mul (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m1 ⟨e1, o1⟩ => ?_
  · rw [h5, h6, ← Nat.cast_mul, Int.natAbs_natCast]; exact hMx
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m2 ⟨e2, o2⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl _ (by simp))) fun m3 ⟨e3, o3⟩ => ?_
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m4 ⟨e4, o4⟩ => ?_
  · rw [e3, o3 39 (by norm_num), o2 39 (by norm_num), o1 39 (by norm_num), h39]; simp; omega
  have hF4' : Fr appRegs [] m m4 := (((only1_fr (by simp [appRegs]) o1).trans
    (only1_fr (by simp [appRegs]) o2)).trans (only1_fr (by simp [appRegs]) o3)).trans
    (only1_fr (by simp [appRegs]) o4)
  have hF4 : Fr appRegs [10] m m4 := hF4'.mono (by simp) (by simp)
  set f : ℤ × ℤ → List ℤ := fun p => [p.1 + Mx, p.2] with hf
  let Inv : ℕ → Mem → Prop := fun u m' => m' 59 = (u : ℤ) ∧ OutRep m' (O ++ (l.take u).flatMap f) ∧
    Fr appRegs [10] m m' ∧ m' 60 = Mx
  have hlen : ∀ u, ((l.take u).flatMap f).length = 2 * min u l.length := fun u => outW_take_len l Mx u
  have k4 : ∀ a, 64 ≤ a → m4 a = m a := fun a ha =>
    hF4' a (fun h => by simp [appRegs] at h; omega) (by simp)
  have hO4 : OutRep m4 O := ⟨by rw [o4 8 (by norm_num), o3 8 (by norm_num), o2 8 (by norm_num),
    o1 8 (by norm_num), hO.1], fun u hu => by rw [k4 _ (ad_ge _ _)]; exact hO.2 u hu⟩
  have hA4 : ArrRep m4 6 7 l := fun w hw => by rw [k4 _ (ad_ge _ _), k4 _ (ad_ge _ _)]; exact hA w hw
  have g60 : m4 60 = Mx := by
    rw [o4 60 (by norm_num), o3 60 (by norm_num), o2 60 (by norm_num), e1, h5, h6, hMxd]; push_cast; ring
  have hI0 : Inv 0 m4 := by
    refine ⟨?_, ?_, hF4, g60⟩
    · rw [o4 59 (by norm_num), o3 59 (by norm_num), e2]; simp
    · simpa using hO4
  have hc0 : m4 58 = (l.length : ℤ) := by
    rw [e4, e3, o3 39 (by norm_num), o2 39 (by norm_num), o1 39 (by norm_num), h39]; simp
  have h49 : m4 9 = 1 := by rw [fr_reg' hF4 (by norm_num) (by simp [appRegs]), h9]
  refine (RQ.for (T := 5 + (5 + (1 + (5 + (1 + (5 + (1 + 1))))))) (by norm_num) (by norm_num)
    (by norm_num) l.length (hwl _ (by simp; omega)) Inv ?_ ?_ hI0 hc0 h49).mono
    (fun m' ⟨⟨_, iO, iF, _⟩, _, i9⟩ => ⟨by rw [List.take_of_length_le le_rfl] at iO; exact iO, iF, i9⟩) le_rfl
  · intro u m' v ⟨a, b, c, d⟩
    refine ⟨by rw [Function.update_of_ne (by norm_num), a], ⟨?_, fun w hw => ?_⟩,
      c.trans (Fr.upd_reg (by simp [appRegs]) v), by rw [Function.update_of_ne (by norm_num), d]⟩
    · rw [Function.update_of_ne (by norm_num), b.1]
    · rw [Function.update_of_ne (ad_ne_reg (by norm_num)), b.2 w hw]
  · intro u hu m' ⟨i59, iO, iF, i60⟩ i58 i9
    have hk1 : ∀ a, 64 ≤ a → (∀ i, a ≠ ad 10 i) → m' a = m a := fun a ha hne =>
      iF a (fun h => by simp [appRegs] at h; omega) (by simpa using hne)
    have hAu := hA u hu
    rw [← hk1 _ (ad_ge _ _) (fun i => ad_ne_ad (by norm_num) (by norm_num) (by omega)),
      ← hk1 _ (ad_ge _ _) (fun i => ad_ne_ad (by norm_num) (by norm_num) (by omega))] at hAu
    set p := l.getD u (0, 0) with hpd
    have hp : p ∈ l := getD_mem hu
    have hPl : ((l.take u).flatMap f).length = 2 * u := by rw [hlen]; omega
    have hlu : 2 * u + 2 ≤ 2 * l.length := by omega
    have i8 : m' 8 = ((O.length + 2 * u : ℕ) : ℤ) := by rw [iO.1]; simp [hPl]
    refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 i59 (hwl _ ?_)) fun n1 ⟨f1, p1⟩ => ?_
    · unfold ad; simp; omega
    have g59 : n1 59 = u := by rw [p1 59 (by norm_num) (by norm_num) (by norm_num), i59]
    refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 g59 (hwl _ ?_)) fun n2 ⟨f2, p2⟩ => ?_
    · unfold ad; simp; omega
    have g44 : n2 44 = p.1 := by rw [p2 44 (by norm_num) (by norm_num) (by norm_num), f1, hAu.1]
    have g60 : n2 60 = Mx := by
      rw [p2 60 (by norm_num) (by norm_num) (by norm_num), p1 60 (by norm_num) (by norm_num) (by norm_num), i60]
    refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n3 ⟨f3, p3⟩ => ?_
    · rw [g44, g60]; exact hq p hp
    have g8 : n3 8 = ((O.length + 2 * u : ℕ) : ℤ) := by
      rw [p3 8 (by norm_num), p2 8 (by norm_num) (by norm_num) (by norm_num),
        p1 8 (by norm_num) (by norm_num) (by norm_num), i8]
    refine RQ.seq (rq_wr (by norm_num) (by norm_num) (by norm_num) hW8 g8 (hwl _ ?_)) fun n4 ⟨f4, p4⟩ => ?_
    · unfold ad; simp; omega
    have g9 : n4 9 = 1 := by
      rw [p4 9 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), p3 9 (by norm_num),
        p2 9 (by norm_num) (by norm_num) (by norm_num), p1 9 (by norm_num) (by norm_num) (by norm_num), i9]
    refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n5 ⟨f5, p5⟩ => ?_
    · rw [p4 8 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), g8, g9]; omega
    have g8' : n5 8 = ((O.length + 2 * u + 1 : ℕ) : ℤ) := by
      rw [f5, p4 8 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), g8, g9]; push_cast; ring
    refine RQ.seq (rq_wr (by norm_num) (by norm_num) (by norm_num) hW8 g8' (hwl _ ?_)) fun n6 ⟨f6, p6⟩ => ?_
    · unfold ad; simp; omega
    have g9' : n6 9 = 1 := by rw [p6 9 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), p5 9 (by norm_num), g9]
    refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n7 ⟨f7, p7⟩ => ?_
    · rw [p6 8 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), g8', g9']; omega
    have g59' : n7 59 = u := by
      rw [p7 59 (by norm_num), p6 59 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), p5 59 (by norm_num),
        p4 59 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), p3 59 (by norm_num),
        p2 59 (by norm_num) (by norm_num) (by norm_num), g59]
    have g9'' : n7 9 = 1 := by rw [p7 9 (by norm_num), g9']
    refine RQ.mono (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) (fun n8 ⟨f8, p8⟩ => ?_) le_rfl
    · rw [g59', g9'']; omega
    have hF : Fr appRegs [10] m' n8 :=
      (((((((only3_fr_reg (by simp [appRegs]) (by simp [appRegs]) (by simp [appRegs]) p1).trans
        (only3_fr_reg (by simp [appRegs]) (by simp [appRegs]) (by simp [appRegs]) p2)).trans
        (only1_fr (by simp [appRegs]) p3)).trans
        (only3_fr_arr (by simp) (by simp [appRegs]) (by simp [appRegs]) p4)).trans
        (only1_fr (by simp [appRegs]) p5)).trans
        (only3_fr_arr (by simp) (by simp [appRegs]) (by simp [appRegs]) p6)).trans
        (only1_fr (by simp [appRegs]) p7)).trans (only1_fr (by simp [appRegs]) p8)
    have hpu : l[u] = p := by rw [hpd, List.getD_eq_getElem _ _ hu]
    have hstep : O ++ (l.take (u + 1)).flatMap f = ((O ++ (l.take u).flatMap f) ++ [p.1 + Mx]) ++ [p.2] := by
      rw [flatMap_take_succ l f u hu, hpu]; simp [hf]
    have hlenO : (O ++ (l.take u).flatMap f).length = O.length + 2 * u := by simp [hPl]
    have hlenO' : ((O ++ (l.take u).flatMap f) ++ [p.1 + Mx]).length = O.length + 2 * u + 1 := by
      simp [hPl]; omega
    refine ⟨⟨?_, ?_, iF.trans hF, ?_⟩, ?_, ?_⟩
    · rw [f8, g59', g9'']; push_cast; ring
    · rw [hstep]
      have hmid : OutRep n5 ((O ++ (l.take u).flatMap f) ++ [p.1 + Mx]) := by
        refine iO.snoc _ (fun w hw => ?_) ?_ ?_
        · rw [p5 _ (ad_ne_reg (by norm_num)), p4 _ (ad_ne_ad (by norm_num) (by norm_num) (by omega))
            (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)), p3 _ (ad_ne_reg (by norm_num)),
            p2 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)),
            p1 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num))]
        · rw [hlenO, p5 _ (ad_ne_reg (by norm_num)), f4, f3, g44, g60]
        · rw [hlenO, g8']; push_cast; ring
      refine hmid.snoc _ (fun w hw => ?_) ?_ ?_
      · rw [p8 _ (ad_ne_reg (by norm_num)), p7 _ (ad_ne_reg (by norm_num)),
          p6 _ (ad_ne_ad (by norm_num) (by norm_num) (by rw [hlenO'] at hw; omega))
          (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num))]
      · rw [hlenO', p8 _ (ad_ne_reg (by norm_num)), p7 _ (ad_ne_reg (by norm_num)), f6,
          p5 45 (by norm_num), p4 45 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
          p3 45 (by norm_num), f2, p1 _ (ad_ne_reg (by norm_num)) (ad_ne_reg (by norm_num))
          (ad_ne_reg (by norm_num)), hAu.2]
      · rw [hlenO', p8 8 (by norm_num), f7, p6 8 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), g8', g9']
    · rw [p8 60 (by norm_num), p7 60 (by norm_num), p6 60 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
        p5 60 (by norm_num), p4 60 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), p3 60 (by norm_num), g60]
    · rw [p8 58 (by norm_num), p7 58 (by norm_num), p6 58 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num),
        p5 58 (by norm_num), p4 58 (reg_ne_ad (by norm_num)) (by norm_num) (by norm_num), p3 58 (by norm_num),
        p2 58 (by norm_num) (by norm_num) (by norm_num), p1 58 (by norm_num) (by norm_num) (by norm_num)]
    · rw [p8 9 (by norm_num), g9'']

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part K: one removal set (stack run, fill, product, append)
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.BalanceStack (runWith pushStep)

/-- The permutation computed from the stack procedure's output. -/
def posOf (k : ℕ) (R : ℕ → Bool) (N q : ℕ) : ℕ :=
  if q < (runWith k R N).out.length then (runWith k R N).out.getD q 0 else q

theorem posOf_lt (k : ℕ) (R : ℕ → Bool) (N q : ℕ) (hq : q < N) : posOf k R N q < N := by
  unfold posOf
  split_ifs with h
  · exact (runWith_len k R N).2 _ (List.mem_append_right _ (getD_mem h))
  · exact hq

def perS (k : ℕ) (D : Block) : Block := stRun k D ;; fill ;; prodLoop k ;; appendB

def perCost (k TD N d D L : ℕ) : ℕ :=
  stCost k TD N + ((1 + ((N - 0) * ((5 + 1) + 3) + 1)) + (prodCost k D d L + appCost L))

theorem rq_perS {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (k β B N d D Lmax : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (dig : ℕ → ℕ) (R : ℕ → Bool)
    (Dblk : Block) (TD : ℕ) (Dr : List ℕ)
    (hDr : ∀ r ∈ Dr, r < 64 ∧ r ≠ 9 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 19 ∧ r ≠ 1 ∧ r ≠ 4 ∧ r ≠ 5 ∧
      r ≠ 8 ∧ r ≠ 11 ∧ r ≠ 13 ∧ r ≠ 15)
    (J J' : ℕ → Mem → Prop)
    (hJs : ∀ i m m', J i m → Fr stRegs [1, 2] m m' → J i m')
    (hJ' : ∀ i m m', J' i m → Fr stRegs [1, 2] m m' → J (i + 1) m')
    (hD : ∀ i < N, ∀ m : Mem, m 16 = (i : ℤ) → m 9 = 1 →
      StkRep m (i :: (runWith k R i).stack) (runWith k R i).out → J i m →
      RQ W Dblk m (fun m' => (0 < m' 27 ↔ R i = true) ∧ J' i m' ∧ Fr Dr [] m m') TD)
    (xv Md : ℕ) (hJx : ∀ m, J N m → m 6 = xv)
    (hβ : 1 ≤ β) (hB : 1 ≤ B) (hkd : k * d ≤ N) (hN : 16 * N + 300 ≤ Γ) (hβk : β ^ k ≤ Γ)
    (hk : k ≤ Γ) (hdig : ∀ p, dig p < β) (hDl : ∀ c, (rowOf c).length ≤ D)
    (hL : ∀ b ≤ d, (prodL (fun b => rowOf (codeOf k β (posOf k R N) dig b)) B b).length ≤ Lmax)
    (hb1 : 16 * (Lmax + Lmax + D + β ^ k * B) + 300 ≤ Γ) (hdW : d ≤ Γ)
    (hb2 : ∀ b < d, B ^ (b + 1) ≤ Γ ∧
      ∀ p ∈ prodL (fun b => rowOf (codeOf k β (posOf k R N) dig b)) B b,
      ∀ q ∈ rowOf (codeOf k β (posOf k R N) dig b),
        ((q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧ (p.1 + (q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧
        (p.2 * q.2).natAbs ≤ Γ)
    (O : List ℤ) (hMx : Md * xv ≤ Γ) (hbO : 16 * (O.length + 2 * Lmax) + 300 ≤ Γ)
    (hq : ∀ p ∈ prodL (fun b => rowOf (codeOf k β (posOf k R N) dig b)) B d,
      (p.1 + ((Md * xv : ℕ) : ℤ)).natAbs ≤ Γ)
    (m : Mem) (h1 : m 1 = N) (h4 : m 4 = d) (h5 : m 5 = Md) (h9 : m 9 = 1) (h11 : m 11 = k)
    (h13 : m 13 = β) (h15 : m 15 = B) (hDg : ∀ p < N, m (ad 11 p) = dig p)
    (hT : ∀ c < β ^ k, m (ad 5 c) = (rowOf c).length ∧ RowRep m (c * B) (rowOf c))
    (hO : OutRep m O) (hJ0 : J 0 m) :
    RQ W (perS k Dblk) m (fun m' => OutRep m' (O ++ outW ((Md * xv : ℕ) : ℤ)
      (prodL (fun b => rowOf (codeOf k β (posOf k R N) dig b)) B d)) ∧
      Fr (stRegs ++ Dr ++ [18, 23] ++ prodRegs ++ appRegs) [1, 2, 6, 7, 8, 9, 10] m m' ∧ m' 9 = 1)
      (perCost k TD N d D Lmax) := by
  set Rg := stRegs ++ Dr ++ [18, 23] ++ prodRegs ++ appRegs with hRg
  have hDr' : ∀ r ∈ Dr, r < 64 ∧ r ≠ 9 ∧ r ≠ 16 ∧ r ≠ 17 ∧ r ≠ 18 ∧ r ≠ 19 := fun r h =>
    ⟨(hDr r h).1, (hDr r h).2.1, (hDr r h).2.2.1, (hDr r h).2.2.2.1, (hDr r h).2.2.2.2.1,
      (hDr r h).2.2.2.2.2.1⟩
  refine RQ.seq (rq_stRun hW8 hwl k hk N hN R Dblk TD Dr hDr' J J' hJs hJ' hD m h9 h1 hJ0)
    fun m1 ⟨hS1, hJ1, hF1, h19⟩ => ?_
  obtain ⟨hlen, hlt⟩ := runWith_len k R N
  have hnot : ∀ r, r < 64 → r ∉ stRegs → r ∉ Dr → m1 r = m r := fun r hr h1' h2' =>
    fr_reg' hF1 hr (by simp [h1', h2'])
  have hDrn : ∀ {r}, r ∈ Dr → r ≠ 1 ∧ r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 8 ∧ r ≠ 11 ∧ r ≠ 13 ∧ r ≠ 15 := fun h =>
    (hDr _ h).2.2.2.2.2.2
  have hfill := rq_fill hW8 hwl N (runWith k R N).out.length (by omega) hN (runWith k R N).out m1
    (by rw [hnot 1 (by norm_num) (by simp [stRegs]) (fun h => (hDrn h).1 rfl), h1]) hS1.2.2.1 h19 hS1.2.2.2
  refine RQ.seq (hfill.mono (fun _ h => h) (by
    show 1 + (((N - (runWith k R N).out.length)) * ((5 + 1) + 3) + 1) ≤ 1 + ((N - 0) * ((5 + 1) + 3) + 1)
    have := Nat.mul_le_mul_right ((5 + 1) + 3) (show N - (runWith k R N).out.length ≤ N - 0 by omega)
    omega)) fun m2 ⟨hP2, hF2⟩ => ?_
  have hF12 : Fr Rg [1, 2] m m2 :=
    (hF1.mono (by intro r hr; simp [hRg] at hr ⊢; tauto) (by simp)).trans
      (hF2.mono (by intro r hr; simp [hRg, stRegs] at hr ⊢; omega) (by simp))
  have r2 : ∀ r, r < 64 → r ∉ Rg → m2 r = m r := fun r hr hn => fr_reg' hF12 hr hn
  have hRg64 : ∀ r ∈ Rg, r < 64 := by
    intro r hr
    simp only [hRg, List.mem_append] at hr
    rcases hr with (((h | h) | h) | h) | h
    · simp [stRegs] at h; omega
    · exact (hDr r h).1
    · simp at h; omega
    · simp [prodRegs] at h; omega
    · simp [appRegs] at h; omega
  have a2 : ∀ j, j < 16 → j ≠ 1 → j ≠ 2 → ∀ i, m2 (ad j i) = m (ad j i) := fun j hj h1' h2' i =>
    fr_arr' hF12 hj (by simp [h1', h2']) (by simp) hRg64 i
  have nR : ∀ r, r < 64 → r ∉ stRegs → r ∉ Dr → r ∉ [18, 23] → r ∉ prodRegs → r ∉ appRegs → r ∉ Rg :=
    fun r _ a b c d e => by simp only [hRg, List.mem_append, not_or]; exact ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
  have hP2' : ∀ q < N, m2 (ad 2 q) = (posOf k R N q : ℤ) := fun q hq => by rw [hP2 q hq]; rfl
  refine RQ.seq (rq_prodLoop hW8 hwl k β B N d D Lmax rowOf (posOf k R N) dig hβ hB hkd hN hβk
    (fun q hq => posOf_lt k R N q hq) hdig hDl hL hb1 hdW hb2 m2
    (by rw [r2 4 (by norm_num) (nR 4 (by norm_num) (by simp [stRegs]) (fun h => (hDrn h).2.1 rfl) (by simp)
      (by simp [prodRegs]) (by simp [appRegs])), h4])
    (by rw [r2 11 (by norm_num) (nR 11 (by norm_num) (by simp [stRegs]) (fun h => (hDrn h).2.2.2.2.1 rfl) (by simp)
      (by simp [prodRegs]) (by simp [appRegs])), h11])
    (by rw [r2 13 (by norm_num) (nR 13 (by norm_num) (by simp [stRegs]) (fun h => (hDrn h).2.2.2.2.2.1 rfl) (by simp)
      (by simp [prodRegs]) (by simp [appRegs])), h13])
    (by rw [r2 15 (by norm_num) (nR 15 (by norm_num) (by simp [stRegs]) (fun h => (hDrn h).2.2.2.2.2.2 rfl) (by simp)
      (by simp [prodRegs]) (by simp [appRegs])), h15])
    (by rw [fr_reg' hF2 (by norm_num) (by simp), h19]) hP2'
    (fun p hp => by rw [a2 11 (by norm_num) (by norm_num) (by norm_num), hDg p hp])
    (fun c hc => by
      rw [a2 5 (by norm_num) (by norm_num) (by norm_num)]
      refine ⟨(hT c hc).1, fun v hv => ?_⟩
      rw [a2 3 (by norm_num) (by norm_num) (by norm_num), a2 4 (by norm_num) (by norm_num) (by norm_num)]
      exact (hT c hc).2 v hv)) fun m3 ⟨h339, hA3, hF3, h39⟩ => ?_
  have k3 : ∀ r, r < 64 → r ∉ prodRegs → m3 r = m2 r := fun r hr hn => fr_reg' hF3 hr hn
  have h36 : m3 6 = xv := by
    rw [k3 6 (by norm_num) (by simp [prodRegs]), fr_reg' hF2 (by norm_num) (by simp), hJx m1 hJ1]
  have hO3 : OutRep m3 O := by
    refine ⟨?_, fun u hu => ?_⟩
    · rw [k3 8 (by norm_num) (by simp [prodRegs]), fr_reg' hF2 (by norm_num) (by simp),
        hnot 8 (by norm_num) (by simp [stRegs]) (fun h => (hDrn h).2.2.2.1 rfl), hO.1]
    · rw [fr_arr' hF3 (by norm_num) (by simp) (by simp) (by simp [prodRegs]),
        a2 10 (by norm_num) (by norm_num) (by norm_num), hO.2 u hu]
  have h35 : m3 5 = Md := by
    rw [k3 5 (by norm_num) (by simp [prodRegs]), r2 5 (by norm_num) (nR 5 (by norm_num) (by simp [stRegs])
      (fun h => (hDrn h).2.2.1 rfl) (by simp) (by simp [prodRegs]) (by simp [appRegs])), h5]
  have hLd := hL d le_rfl
  refine RQ.mono (rq_appendB hW8 hwl _ O Md xv hMx (by omega) hq m3 h35 h36 h339 h39 hA3 hO3)
    (fun m4 ⟨hO4, hF4, h49⟩ => ⟨hO4, ?_, h49⟩) ?_
  · exact ((hF12.mono (by simp) (by simp)).trans
      (hF3.mono (by intro r hr; simp only [hRg, List.mem_append]; tauto) (by simp))).trans
      (hF4.mono (by intro r hr; simp only [hRg, List.mem_append]; tauto) (by simp))
  · unfold appCost
    have := Nat.mul_le_mul_right ((5 + (5 + (1 + (5 + (1 + (5 + (1 + 1))))))) + 3) hLd
    omega

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part M: the left decision block and Gosper's step on the RAM
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

/-- Left decision: bit `i` of the removal mask (register 24 holds `v / 2^i`). -/
def DL : Block := I (.const 26 2) ;; I (.mod 27 24 26) ;; I (.div 24 24 26)

theorem rq_DL {W : ℕ} (hW8 : 8 ≤ W) (v i : ℕ) (m : Mem) (h24 : m 24 = ((v / 2 ^ i : ℕ) : ℤ)) :
    RQ W DL m (fun m' => (0 < m' 27 ↔ decide (v / 2 ^ i % 2 = 1) = true) ∧
      m' 24 = ((v / 2 ^ (i + 1) : ℕ) : ℤ) ∧ Fr [24, 26, 27] [] m m') (1 + (1 + 1)) := by
  refine RQ.seq (rq_const (by norm_num) (by simpa using wl_small (c := 2) hW8 (by norm_num)))
    fun m1 ⟨e1, o1⟩ => ?_
  refine RQ.seq (rq_mod (by norm_num) (by norm_num) (by norm_num)) fun m2 ⟨e2, o2⟩ => ?_
  refine RQ.mono (rq_div (by norm_num) (by norm_num) (by norm_num)) (fun m3 ⟨e3, o3⟩ => ?_) le_rfl
  have g24 : m1 24 = ((v / 2 ^ i : ℕ) : ℤ) := by rw [o1 24 (by norm_num), h24]
  refine ⟨?_, ?_, ((only1_fr (by simp) o1).trans (only1_fr (by simp) o2)).trans (only1_fr (by simp) o3)⟩
  · rw [o3 27 (by norm_num), e2, g24, e1]
    simp only [decide_eq_true_eq]; omega
  · rw [e3, o2 24 (by norm_num), g24, o2 26 (by norm_num), e1, pow_succ, ← Nat.div_div_eq_div_mul]
    push_cast; rfl

/-! ## Gosper's step -/

def gLoop1 : Block := I (.div 28 28 26) ;; I (.mul 29 29 26) ;; I (.mod 22 28 26) ;; I (.sub 23 9 22)
def gLoop2 : Block := I (.div 28 28 26) ;; I (.mul 25 25 26) ;; I (.mod 22 28 26)

def gosper : Block :=
  I (.const 26 2) ;; I (.const 28 0) ;; I (.add 28 28 6) ;; I (.const 29 1) ;; I (.mod 22 28 26) ;;
    I (.sub 23 9 22) ;; Block.while 23 gLoop1 ;; I (.const 25 1) ;; I (.mod 22 28 26) ;;
    Block.while 22 gLoop2 ;; I (.div 25 25 26) ;; I (.add 6 6 29) ;; I (.add 6 6 25) ;; I (.sub 6 6 9)

def gRegs : List ℕ := [6, 22, 23, 25, 26, 28, 29]

def gCost (N : ℕ) : ℕ :=
  1 + (1 + (1 + (1 + (1 + (1 + ((N * ((1 + (1 + (1 + 1))) + 2) + 1) + (1 + (1 + ((N * ((1 + (1 + 1)) + 2) + 1) +
    (1 + (1 + (1 + 1))))))))))))

theorem gosper_decomp (x : ℕ) (hx : x ≠ 0) : ∃ v mm H, H % 2 = 0 ∧ 1 ≤ mm ∧
    x = 2 ^ v * (2 ^ mm * H + (2 ^ mm - 1)) := by
  obtain ⟨v, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx
  obtain ⟨mm, H', hH', he⟩ := Nat.exists_eq_two_pow_mul_odd (n := o + 1) (by omega)
  have hmm : 1 ≤ mm := by
    rcases Nat.eq_zero_or_pos mm with h | h
    · subst h; simp at he; obtain ⟨a, ha⟩ := ho; obtain ⟨b, hb⟩ := hH'; omega
    · exact h
  obtain ⟨b, hb⟩ := hH'
  refine ⟨v, mm, H' - 1, by omega, hmm, ?_⟩
  congr 1
  have h1 : 1 ≤ 2 ^ mm := Nat.one_le_two_pow
  have : 2 ^ mm * (H' - 1) + 2 ^ mm = 2 ^ mm * H' := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

end SubsetSumPartialMatch.SubsetSum.C32

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

theorem div_two_pow_succ (x j : ℕ) : x / 2 ^ (j + 1) = x / 2 ^ j / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

theorem sub_one_div (A j : ℕ) (hA : 1 ≤ A) : (2 ^ j * A - 1) / 2 ^ j = A - 1 := by
  have h2 : 0 < 2 ^ j := by positivity
  have e : (A - 1) * 2 ^ j + 2 ^ j = 2 ^ j * A := by
    rw [mul_comm (2 ^ j) A, ← Nat.succ_mul]; congr 1; omega
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]; omega

theorem natAbs_sub_one_le {Z Γ : ℕ} (h : Z ≤ Γ) (h1 : 1 ≤ Z) : (((Z : ℕ) : ℤ) - 1).natAbs ≤ Γ := by omega

theorem cast_pow2_mul (j : ℕ) : ((2 ^ j : ℕ) : ℤ) * 2 = ((2 ^ (j + 1) : ℕ) : ℤ) := by
  push_cast; ring

theorem rq_gosper {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (x N : ℕ) (hx : x ≠ 0) (hxN : x < 2 ^ N) (hΓ : 4 * x + 8 ≤ Γ) (m : Mem) (h6 : m 6 = x)
    (h9 : m 9 = 1) :
    RQ W gosper m (fun m' => (∃ v mm H, H % 2 = 0 ∧ 1 ≤ mm ∧ x = 2 ^ v * (2 ^ mm * H + (2 ^ mm - 1)) ∧
      m' 6 = ((x + 2 ^ v + (2 ^ (mm - 1) - 1) : ℕ) : ℤ)) ∧ Fr gRegs [] m m') (gCost N) := by
  obtain ⟨v, mm, H, hH, hmm, hxe⟩ := gosper_decomp x hx
  set o := 2 ^ mm * H + (2 ^ mm - 1) with ho
  have ho' : o = 2 ^ mm * (H + 1) - 1 := by
    have : 1 ≤ 2 ^ mm := Nat.one_le_two_pow; rw [ho, Nat.mul_succ]; omega
  have hopos : 1 ≤ o := by
    have : 2 ≤ 2 ^ mm := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ mm := Nat.pow_le_pow_right (by norm_num) hmm
    rw [ho]; omega
  have hv_le : 2 ^ v ≤ x := by rw [hxe]; exact Nat.le_mul_of_pos_right _ hopos
  have hmm_le : 2 ^ mm ≤ x + 1 := by
    have : 2 ^ mm ≤ o + 1 := by rw [ho]; have := Nat.one_le_two_pow (n := mm); omega
    have : o ≤ x := by rw [hxe]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hvN : v < N := by
    by_contra h
    have : 2 ^ N ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmN : mm ≤ N := by
    by_contra h
    have : 2 ^ (N + 1) ≤ 2 ^ mm := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  have hb3 : x + 2 ^ v + 2 ^ (mm - 1) ≤ Γ := by
    have : 2 ^ (mm - 1) ≤ 2 ^ mm := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- facts about the shifts
  have hx_div : ∀ j ≤ v, x / 2 ^ j = 2 ^ (v - j) * o := by
    intro j hj
    rw [hxe, show v = (v - j) + j by omega, pow_add, mul_comm (2 ^ (v - j)) (2 ^ j), mul_assoc,
      Nat.mul_div_cancel_left _ (by positivity)]
    congr 2; omega
  have hodd : o % 2 = 1 := by
    rw [ho']
    have : 2 ^ mm * (H + 1) = 2 * (2 ^ (mm - 1) * (H + 1)) := by
      rw [← mul_assoc, ← pow_succ']; congr 2; omega
    rw [this]; have : 0 < 2 ^ (mm - 1) * (H + 1) := by positivity
    omega
  have hx_even : ∀ j < v, x / 2 ^ j % 2 = 0 := by
    intro j hj
    rw [hx_div j hj.le]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) o)
  have hxv : x / 2 ^ v = o := by rw [hx_div v le_rfl]; simp
  have ho_div : ∀ j ≤ mm, o / 2 ^ j = 2 ^ (mm - j) * (H + 1) - 1 := by
    intro j hj
    rw [ho', show mm = j + (mm - j) by omega, pow_add, mul_assoc, sub_one_div _ _ (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    congr 3; omega
  have ho_odd : ∀ j < mm, o / 2 ^ j % 2 = 1 := by
    intro j hj
    rw [ho_div j hj.le]
    have : 2 ^ (mm - j) * (H + 1) = 2 * (2 ^ (mm - j - 1) * (H + 1)) := by
      rw [← mul_assoc, ← pow_succ']; congr 2; omega
    rw [this]; have : 0 < 2 ^ (mm - j - 1) * (H + 1) := by positivity
    omega
  have ho_mm : o / 2 ^ mm = H := by rw [ho_div mm le_rfl]; simp
  have hwl' : ∀ a : ℕ, a ≤ 4 * x + 8 → wordLen (a : ℤ) ≤ W := fun a ha => hwl _ (by simp; omega)
  -- prologue
  refine RQ.seq (rq_const (by norm_num) (hwl' 2 (by omega))) fun m1 ⟨e1, o1⟩ => ?_
  refine RQ.seq (rq_const (by norm_num) (hwl' 0 (by omega))) fun m2 ⟨e2, o2⟩ => ?_
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m3 ⟨e3, o3⟩ => ?_
  · rw [e2, o2 6 (by norm_num), o1 6 (by norm_num), h6]; simp; omega
  refine RQ.seq (rq_const (by norm_num) (hwl' 1 (by omega))) fun m4 ⟨e4, o4⟩ => ?_
  refine RQ.seq (rq_mod (by norm_num) (by norm_num) (by norm_num)) fun m5 ⟨e5, o5⟩ => ?_
  have g28 : m5 28 = (x : ℤ) := by
    rw [o5 28 (by norm_num), o4 28 (by norm_num), e3, e2, o2 6 (by norm_num), o1 6 (by norm_num), h6]; simp
  have g26 : m5 26 = 2 := by
    rw [o5 26 (by norm_num), o4 26 (by norm_num), o3 26 (by norm_num), o2 26 (by norm_num), e1]
  have g9 : m5 9 = 1 := by
    rw [o5 9 (by norm_num), o4 9 (by norm_num), o3 9 (by norm_num), o2 9 (by norm_num), o1 9 (by norm_num), h9]
  have g22 : m5 22 = ((x % 2 : ℕ) : ℤ) := by
    rw [e5, ← o5 28 (by norm_num), g28, ← o5 26 (by norm_num), g26]; push_cast; rfl
  refine RQ.seq (rq_sub (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun m6 ⟨e6, o6⟩ => ?_
  · rw [g9, g22]; omega
  have hF6 : Fr gRegs [] m m6 := (((((only1_fr (by simp [gRegs]) o1).trans (only1_fr (by simp [gRegs]) o2)).trans
    (only1_fr (by simp [gRegs]) o3)).trans (only1_fr (by simp [gRegs]) o4)).trans
    (only1_fr (by simp [gRegs]) o5)).trans (only1_fr (by simp [gRegs]) o6)
  let Inv1 : Mem → Prop := fun m' => ∃ j ≤ v, m' 28 = ((x / 2 ^ j : ℕ) : ℤ) ∧ m' 29 = ((2 ^ j : ℕ) : ℤ) ∧
    m' 23 = 1 - ((x / 2 ^ j % 2 : ℕ) : ℤ) ∧ m' 26 = 2 ∧ m' 9 = 1 ∧ m' 6 = x ∧ Fr gRegs [] m m'
  have hI1 : Inv1 m6 := by
    refine ⟨0, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hF6⟩
    · rw [o6 28 (by norm_num), g28]; simp
    · rw [o6 29 (by norm_num), o5 29 (by norm_num), e4]; simp
    · rw [e6, g9, g22]; simp
    · rw [o6 26 (by norm_num), g26]
    · rw [o6 9 (by norm_num), g9]
    · rw [o6 6 (by norm_num), o5 6 (by norm_num), o4 6 (by norm_num), o3 6 (by norm_num),
        o2 6 (by norm_num), o1 6 (by norm_num), h6]
  have hlog : ∀ j, Nat.log 2 (((2 ^ j : ℕ) : ℤ)).toNat = j := fun j => by
    rw [Int.toNat_natCast, Nat.log_pow (by norm_num)]
  refine RQ.seq (RQ.while (T := 1 + (1 + (1 + 1))) (by norm_num) N Inv1
    (fun m' => v - Nat.log 2 (m' 29).toNat) ?_ hI1 (by
      obtain ⟨j, _, _, h29, _⟩ := hI1; rw [h29, hlog]; omega)) fun m7 ⟨⟨j, hj, i28, i29, i23, i26, i9, i6, iF⟩, hexit⟩ => ?_
  · intro m' ⟨j, hj, i28, i29, i23, i26, i9, i6, iF⟩ hpos
    have hjv : j < v := by
      rcases Nat.lt_or_ge j v with h | h
      · exact h
      · have : j = v := by omega
        subst this; rw [hxv, hodd] at i23; rw [i23] at hpos; norm_num at hpos
    have hp2 : 2 ^ (j + 1) ≤ x := le_trans (Nat.pow_le_pow_right (by norm_num) hjv) hv_le
    refine RQ.seq (rq_div (by norm_num) (by norm_num) (by norm_num)) fun n1 ⟨f1, p1⟩ => ?_
    have f1' : n1 28 = ((x / 2 ^ (j + 1) : ℕ) : ℤ) := by
      rw [f1, i28, i26, div_two_pow_succ]; push_cast; rfl
    refine RQ.seq (rq_mul (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n2 ⟨f2, p2⟩ => ?_
    · rw [p1 29 (by norm_num), p1 26 (by norm_num), i29, i26, cast_pow2_mul, Int.natAbs_natCast]; omega
    have f2' : n2 29 = ((2 ^ (j + 1) : ℕ) : ℤ) := by
      rw [f2, p1 29 (by norm_num), p1 26 (by norm_num), i29, i26, cast_pow2_mul]
    refine RQ.seq (rq_mod (by norm_num) (by norm_num) (by norm_num)) fun n3 ⟨f3, p3⟩ => ?_
    have f3' : n3 22 = ((x / 2 ^ (j + 1) % 2 : ℕ) : ℤ) := by
      rw [f3, p2 28 (by norm_num), f1', p2 26 (by norm_num), p1 26 (by norm_num), i26]; push_cast; rfl
    refine RQ.mono (rq_sub (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) (fun n4 ⟨f4, p4⟩ => ?_) le_rfl
    · rw [p3 9 (by norm_num), p2 9 (by norm_num), p1 9 (by norm_num), i9, f3']; omega
    have hF : Fr gRegs [] m' n4 := (((only1_fr (by simp [gRegs]) p1).trans (only1_fr (by simp [gRegs]) p2)).trans
      (only1_fr (by simp [gRegs]) p3)).trans (only1_fr (by simp [gRegs]) p4)
    refine ⟨⟨j + 1, hjv, ?_, ?_, ?_, ?_, ?_, ?_, iF.trans hF⟩, ?_⟩
    · rw [p4 28 (by norm_num), p3 28 (by norm_num), p2 28 (by norm_num), f1']
    · rw [p4 29 (by norm_num), p3 29 (by norm_num), f2']
    · rw [f4, p3 9 (by norm_num), p2 9 (by norm_num), p1 9 (by norm_num), i9, f3']
    · rw [p4 26 (by norm_num), p3 26 (by norm_num), p2 26 (by norm_num), p1 26 (by norm_num), i26]
    · rw [p4 9 (by norm_num), p3 9 (by norm_num), p2 9 (by norm_num), p1 9 (by norm_num), i9]
    · rw [p4 6 (by norm_num), p3 6 (by norm_num), p2 6 (by norm_num), p1 6 (by norm_num), i6]
    · rw [p4 29 (by norm_num), p3 29 (by norm_num), f2', i29, hlog, hlog]; omega
  -- after loop 1: j = v
  have hjv : j = v := by
    by_contra hne
    have := hx_even j (by omega)
    rw [i23, this] at hexit; norm_num at hexit
  rw [hjv, hxv] at i28
  rw [hjv] at i29
  refine RQ.seq (rq_const (by norm_num) (hwl' 1 (by omega))) fun m8 ⟨e8, o8⟩ => ?_
  refine RQ.seq (rq_mod (by norm_num) (by norm_num) (by norm_num)) fun m9 ⟨e9, o9⟩ => ?_
  have hF9 : Fr gRegs [] m m9 := (iF.trans (only1_fr (by simp [gRegs]) o8)).trans (only1_fr (by simp [gRegs]) o9)
  let Inv2 : Mem → Prop := fun m' => ∃ j ≤ mm, m' 28 = ((o / 2 ^ j : ℕ) : ℤ) ∧ m' 25 = ((2 ^ j : ℕ) : ℤ) ∧
    m' 22 = ((o / 2 ^ j % 2 : ℕ) : ℤ) ∧ m' 26 = 2 ∧ m' 9 = 1 ∧ m' 6 = x ∧ m' 29 = ((2 ^ v : ℕ) : ℤ) ∧
    Fr gRegs [] m m'
  have hI2 : Inv2 m9 := by
    refine ⟨0, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF9⟩
    · rw [o9 28 (by norm_num), o8 28 (by norm_num), i28]; simp
    · rw [o9 25 (by norm_num), e8]; simp
    · rw [e9, o8 28 (by norm_num), o8 26 (by norm_num), i28, i26]; simp
    · rw [o9 26 (by norm_num), o8 26 (by norm_num), i26]
    · rw [o9 9 (by norm_num), o8 9 (by norm_num), i9]
    · rw [o9 6 (by norm_num), o8 6 (by norm_num), i6]
    · rw [o9 29 (by norm_num), o8 29 (by norm_num), i29]
  refine RQ.seq (RQ.while (T := 1 + (1 + 1)) (by norm_num) N Inv2
    (fun m' => mm - Nat.log 2 (m' 25).toNat) ?_ hI2 (by
      obtain ⟨j, _, _, h25, _⟩ := hI2; rw [h25, hlog]; omega))
    fun m10 ⟨⟨j, hj, k28, k25, k22, k26, k9, k6, k29, kF⟩, hexit2⟩ => ?_
  · intro m' ⟨j, hj, i28, i25, i22, i26, i9, i6, i29, iF⟩ hpos
    have hjm : j < mm := by
      rcases Nat.lt_or_ge j mm with h | h
      · exact h
      · have : j = mm := by omega
        subst this; rw [ho_mm] at i22; rw [i22, hH] at hpos; norm_num at hpos
    have hp2 : 2 ^ (j + 1) ≤ x + 1 := le_trans (Nat.pow_le_pow_right (by norm_num) hjm) hmm_le
    refine RQ.seq (rq_div (by norm_num) (by norm_num) (by norm_num)) fun n1 ⟨f1, p1⟩ => ?_
    have f1' : n1 28 = ((o / 2 ^ (j + 1) : ℕ) : ℤ) := by
      rw [f1, i28, i26, div_two_pow_succ]; push_cast; rfl
    refine RQ.seq (rq_mul (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n2 ⟨f2, p2⟩ => ?_
    · rw [p1 25 (by norm_num), p1 26 (by norm_num), i25, i26, cast_pow2_mul, Int.natAbs_natCast]; omega
    have f2' : n2 25 = ((2 ^ (j + 1) : ℕ) : ℤ) := by
      rw [f2, p1 25 (by norm_num), p1 26 (by norm_num), i25, i26, cast_pow2_mul]
    refine RQ.mono (rq_mod (by norm_num) (by norm_num) (by norm_num)) (fun n3 ⟨f3, p3⟩ => ?_) le_rfl
    have hF : Fr gRegs [] m' n3 := ((only1_fr (by simp [gRegs]) p1).trans (only1_fr (by simp [gRegs]) p2)).trans
      (only1_fr (by simp [gRegs]) p3)
    refine ⟨⟨j + 1, hjm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, iF.trans hF⟩, ?_⟩
    · rw [p3 28 (by norm_num), p2 28 (by norm_num), f1']
    · rw [p3 25 (by norm_num), f2']
    · rw [f3, p2 28 (by norm_num), f1', p2 26 (by norm_num), p1 26 (by norm_num), i26]; push_cast; rfl
    · rw [p3 26 (by norm_num), p2 26 (by norm_num), p1 26 (by norm_num), i26]
    · rw [p3 9 (by norm_num), p2 9 (by norm_num), p1 9 (by norm_num), i9]
    · rw [p3 6 (by norm_num), p2 6 (by norm_num), p1 6 (by norm_num), i6]
    · rw [p3 29 (by norm_num), p2 29 (by norm_num), p1 29 (by norm_num), i29]
    · rw [p3 25 (by norm_num), f2', i25, hlog, hlog]; omega
  have hjm : j = mm := by
    by_contra hne
    have := ho_odd j (by omega)
    rw [k22, this] at hexit2; norm_num at hexit2
  rw [hjm] at k25
  have hm1 : 2 ^ mm = 2 * 2 ^ (mm - 1) := by rw [← pow_succ']; congr 1; omega
  refine RQ.seq (rq_div (by norm_num) (by norm_num) (by norm_num)) fun n1 ⟨f1, p1⟩ => ?_
  have f1' : n1 25 = ((2 ^ (mm - 1) : ℕ) : ℤ) := by rw [f1, k25, k26, hm1]; push_cast; simp
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n2 ⟨f2, p2⟩ => ?_
  · rw [p1 6 (by norm_num), p1 29 (by norm_num), k6, k29, ← Nat.cast_add, Int.natAbs_natCast]; omega
  have f2' : n2 6 = ((x + 2 ^ v : ℕ) : ℤ) := by
    rw [f2, p1 6 (by norm_num), p1 29 (by norm_num), k6, k29]; push_cast; ring
  have hmm1 : 2 ^ (mm - 1) ≤ x + 1 := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hmm_le
  refine RQ.seq (rq_add (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) fun n3 ⟨f3, p3⟩ => ?_
  · rw [f2', p2 25 (by norm_num), f1', ← Nat.cast_add, Int.natAbs_natCast]; omega
  have f3' : n3 6 = ((x + 2 ^ v + 2 ^ (mm - 1) : ℕ) : ℤ) := by
    rw [f3, f2', p2 25 (by norm_num), f1']; push_cast; ring
  have g9 : n3 9 = 1 := by rw [p3 9 (by norm_num), p2 9 (by norm_num), p1 9 (by norm_num), k9]
  refine RQ.mono (rq_sub (by norm_num) (by norm_num) (by norm_num) (hwl _ ?_)) (fun n4 ⟨f4, p4⟩ => ?_) le_rfl
  · rw [f3', g9]; exact natAbs_sub_one_le hb3 (le_trans Nat.one_le_two_pow (Nat.le_add_left _ _))
  refine ⟨⟨v, mm, H, hH, hmm, hxe, ?_⟩, kF.trans ((((only1_fr (by simp [gRegs]) p1).trans
    (only1_fr (by simp [gRegs]) p2)).trans (only1_fr (by simp [gRegs]) p3)).trans (only1_fr (by simp [gRegs]) p4))⟩
  rw [f4, f3', g9]
  have e : x + 2 ^ v + (2 ^ (mm - 1) - 1) + 1 = x + 2 ^ v + 2 ^ (mm - 1) := by
    rw [Nat.add_assoc, Nat.sub_add_cancel Nat.one_le_two_pow]
  rw [← e]; push_cast; ring

end SubsetSumPartialMatch.SubsetSum.C32


