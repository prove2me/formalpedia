-- Prove2me | Definitions.hex_24.hex_23.Def_IMCEPTAS_DpC
-- name    : IMCEPTAS_DpC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:37:55.06492+00:00
-- url     : https://prove2.me/theorems/2423b6af-9269-5948-8dfd-98afbf797af0
-- title:
--   EPTAS for interval Max-Cut: dynamic program III (x-enumeration)
-- statement:
--   The dynamic program of Section 5 of the source for the program of Theorem 1.1, part 3: the recursive enumeration of the boundary vectors $x$ of a cell (one table row per vector, indexed by the mixed-radix index), with correctness and cost proofs.
--
--   This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_e1.hex_70.Def_IMCEPTAS_DpB

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F5

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

variable {n : ℕ}

theorem idxOf_app (S : Setup n) (γ : ℝ) (x : Fin n → ℕ) :
    ∀ l1 l2 : List (Fin n), idxOf S γ (l1 ++ l2) x =
      idxOf S γ l1 x + (l1.map (fun g => (Dset S γ g).card)).prod * idxOf S γ l2 x
  | [], l2 => by simp [idxOf]
  | g :: l1, l2 => by
    simp only [List.cons_append, idxOf, List.map_cons, List.prod_cons]
    rw [idxOf_app S γ x l1 l2]; ring

theorem idxOf_congr (S : Setup n) (γ : ℝ) (x x' : Fin n → ℕ) :
    ∀ L : List (Fin n), (∀ g ∈ L, x g = x' g) → idxOf S γ L x = idxOf S γ L x'
  | [], _ => rfl
  | g :: L, h => by
    simp only [idxOf]
    rw [h g (by simp), idxOf_congr S γ x x' L (fun g' hg' => h g' (by simp [hg']))]

noncomputable def prX (S : Setup n) (γ : ℝ) (C i : ℕ) : ℕ :=
  (((recList S C).take i).map (fun g => (Dset S γ g).card)).prod

noncomputable def radX (S : Setup n) (γ : ℝ) (C i : ℕ) : List ℕ :=
  (((recList S C).take i).map (fun g => (Dset S γ g).card)).reverse

noncomputable def Tx0 (S : Setup n) (b C : ℕ) (γ : ℝ) : ℕ :=
  costR (radY S γ C 0) (Tbot S b C) + 20 * (W S C + 1) + 50

def FrX (m m' : ℕ → ℤ) (lo hi : ℕ) (Lg : List (Fin n)) : Prop :=
  ∀ a, (a < lo ∨ hi ≤ a) → (∀ g ∈ Lg, a ≠ vb n 16 + g ∧ a ≠ vb n 17 + g) → m' a = m a

structure XCx (lim : Limits) (n K b p q d0 : ℕ) (S : Setup n) (C : ℕ) (mem : ℕ → ℤ)
    (xv : Fin n → ℕ) (i : ℕ) : Prop where
  ok : Ok lim n K b p q d0
  hb : S.b = b
  hθ : S.θ < 2 * bigM n
  fa : DPFacts S (gam p q)
  sp : tbl0 n K b + tableTotal S (gam p q) ≤ lim.space
  C1 : 1 ≤ C
  CK : C < K
  hx : ∀ g ∈ (recList S C).drop i, mem (vb n 16 + g) = xv g ∧
    mem (vb n 17 + g) = ddig S (gam p q) g (xv g) ∧ xv g ∈ Dset S (gam p q) g

def iX : ℕ := 18

def bodyXL : Stmt :=
  .seq (.set 17 (.op .mul (.var 16) (.var 14)))
  (.seq (.ite (.lt (.var 15) (.var 17)) (.set 17 (.var 15)) .skip)
  (.seq (.store (.op .add (vbE 16) (.var 12)) (.var 17))
  (.seq (.store (.op .add (vbE 17) (.var 12)) (.var 16))
  (.seq (.call iX [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .op .sub (.var 6) (.const 1),
      .op .add (.op .mul (.var 7) (.var 13)) (.var 16), .var 8, .var 9] 18)
   (.set 11 (.op .add (.var 11) (.var 18)))))))

def leafX : Stmt :=
  .seq (.set 10 (.op .add (.var 8) (.op .mul (.var 7) (.op .add (.var 9) (.const 1)))))
  (.seq (forL 11 (.const 0) (.op .add (.var 9) (.const 1))
    (.store (.op .add (.var 10) (.var 11)) (.op .sub (.const 0) (.const 1))))
  (.seq (.call iY [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .const 0, .const 0, .var 10,
      .var 9] 12)
   (.set 0 (.const 1))))

def bodyX : Stmt :=
  .ite (.eq (.var 6) (.const 0)) leafX
    (.seq (.set 12 (.load (.op .add (vbE 19) (.op .sub (.var 6) (.const 1)))))
    (.seq (.set 13 (.load (.op .add (vbE 15) (.var 12))))
    (.seq (.set 14 (.load (.op .add (vbE 14) (.var 12))))
    (.seq (.set 15 (.load (.op .add (vbE 13) (.var 12))))
    (.seq (.set 11 (.const 0))
    (.seq (forL 16 (.const 0) (.var 13) bodyXL)
     (.set 0 (.var 11))))))))

def XSpec (lim : Limits) (P : Program) (d K b p q d0 : ℕ) (S : Setup n) (C i tb Wc : ℕ) : Prop :=
  ∀ (mem : ℕ → ℤ) (xv : Fin n → ℕ) (acc : ℕ),
    XCx lim n K b p q d0 S C mem xv i → CellEnv mem n K b S p q C tb →
    acc = idxOf S (gam p q) ((recList S C).drop i) xv →
    Ends lim P d bodyX ⟨frame [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), (i : ℤ),
      (acc : ℤ), (tb : ℤ), (Wc : ℤ)], mem⟩
      (costR (radX S (gam p q) C i) (Tx0 S b C (gam p q)))
      (fun σ' => σ'.loc 0 = prX S (gam p q) C i ∧
        (∀ x : Fin n → ℕ, IsBoundary S (gam p q) C x →
          (∀ g ∈ (recList S C).drop i, x g = xv g) → ∀ t ≤ Wc,
          σ'.mem (tb + tidx S (gam p q) C x * (Wc + 1) + t) = enc (F S (gam p q) C x t)) ∧
        FrX mem σ'.mem (tb + acc * prX S (gam p q) C i * (Wc + 1))
          (tb + (acc + 1) * prX S (gam p q) C i * (Wc + 1))
          (ownList S C ++ (recList S C).take i))

theorem enc_F_eq (S : Setup n) (p q : ℕ) (hp : 0 < p) (hpq : p < q) (hb : 4 ≤ S.b)
    (hθ : S.θ < 2 * bigM n) (C : ℕ) (hC : IsCell n C) (xv : Fin n → ℕ)
    (hx : IsBoundary S (gam p q) C xv) (t : ℕ) (ht : t ≤ W S C) :
    encM (⊥ ⊔ (Ypre S (gam p q) C 0 xv).sup (fun y => Gy S (gam p q) C xv y t)) =
      enc (F S (gam p q) C xv t) := by
  obtain ⟨g0, g1⟩ := gam_pos p q hp hpq
  rw [bot_sup_eq, Ypre_zero, ← F_eq_Gy S (gam p q) hb hθ g0 g1 C hC xv hx t ht]
  exact encM_eq_enc _ (fun v hv => (F_bounds S (gam p q) C xv hx t v hv).1)

set_option maxHeartbeats 1000000 in
theorem X_base {lim : Limits} {P : Program} (hY : P[iY]? = some bodyY)
    (hB : P[iBot]? = some bodyBot) (hLoc : SpecLocG P)
    (hH : SpecHornerG P) (hS : P[iSum]? = some bodySum) (hP0 : P[iT0]? = some bodyT0)
    (hP1 : P[iT1]? = some bodyT1) {d K b p q d0 : ℕ} {S : Setup n} {C tb Wc : ℕ}
    (hWc : Wc = W S C) (htb : tbl0 n K b ≤ tb)
    (hsp : tb + nRows S (gam p q) C * (Wc + 1) ≤ lim.space)
    (hd : d + (ownList S C).length + 3 < lim.depth) :
    XSpec lim P d K b p q d0 S C 0 tb Wc := by
  intro mem xv acc cx env hacc
  set γ := gam p q with hγ
  set L := recList S C with hL
  have hok := cx.ok
  have hW := wordOk_of_ok hok
  have hWl := hW.lin
  have hspZ : (0 : ℤ) ≤ lim.space := by positivity
  have hcell : IsCell n C := ⟨cx.C1, by have := hok.hK; have := cx.CK; omega⟩
  have hb4 : 4 ≤ S.b := by rw [cx.hb]; exact hok.hb
  have hxB : IsBoundary S γ C xv := fun g hg =>
    (cx.hx g (by rw [List.drop_zero]; exact (mem_sort' _ _).2 hg)).2.2
  have hacc' : acc = tidx S γ C xv := by rw [hacc, List.drop_zero]; rfl
  have hlt : acc < nRows S γ C := hacc' ▸ tidx_lt S γ C xv hxB
  have hpr : prX S γ C 0 = 1 := by simp [prX]
  have hWn : Wc ≤ n := hWc ▸ W_le' S C
  set row := tb + acc * (Wc + 1) with hrowd
  have hA : (acc + 1) * (Wc + 1) ≤ nRows S γ C * (Wc + 1) := Nat.mul_le_mul_right _ hlt
  have hrow : row + Wc < lim.space := by
    have : row + Wc + 1 = tb + (acc + 1) * (Wc + 1) := by rw [hrowd]; ring
    omega
  have hrowZ : ((row + Wc : ℕ) : ℤ) < lim.space := by exact_mod_cast hrow
  have hrowZ' : ((tb + acc * (Wc + 1) + Wc : ℕ) : ℤ) < lim.space := by exact_mod_cast hrow
  push_cast at hrowZ hrowZ'
  have hpos : (0 : ℤ) ≤ (acc : ℤ) * ((Wc : ℤ) + 1) := by positivity
  simp only [radX, List.take_zero, List.map_nil, List.reverse_nil, costR, hpr, Nat.mul_one]
  set σ0 : State := ⟨frame [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), ((0 : ℕ) : ℤ),
      (acc : ℤ), (tb : ℤ), (Wc : ℤ)], mem⟩ with hσ0
  unfold bodyX
  refine Ends.iteL (by simp [Cond.Safe]; omega) (by simp [Cond.cost]) ?_ ?_
  swap
  · intro h; exfalso; apply h; simp [Cond.Holds, hσ0, frame]
  intro _
  unfold leafX
  refine Ends.setB ⟨trivial, ⟨trivial, ⟨trivial, by simp; omega, ?_⟩, ?_⟩, ?_⟩ (by simp) ?_
  · simp [hσ0, frame, abs_le]; constructor <;> omega
  · simp only [Expr.val, Op.eval, hσ0, frame]; simp [-abs_mul]; rw [abs_le]; constructor <;> linarith
  · simp only [Expr.val, Op.eval, hσ0, frame]; simp [-abs_mul]; rw [abs_le]; constructor <;> linarith
  have v10 : (Expr.op .add (.var 8) (.op .mul (.var 7) (.op .add (.var 9) (.const 1)))).val σ0 =
      (row : ℤ) := by simp [hσ0, frame, hrowd]
  rw [v10]
  set σ1 := σ0.setv 10 (row : ℤ) with hσ1
  have l1 : ∀ x, x ≤ 9 → σ1.loc x = σ0.loc x := fun x hx => by
    simp [hσ1, Function.update_of_ne (show x ≠ 10 by omega)]
  have hYS := Y_spec (p := p) (q := q) (d0 := d0) (xv := xv) hY hB hLoc hH hS hP0 hP1 hWc htb
    (show tb ≤ row by omega) hrow (ownList S C).length (d + 1) le_rfl (by omega)
  rw [Nat.sub_self] at hYS
  refine Ends.forB (x := 11) 0 (Wc + 1) 7
    (fun j σ => (∀ x, x ≤ 10 → σ.loc x = σ1.loc x) ∧ σ.loc 11 = j ∧
      (∀ t < j, σ.mem (row + t) = -1) ∧ ∀ a, (a < row ∨ row + j ≤ a) → σ.mem a = mem a)
    (by show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; omega) (by simp) (Nat.zero_le _)
    (by push_cast; omega) ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => by simp [Function.update_of_ne (show x ≠ 11 by omega)], by simp,
      fun t ht => by omega, fun a _ => by simp [hσ1, hσ0]⟩
  · rintro j σ - hj ⟨hl, h11, -, -⟩
    refine ⟨h11, ⟨trivial, ?_, ?_⟩, ?_⟩
    · show ((1 : ℕ) : ℤ) ≤ lim.word; push_cast; omega
    · simp only [Expr.val, Op.eval, hl 9 (by norm_num), l1 9 (by norm_num)]
      simp [hσ0, frame, abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, hl 9 (by norm_num), l1 9 (by norm_num)]
      simp [hσ0, frame]
  · rintro j σ - hj ⟨hl, h11, hr, hf⟩
    have h10 : σ.loc 10 = row := by rw [hl 10 le_rfl]; simp [hσ1]
    have hjr : row + j < lim.space := by omega
    have hjrZ : ((row + j : ℕ) : ℤ) < lim.space := by exact_mod_cast hjr
    push_cast at hjrZ
    refine Ends.store' ⟨trivial, trivial, ?_⟩ ⟨by simp; omega, by simp; omega, by simp; omega⟩
      ?_ (by simp) ?_
    · simp only [Expr.val, Op.eval, h10, h11, abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, h10, h11, Limits.Addr]; constructor <;> omega
    · simp only [Expr.val, Op.eval, h10, h11, State.setm_loc, State.setm_mem, State.setv_loc,
        State.setv_mem]
      have ha : ((row : ℤ) + (j : ℤ)).toNat = row + j := by omega
      rw [ha]
      refine ⟨trivial, fun x hx => ?_, by simp, fun t ht => ?_, fun a ha' => ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hl x hx
      · by_cases htj : t = j
        · subst htj; simp
        · rw [Function.update_of_ne (by omega)]; exact hr t (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hf a (by omega)
  · simp only [Expr.cost, forOv, Tx0, Cond.cost, ← hWc]; omega
  · rintro σ ⟨hl, h11, hr, hf⟩
    have hK := hok.hK
    have m0 : ∀ x, x ≤ 9 → σ.loc x = σ0.loc x := fun x hx =>
      (hl x (by omega)).trans (l1 x hx)
    have hlow : ∀ a, a < tbl0 n K b → σ.mem a = mem a := fun a ha => hf a (Or.inl (by omega))
    have env' : CellEnv σ.mem n K b S p q C tb :=
      CellEnv.mono env hK cx.C1 cx.CK htb (fun a ha => hf a (Or.inl (by
        rcases ha with ha | ha
        · have : vb n 16 < tbl0 n K b := by unfold vb tbl0 upB; omega
          omega
        · omega)))
    have cy : YCx lim n K b p q d0 S C σ.mem xv xv 0 := by
      refine ⟨hok, cx.hb, cx.hθ, cx.fa, cx.sp, cx.C1, cx.CK, fun g hg => ?_, fun g hg => by simp at hg⟩
      rw [hlow _ (a16_lt K b g), hlow _ (a17_lt K b g)]
      exact cx.hx g (by rw [List.drop_zero]; exact (mem_sort' _ _).2 hg)
    refine Ends.callG (R := fun m _ => (∀ t ≤ Wc, m (row + t) = encM (⊥ ⊔
        (Ypre S γ C 0 xv).sup (fun y => Gy S γ C xv y t))) ∧
        FrY σ.mem m row Wc ((ownList S C).drop 0))
      (T₁ := costR (radY S γ C 0) (Tbot S b C))
      (vals := [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ),
        (row : ℤ), (Wc : ℤ)]) ?_ ?_ hY (by omega) ?_ ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact trivial | (show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; omega)
    · simp only [List.map_cons, List.map_nil, Expr.val, m0 0 (by norm_num), m0 1 (by norm_num),
        m0 2 (by norm_num), m0 3 (by norm_num), m0 4 (by norm_num), m0 5 (by norm_num),
        m0 9 (by norm_num), hl 10 le_rfl]
      simp [hσ0, hσ1, frame]
    · simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, forOv, Tx0,
        Cond.cost, ← hWc]
      omega
    · exact Ends.mono (hYS σ.mem xv 0 (fun _ => ⊥) cy env' (by simp)
        (fun t ht => by rw [hr t (by omega), encM_bot])) le_rfl (fun σ' h => h)
    · rintro σ'' hfr ⟨e1, e2⟩
      refine Ends.setL (by show ((1 : ℕ) : ℤ) ≤ lim.word; push_cast; omega) (by
        simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil, forOv, Tx0,
          Cond.cost, ← hWc]
        omega) ?_
      refine ⟨by simp, fun x hx hxv t ht => ?_, fun a ha hLg => ?_⟩
      · simp only [State.setv_mem]
        have hti : tidx S γ C x = acc := by
          rw [hacc', tidx, tidx]
          exact idxOf_congr S γ x xv _ (fun g hg => hxv g (by rw [List.drop_zero]; exact hg))
        have hFx : F S γ C x t = F S γ C xv t := F_congr S γ C x xv (fun g hg =>
          hxv g (by rw [List.drop_zero]; exact (mem_sort' _ _).2 hg)) t
        rw [hti, hFx, e1 t ht]
        exact enc_F_eq S p q hok.hp hok.hpq hb4 cx.hθ C hcell xv hxB t (hWc ▸ ht)
      · simp only [State.setv_mem]
        have hLg' : ∀ g ∈ (ownList S C).drop 0, a ≠ vb n 16 + g ∧ a ≠ vb n 17 + g := by
          intro g hg; rw [List.drop_zero] at hg; exact hLg g (List.mem_append_left _ hg)
        rw [e2 a (by
          rcases ha with ha | ha
          · left; omega
          · right; have : (acc + 1) * (Wc + 1) = acc * (Wc + 1) + Wc + 1 := by ring
            omega) hLg']
        exact hf a (by
          rcases ha with ha | ha
          · left; omega
          · right; have : (acc + 1) * (Wc + 1) = acc * (Wc + 1) + Wc + 1 := by ring
            omega)

noncomputable def qX (S : Setup n) (γ : ℝ) (C i : ℕ) : ℕ :=
  (((recList S C).drop i).map (fun g => (Dset S γ g).card)).prod

theorem nRows_eq (S : Setup n) (γ : ℝ) (C i : ℕ) : nRows S γ C = prX S γ C i * qX S γ C i := by
  unfold nRows prX qX
  rw [← List.prod_append, ← List.map_append, List.take_append_drop]

theorem prX_succ (S : Setup n) (γ : ℝ) (C i : ℕ) (hi : i < (recList S C).length) :
    prX S γ C (i + 1) = prX S γ C i * (Dset S γ ((recList S C)[i])).card := by
  unfold prX
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

theorem qX_cons (S : Setup n) (γ : ℝ) (C i : ℕ) (hi : i < (recList S C).length) :
    qX S γ C i = (Dset S γ ((recList S C)[i])).card * qX S γ C (i + 1) := by
  unfold qX; rw [List.drop_eq_getElem_cons hi]; simp only [List.map_cons, List.prod_cons]

theorem prX_pos (S : Setup n) (γ : ℝ) (C i : ℕ) : 1 ≤ prX S γ C i := prod_pos S γ _

theorem qX_pos (S : Setup n) (γ : ℝ) (C i : ℕ) : 1 ≤ qX S γ C i := prod_pos S γ _

theorem idxOf_drop_cons (S : Setup n) (γ : ℝ) (C i : ℕ) (hi : i < (recList S C).length)
    (x : Fin n → ℕ) : idxOf S γ ((recList S C).drop i) x =
      ddig S γ ((recList S C)[i]) (x ((recList S C)[i])) +
        (Dset S γ ((recList S C)[i])).card * idxOf S γ ((recList S C).drop (i + 1)) x := by
  rw [List.drop_eq_getElem_cons hi]; rfl

theorem tidx_split (S : Setup n) (γ : ℝ) (C i : ℕ) (x : Fin n → ℕ) :
    tidx S γ C x = idxOf S γ ((recList S C).take i) x +
      prX S γ C i * idxOf S γ ((recList S C).drop i) x := by
  unfold tidx prX
  conv_lhs => rw [← List.take_append_drop i (recList S C)]
  rw [idxOf_app]

theorem idx_take_lt (S : Setup n) (γ : ℝ) (C i : ℕ) (x : Fin n → ℕ)
    (hx : IsBoundary S γ C x) : idxOf S γ ((recList S C).take i) x < prX S γ C i :=
  idxOf_lt' S γ x _ (fun g hg => hx g ((mem_sort' _ _).1 (List.mem_of_mem_take hg)))

theorem idx_drop_lt (S : Setup n) (γ : ℝ) (C i : ℕ) (x : Fin n → ℕ)
    (hx : ∀ g ∈ (recList S C).drop i, x g ∈ Dset S γ g) :
    idxOf S γ ((recList S C).drop i) x < qX S γ C i :=
  idxOf_lt' S γ x _ hx

theorem row_in_block (P W idx a t : ℕ) (h1 : idx < P) (ht : t ≤ W) :
    a * P * (W + 1) ≤ (idx + P * a) * (W + 1) + t ∧
      (idx + P * a) * (W + 1) + t < (a + 1) * P * (W + 1) := by
  constructor
  · have : a * P * (W + 1) ≤ (idx + P * a) * (W + 1) :=
      Nat.mul_le_mul_right _ (by rw [mul_comm a P]; omega)
    omega
  · have h2 : (idx + 1 + P * a) * (W + 1) ≤ (a + 1) * P * (W + 1) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    have : (idx + 1 + P * a) * (W + 1) = (idx + P * a) * (W + 1) + W + 1 := by ring
    omega

theorem FrX.trans {m0 m1 m2 : ℕ → ℤ} {lo hi lo' hi' : ℕ} {L1 L2 : List (Fin n)}
    (h1 : FrX m0 m1 lo hi L1) (h2 : FrX m1 m2 lo' hi' L2) (hlo : lo ≤ lo') (hhi : hi' ≤ hi)
    (hsub : ∀ g ∈ L2, g ∈ L1) : FrX m0 m2 lo hi L1 := fun a ha hL =>
  (h2 a (by omega) (fun g hg => hL g (hsub g hg))).trans (h1 a ha hL)

theorem FrX.upd {m0 m : ℕ → ℤ} {lo hi : ℕ} {L : List (Fin n)} (h : FrX m0 m lo hi L)
    {g : Fin n} (hg : g ∈ L) (v w : ℤ) :
    FrX m0 (Function.update (Function.update m (vb n 16 + g) v) (vb n 17 + g) w) lo hi L :=
  fun a ha hL => by
    obtain ⟨h1, h2⟩ := hL g hg
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
    exact h a ha hL

theorem FrX.val {mem m : ℕ → ℤ} {K b lo hi : ℕ} {L : List (Fin n)}
    (h : FrX mem m lo hi L) (hlo : tbl0 n K b ≤ lo) {g : Fin n}
    (hg : g ∉ L) : m (vb n 16 + g) = mem (vb n 16 + g) ∧ m (vb n 17 + g) = mem (vb n 17 + g) := by
  have h16 := a16_lt K b g
  have h17 := a17_lt K b g
  refine ⟨h _ (Or.inl (by omega)) (fun g' hg' => ⟨fun e => hg (a16_inj e ▸ hg'), a16_ne_a17 _ _⟩),
    h _ (Or.inl (by omega)) (fun g' hg' => ⟨fun e => (a16_ne_a17 _ _ e.symm), fun e => hg (a17_inj e ▸ hg')⟩)⟩

theorem FrX.env {mem m : ℕ → ℤ} {K b p q C tb lo hi : ℕ} {S : Setup n} {L : List (Fin n)}
    (h : FrX mem m lo hi L) (env : CellEnv mem n K b S p q C tb) (hK : K = 8 * bigM n)
    (hC : 1 ≤ C) (hCK : C < K) (htb : tbl0 n K b ≤ tb) (htlo : tb ≤ lo) :
    CellEnv m n K b S p q C tb := by
  refine CellEnv.mono env hK hC hCK htb (fun a ha => h a (Or.inl (by
    rcases ha with ha | ha
    · have : vb n 16 < tbl0 n K b := by unfold vb tbl0 upB; omega
      omega
    · omega)) (fun g _ => ⟨?_, ?_⟩))
  · have := g.isLt
    rcases ha with ha | ha
    · omega
    · unfold vb at ha ⊢; intro h; nlinarith
  · have := g.isLt
    rcases ha with ha | ha
    · unfold vb at ha ⊢; omega
    · unfold vb at ha ⊢; intro h; nlinarith

def RowsX (m : ℕ → ℤ) (S : Setup n) (γ : ℝ) (C i tb Wc : ℕ) (hi : i < (recList S C).length)
    (xv : Fin n → ℕ) (dd : ℕ) : Prop :=
  ∀ x : Fin n → ℕ, IsBoundary S γ C x → (∀ g ∈ (recList S C).drop (i + 1), x g = xv g) →
    ddig S γ ((recList S C)[i]) (x ((recList S C)[i])) < dd → ∀ t ≤ Wc,
    m (tb + tidx S γ C x * (Wc + 1) + t) = enc (F S γ C x t)

theorem X_rows {S : Setup n} {C i tb Wc acc dd K b : ℕ} {γ : ℝ} (hi : i < (recList S C).length)
    {xv : Fin n → ℕ} {m m2 m3 : ℕ → ℤ} (htb : tbl0 n K b ≤ tb)
    (hacc : acc = idxOf S γ ((recList S C).drop (i + 1)) xv)
    (hrw : RowsX m S γ C i tb Wc hi xv dd)
    (hm2 : ∀ a, tbl0 n K b ≤ a → m2 a = m a)
    (e2 : ∀ x : Fin n → ℕ, IsBoundary S γ C x → (∀ g' ∈ (recList S C).drop i,
      x g' = Function.update xv ((recList S C)[i]) (dval S γ ((recList S C)[i]) dd) g') →
      ∀ t ≤ Wc, m3 (tb + tidx S γ C x * (Wc + 1) + t) = enc (F S γ C x t))
    (e3 : ∀ a, a < tb + (acc * (Dset S γ ((recList S C)[i])).card + dd) * prX S γ C i * (Wc + 1) →
      tbl0 n K b ≤ a → m3 a = m2 a) :
    RowsX m3 S γ C i tb Wc hi xv (dd + 1) := by
  intro x hx hxv hlt t ht
  have hgrec : (recList S C)[i] ∈ recent S C := (mem_sort' _ _).1 (List.getElem_mem hi)
  have hxg := hx _ hgrec
  have hnd : (recList S C).Nodup := nodup_sort' _
  have hgdrop : (recList S C)[i] ∉ (recList S C).drop (i + 1) := by
    intro h
    have : (recList S C)[i] ∈ (recList S C).take (i + 1) := by
      have e : ((recList S C).take (i + 1))[i]'(by simp; omega) = (recList S C)[i] := by simp
      exact e ▸ List.getElem_mem _
    exact take_drop_disj _ hnd (i + 1) _ this h
  by_cases hdx : ddig S γ ((recList S C)[i]) (x ((recList S C)[i])) = dd
  · apply e2 x hx _ t ht
    intro g' hg'
    rw [List.drop_eq_getElem_cons hi, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · rw [Function.update_self, ← hdx, dval_ddig S γ hxg]
    · rw [Function.update_of_ne (fun (e : g' = (recList S C)[i]) => hgdrop (e ▸ hg'))]
      exact hxv g' hg'
  · have hlt' : ddig S γ ((recList S C)[i]) (x ((recList S C)[i])) < dd := by omega
    have hsplit := tidx_split S γ C i x
    have hd2 := idxOf_drop_cons S γ C i hi x
    have hcg : idxOf S γ ((recList S C).drop (i + 1)) x = acc := by
      rw [hacc]; exact idxOf_congr S γ x xv _ hxv
    rw [hcg] at hd2
    rw [hd2] at hsplit
    have hidx := idx_take_lt S γ C i x hx
    set a := ddig S γ ((recList S C)[i]) (x ((recList S C)[i])) +
      (Dset S γ ((recList S C)[i])).card * acc with ha
    set P := prX S γ C i with hP
    set c := (Dset S γ ((recList S C)[i])).card with hc
    obtain ⟨-, bhi⟩ := row_in_block P Wc (idxOf S γ ((recList S C).take i) x) a t hidx ht
    have h3 : (a + 1) * P * (Wc + 1) ≤ (acc * c + dd) * P * (Wc + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by rw [ha]; nlinarith))
    have hA : tb + tidx S γ C x * (Wc + 1) + t <
        tb + (acc * c + dd) * P * (Wc + 1) := by rw [hsplit]; omega
    rw [e3 _ hA (by omega), hm2 _ (by omega)]
    exact hrw x hx hxv hlt' t ht

set_option maxHeartbeats 1000000 in
theorem X_rest {lim : Limits} {P : Program} (hX : P[iX]? = some bodyX) {d K b p q d0 : ℕ}
    {S : Setup n} {C : ℕ} {mem : ℕ → ℤ} {xv : Fin n → ℕ} {i tb Wc acc : ℕ}
    (cx : XCx lim n K b p q d0 S C mem xv (i + 1)) (hi : i < (recList S C).length)
    (hd : d < lim.depth) (env : CellEnv mem n K b S p q C tb)
    (hacc : acc = idxOf S (gam p q) ((recList S C).drop (i + 1)) xv) (hWc : Wc = W S C)
    (htb : tbl0 n K b ≤ tb) (hsp : tb + nRows S (gam p q) C * (Wc + 1) ≤ lim.space)
    (IH : XSpec lim P (d + 1) K b p q d0 S C i tb Wc)
    (dd : ℕ) (hdd : dd < (Dset S (gam p q) ((recList S C)[i])).card) (σ : State)
    (h0 : σ.loc 0 = n) (h1 : σ.loc 1 = K) (h2 : σ.loc 2 = b) (h3 : σ.loc 3 = p) (h4 : σ.loc 4 = q)
    (h5 : σ.loc 5 = C) (h6 : σ.loc 6 = (i + 1 : ℕ)) (h7 : σ.loc 7 = acc) (h8 : σ.loc 8 = tb)
    (h9 : σ.loc 9 = Wc) (h11 : σ.loc 11 = (dd * prX S (gam p q) C i : ℕ))
    (h12 : σ.loc 12 = ((recList S C)[i] : ℕ))
    (h13 : σ.loc 13 = (Dset S (gam p q) ((recList S C)[i])).card) (h16 : σ.loc 16 = dd)
    (h17 : σ.loc 17 = dval S (gam p q) ((recList S C)[i]) dd)
    (hfr : FrX mem σ.mem (tb + acc * prX S (gam p q) C (i + 1) * (Wc + 1))
      (tb + (acc + 1) * prX S (gam p q) C (i + 1) * (Wc + 1))
      (ownList S C ++ (recList S C).take (i + 1)))
    (hrw : RowsX σ.mem S (gam p q) C i tb Wc hi xv dd) :
    Ends lim P d (.seq (.store (.op .add (vbE 16) (.var 12)) (.var 17))
      (.seq (.store (.op .add (vbE 17) (.var 12)) (.var 16))
      (.seq (.call iX [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .op .sub (.var 6) (.const 1),
          .op .add (.op .mul (.var 7) (.var 13)) (.var 16), .var 8, .var 9] 18)
       (.set 11 (.op .add (.var 11) (.var 18)))))) σ
      (costR (radX S (gam p q) C i) (Tx0 S b C (gam p q)) + 40)
      (fun σ' => (∀ x, x ≠ 11 → x ≠ 18 → σ'.loc x = σ.loc x) ∧
        σ'.loc 11 = ((dd + 1) * prX S (gam p q) C i : ℕ) ∧
        FrX mem σ'.mem (tb + acc * prX S (gam p q) C (i + 1) * (Wc + 1))
          (tb + (acc + 1) * prX S (gam p q) C (i + 1) * (Wc + 1))
          (ownList S C ++ (recList S C).take (i + 1)) ∧
        RowsX σ'.mem S (gam p q) C i tb Wc hi xv (dd + 1)) := by
  set L := recList S C with hL
  set g := L[i] with hg
  set γ := gam p q with hγ
  set c := (Dset S γ g).card with hc
  set dv := dval S γ g dd with hdv
  set Pi := prX S γ C i with hPi
  have hgrec : g ∈ recent S C := (mem_sort' _ _).1 (List.getElem_mem hi)
  have hgnown : g ∉ ownList S C := fun h => not_own_of_recent S cx.C1 hgrec ((mem_sort' _ _).1 h)
  have hnd : L.Nodup := nodup_sort' _
  have htake : L.take (i + 1) = L.take i ++ [g] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  have hgLg : g ∈ ownList S C ++ L.take (i + 1) := by
    rw [htake]; simp
  have hgdrop : g ∉ L.drop (i + 1) := by
    intro h
    have : g ∈ L.take (i + 1) := by rw [htake]; simp
    exact take_drop_disj L hnd (i + 1) g this h
  have hok := cx.ok
  have hW := wordOk_of_ok hok
  have hWl := hW.lin
  have hgn : (g : ℕ) ≤ n := g.isLt.le
  have hspZ : (0 : ℤ) ≤ lim.space := by positivity

  have hPs : prX S γ C (i + 1) = Pi * c := prX_succ S γ C i hi
  have hQ := qX_cons S γ C i hi
  have hNr := nRows_eq S γ C (i + 1)
  have hPpos := prX_pos S γ C i
  have hacc_lt : acc < qX S γ C (i + 1) := by
    rw [hacc]; exact idx_drop_lt S γ C (i + 1) xv (fun g' hg' => (cx.hx g' hg').2.2)
  have hblk : (acc + 1) * prX S γ C (i + 1) ≤ nRows S γ C := by
    rw [hNr, mul_comm (acc + 1)]; exact Nat.mul_le_mul_left _ hacc_lt
  have hacc' : (acc * c + dd + 1) * Pi ≤ (acc + 1) * prX S γ C (i + 1) := by
    rw [hPs]; have : acc * c + dd + 1 ≤ (acc + 1) * c := by nlinarith
    calc (acc * c + dd + 1) * Pi ≤ (acc + 1) * c * Pi := Nat.mul_le_mul_right _ this
      _ = (acc + 1) * (Pi * c) := by ring
  have hWn : Wc ≤ n := hWc ▸ W_le' S C
  have hblkW : (acc + 1) * prX S γ C (i + 1) * (Wc + 1) ≤ nRows S γ C * (Wc + 1) :=
    Nat.mul_le_mul_right _ hblk
  have hX1 : (acc * c + dd + 1) * Pi * (Wc + 1) ≤ (acc + 1) * prX S γ C (i + 1) * (Wc + 1) :=
    Nat.mul_le_mul_right _ hacc'
  have hNsp : nRows S γ C ≤ lim.space := by
    have : nRows S γ C * 1 ≤ nRows S γ C * (Wc + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

  obtain ⟨sa1, sa2⟩ := vaE_safe hok σ h0 16 (by norm_num) 12 g h12 hgn
  refine Ends.storeB sa1 trivial sa2 (by simp) ?_
  rw [vaE_val 16 12 σ h0 g h12, tn1]
  set σ1 := σ.setm (vb n 16 + g) ((Expr.var 17).val σ) with hσ1
  have q0 : σ1.loc 0 = n := by simp [hσ1, h0]
  have q12 : σ1.loc 12 = g := by simp [hσ1, h12]
  obtain ⟨sb1, sb2⟩ := vaE_safe hok σ1 q0 17 (by norm_num) 12 g q12 hgn
  refine Ends.storeB sb1 trivial sb2 (by simp) ?_
  rw [vaE_val 17 12 σ1 q0 g q12, tn1]
  set σ2 := σ1.setm (vb n 17 + g) ((Expr.var 16).val σ1) with hσ2
  have hm2 : σ2.mem = Function.update (Function.update σ.mem (vb n 16 + g) dv) (vb n 17 + g) dd := by
    simp [hσ2, hσ1, h17, h16, hdv]
  have hl2 : ∀ x, σ2.loc x = σ.loc x := by intro x; simp [hσ2, hσ1]
  set xv' := Function.update xv g dv with hxv'
  set acc' := acc * c + dd with hacc'd
  have hlo : tb + acc * prX S γ C (i + 1) * (Wc + 1) ≤ tb + acc' * Pi * (Wc + 1) := by
    have : acc * prX S γ C (i + 1) ≤ acc' * Pi := by
      rw [hPs, hacc'd]; nlinarith
    have := Nat.mul_le_mul_right (Wc + 1) this
    omega
  have hfr2 : FrX mem σ2.mem (tb + acc * prX S γ C (i + 1) * (Wc + 1))
      (tb + (acc + 1) * prX S γ C (i + 1) * (Wc + 1)) (ownList S C ++ L.take (i + 1)) := by
    rw [hm2]; exact FrX.upd hfr hgLg _ _
  have hK := hok.hK
  have env2 : CellEnv σ2.mem n K b S p q C tb :=
    FrX.env hfr2 env hK cx.C1 cx.CK htb (by omega)
  have cx2 : XCx lim n K b p q d0 S C σ2.mem xv' i := by
    refine ⟨hok, cx.hb, cx.hθ, cx.fa, cx.sp, cx.C1, cx.CK, fun g' hg' => ?_⟩
    rw [List.drop_eq_getElem_cons hi, List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · rw [hm2, hxv', Function.update_self, Function.update_self,
        Function.update_of_ne (a16_ne_a17 _ _), Function.update_self]
      exact ⟨rfl, by rw [ddig_dval S γ hdd], dval_mem S γ _ dd⟩
    · have hne : g' ≠ g := fun e => hgdrop (e ▸ hg')
      have hnL : g' ∉ ownList S C ++ L.take (i + 1) := by
        rw [List.mem_append]; rintro (h | h)
        · exact not_own_of_recent S cx.C1 ((mem_sort' _ _).1 (List.mem_of_mem_drop hg'))
            ((mem_sort' _ _).1 h)
        · exact take_drop_disj L hnd (i + 1) g' h hg'
      obtain ⟨e1, e2⟩ := FrX.val hfr2 (show tbl0 n K b ≤ _ by omega) hnL
      rw [e1, e2, hxv', Function.update_of_ne hne]; exact cx.hx g' hg'
  have hacc2 : acc' = idxOf S γ (L.drop i) xv' := by
    rw [idxOf_drop_cons S γ C i hi, hxv', Function.update_self, ddig_dval S γ hdd,
      idxOf_congr S γ (Function.update xv g dv) xv _ (fun g' hg' =>
        Function.update_of_ne (fun (e : g' = g) => hgdrop (e ▸ hg')) _ _), ← hacc, hacc'd]
    ring
  have hin : i + 1 ≤ n := by
    have h := len_le_n (recent S C); change L.length ≤ n at h; omega
  have hc1 : 1 ≤ c := Dset_card_pos' S γ g
  have hPc : Pi * c = prX S γ C (i + 1) := hPs.symm
  have hcPi : (dd + 1) * Pi ≤ prX S γ C (i + 1) := by
    rw [hPs, mul_comm Pi c]; exact Nat.mul_le_mul_right _ hdd
  have hPr1 : prX S γ C (i + 1) ≤ nRows S γ C :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hblk
  have hacc'n : acc' ≤ nRows S γ C := by
    have : acc' * 1 ≤ (acc' + 1) * Pi := Nat.mul_le_mul (by omega) hPpos
    omega
  have hacZ : (acc : ℤ) * (c : ℤ) + (dd : ℤ) ≤ lim.space := by
    have : ((acc * c + dd : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show acc' ≤ lim.space by omega)
    push_cast at this; exact this
  have hacP : (0 : ℤ) ≤ (acc : ℤ) * (c : ℤ) := by positivity
  refine Ends.callG (R := fun m v => v = Pi ∧
      (∀ x : Fin n → ℕ, IsBoundary S γ C x → (∀ g' ∈ L.drop i, x g' = xv' g') → ∀ t ≤ Wc,
        m (tb + tidx S γ C x * (Wc + 1) + t) = enc (F S γ C x t)) ∧
      FrX σ2.mem m (tb + acc' * Pi * (Wc + 1)) (tb + (acc' + 1) * Pi * (Wc + 1))
        (ownList S C ++ L.take i))
    (T₁ := costR (radX S γ C i) (Tx0 S b C γ))
    (vals := [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), ((i : ℕ) : ℤ), ((acc' : ℕ) : ℤ),
      (tb : ℤ), (Wc : ℤ)]) ?_ ?_ hX hd ?_ ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact trivial | skip
    · simp only [Expr.Safe, Expr.val, Op.eval, hl2, h6]
      refine ⟨trivial, by push_cast; omega, ?_⟩
      rw [abs_le]; constructor <;> push_cast <;> omega
    · simp only [Expr.Safe, Expr.val, Op.eval, hl2, h7, h13, h16]
      refine ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
  · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, hl2, h0, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, h13, h16, hacc'd]
    push_cast; ring_nf
  · simp only [List.map_cons, List.map_nil, Expr.cost, vbE_cost, List.sum_cons, List.sum_nil]; omega
  · exact Ends.mono (IH σ2.mem xv' acc' cx2 env2 hacc2) le_rfl (fun σ' h => h)
  · rintro σ'' hfr'' ⟨e1, e2, e3⟩
    have hPiZ : ((dd + 1) * Pi : ℕ) ≤ lim.space := by omega
    refine Ends.setL ⟨trivial, trivial, ?_⟩ (by
      simp only [List.map_cons, List.map_nil, Expr.cost, vbE_cost, List.sum_cons, List.sum_nil]; omega) ?_
    · simp only [Expr.val, Op.eval, hfr'' 11 (by norm_num), hl2, h11, e1]
      have : ((dd * Pi : ℕ) : ℤ) + (Pi : ℤ) = (((dd + 1) * Pi : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_le]
      have : (((dd + 1) * Pi : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hPiZ
      constructor <;> omega
    refine ⟨fun x h11' h18' => ?_, ?_, ?_, ?_⟩
    · simp only [State.setv_loc]
      rw [Function.update_of_ne h11', hfr'' x h18', hl2]
    · simp only [State.setv_loc, Function.update_self, Expr.val, Op.eval, hfr'' 11 (by norm_num),
        hl2, h11, e1]
      push_cast; ring
    · simp only [State.setv_mem]
      exact FrX.trans hfr2 e3 hlo (by omega) (fun g' hg' => by
        rw [List.mem_append] at hg' ⊢
        rcases hg' with h | h
        · exact Or.inl h
        · right; rw [htake]; exact List.mem_append_left _ h)
    · simp only [State.setv_mem]
      refine X_rows (m2 := σ2.mem) hi htb hacc hrw (fun a ha => ?_) e2 (fun a ha hge => ?_)
      · rw [hm2, Function.update_of_ne (by have := a17_lt K b g; omega),
          Function.update_of_ne (by have := a16_lt K b g; omega)]
      · exact e3 a (Or.inl ha) (fun g' _ =>
          ⟨by have := a16_lt K b g'; omega, by have := a17_lt K b g'; omega⟩)

def IXv (S : Setup n) (C i : ℕ) (hi : i < (recList S C).length) (K b p q acc tb Wc : ℕ)
    (mem : ℕ → ℤ) (xv : Fin n → ℕ) (dd : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 2 = b ∧ σ.loc 3 = p ∧ σ.loc 4 = q ∧
    σ.loc 5 = C ∧ σ.loc 6 = (i + 1 : ℕ) ∧ σ.loc 7 = acc ∧ σ.loc 8 = tb ∧ σ.loc 9 = Wc ∧
    σ.loc 11 = (dd * prX S (gam p q) C i : ℕ) ∧
    σ.loc 12 = (((recList S C)[i] : Fin n) : ℕ) ∧
    σ.loc 13 = (Dset S (gam p q) ((recList S C)[i])).card ∧
    σ.loc 14 = delta S (gam p q) ((recList S C)[i]) ∧
    σ.loc 15 = gsize S ((recList S C)[i]) ∧ σ.loc 16 = dd ∧
    FrX mem σ.mem (tb + acc * prX S (gam p q) C (i + 1) * (Wc + 1))
      (tb + (acc + 1) * prX S (gam p q) C (i + 1) * (Wc + 1))
      (ownList S C ++ (recList S C).take (i + 1)) ∧
    RowsX σ.mem S (gam p q) C i tb Wc hi xv dd

set_option maxHeartbeats 1000000 in
theorem X_body {lim : Limits} {P : Program} (hX : P[iX]? = some bodyX) {d K b p q d0 : ℕ}
    {S : Setup n} {C : ℕ} {mem : ℕ → ℤ} {xv : Fin n → ℕ} {i tb Wc acc : ℕ}
    (cx : XCx lim n K b p q d0 S C mem xv (i + 1)) (hi : i < (recList S C).length)
    (hd : d < lim.depth) (env : CellEnv mem n K b S p q C tb)
    (hacc : acc = idxOf S (gam p q) ((recList S C).drop (i + 1)) xv) (hWc : Wc = W S C)
    (htb : tbl0 n K b ≤ tb) (hsp : tb + nRows S (gam p q) C * (Wc + 1) ≤ lim.space)
    (IH : XSpec lim P (d + 1) K b p q d0 S C i tb Wc)
    (dd : ℕ) (hdd : dd < (Dset S (gam p q) ((recList S C)[i])).card) (σ : State)
    (hI : IXv S C i hi K b p q acc tb Wc mem xv dd σ) :
    Ends lim P d bodyXL σ (costR (radX S (gam p q) C i) (Tx0 S b C (gam p q)) + 50)
      (fun σ' => σ'.loc 16 = dd ∧
        IXv S C i hi K b p q acc tb Wc mem xv (dd + 1) (σ'.setv 16 ((dd + 1 : ℕ) : ℤ))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15, h16, hfr, hrw⟩ := hI
  set γ := gam p q with hγ
  set g := (recList S C)[i] with hg
  set cR := costR (radX S γ C i) (Tx0 S b C γ) with hcR
  have hok := cx.ok
  have hW := wordOk_of_ok hok
  have hW2 := hW.p2
  have hspZ : (0 : ℤ) ≤ lim.space := by positivity
  have hcard := card_le_n2 S γ g
  have hγ1 : γ ≤ 1 := (gam_pos p q hok.hp hok.hpq).2.le
  have hdl := delta_le_n S γ hγ1 g
  have hjn : dd ≤ n + 1 := by omega
  have hdlZ : ((delta S γ g : ℕ) : ℤ) ≤ n + 1 := by exact_mod_cast hdl
  have hjZ : ((dd : ℕ) : ℤ) ≤ n + 1 := by exact_mod_cast hjn
  have hprod : ((dd : ℕ) : ℤ) * ((delta S γ g : ℕ) : ℤ) ≤ ((n : ℤ) + 1) * ((n : ℤ) + 1) :=
    mul_le_mul hjZ hdlZ (by positivity) (by positivity)
  have hpos : (0 : ℤ) ≤ ((dd : ℕ) : ℤ) * ((delta S γ g : ℕ) : ℤ) := by positivity
  have hsq : ((n : ℤ) + 1) * ((n : ℤ) + 1) = ((n : ℤ) + 1) ^ 2 := by ring
  have fin : ∀ σs : State, (∀ x, x ≠ 17 → σs.loc x = σ.loc x) →
      σs.loc 17 = dval S γ g dd → σs.mem = σ.mem →
      Ends lim P d (.seq (.store (.op .add (vbE 16) (.var 12)) (.var 17))
        (.seq (.store (.op .add (vbE 17) (.var 12)) (.var 16))
        (.seq (.call iX [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .op .sub (.var 6) (.const 1),
            .op .add (.op .mul (.var 7) (.var 13)) (.var 16), .var 8, .var 9] 18)
         (.set 11 (.op .add (.var 11) (.var 18)))))) σs (cR + 40)
      (fun σ' => σ'.loc 16 = dd ∧
        IXv S C i hi K b p q acc tb Wc mem xv (dd + 1) (σ'.setv 16 ((dd + 1 : ℕ) : ℤ))) := by
    intro σs hl hs17 hsm
    have r : ∀ x, x ≠ 17 → ∀ v : ℤ, σ.loc x = v → σs.loc x = v := fun x hx v hv =>
      (hl x hx).trans hv
    refine Ends.mono (X_rest hX cx hi hd env hacc hWc htb hsp IH dd hdd σs (r 0 (by norm_num) _ h0)
      (r 1 (by norm_num) _ h1) (r 2 (by norm_num) _ h2) (r 3 (by norm_num) _ h3)
      (r 4 (by norm_num) _ h4) (r 5 (by norm_num) _ h5) (r 6 (by norm_num) _ h6)
      (r 7 (by norm_num) _ h7) (r 8 (by norm_num) _ h8) (r 9 (by norm_num) _ h9)
      (r 11 (by norm_num) _ h11) (r 12 (by norm_num) _ h12) (r 13 (by norm_num) _ h13)
      (r 16 (by norm_num) _ h16) hs17 (by rw [hsm]; exact hfr) (by rw [hsm]; exact hrw)) le_rfl ?_
    rintro σ' ⟨hl', h11', hfr', hrw'⟩
    have u : ∀ x, x ≠ 17 → x ≠ 11 → x ≠ 18 → σ'.loc x = σ.loc x := fun x h1 h2 h3 =>
      (hl' x h2 h3).trans (hl x h1)
    refine ⟨(u 16 (by norm_num) (by norm_num) (by norm_num)).trans h16, ?_⟩
    have w : ∀ x, x ≠ 16 → x ≠ 17 → x ≠ 11 → x ≠ 18 → ∀ v : ℤ, σ.loc x = v →
        (σ'.setv 16 ((dd + 1 : ℕ) : ℤ)).loc x = v := fun x a1 a2 a3 a4 v hv => by
      simp only [State.setv_loc]; rw [Function.update_of_ne a1, u x a2 a3 a4, hv]
    exact ⟨w 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h0,
      w 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h1,
      w 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h2,
      w 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h3,
      w 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h4,
      w 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h5,
      w 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h6,
      w 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h7,
      w 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h8,
      w 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h9,
      by simp only [State.setv_loc]; rw [Function.update_of_ne (by norm_num)]; exact h11',
      w 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h12,
      w 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h13,
      w 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h14,
      w 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ h15,
      by simp, hfr', hrw'⟩
  unfold bodyXL
  refine Ends.setB ⟨trivial, trivial, ?_⟩ (by simp) ?_
  · simp only [Expr.val, Op.eval, h16, h14]
    rw [abs_le]; constructor <;> linarith
  refine Ends.iteB (by simp [Cond.Safe]) (by simp [Cond.cost]) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, State.setv_loc, Function.update_self,
      Function.update_of_ne (show (15 : ℕ) ≠ 17 by norm_num), h15, h16, h14] at hc
    refine Ends.setB trivial (by simp) ?_
    refine Ends.mono (fin _ (fun x hx => by simp [Function.update_of_ne hx]) ?_ (by simp))
      (by simp) (fun _ h => h)
    simp only [State.setv_loc, Function.update_self, Expr.val]
    rw [Function.update_of_ne (by norm_num), h15]
    unfold dval
    rw [min_eq_right (by exact_mod_cast hc.le)]
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, State.setv_loc, Function.update_self,
      Function.update_of_ne (show (15 : ℕ) ≠ 17 by norm_num), h15, h16, h14, not_lt] at hc
    refine Ends.skipB ?_
    refine Ends.mono (fin _ (fun x hx => by simp [Function.update_of_ne hx]) ?_ (by simp))
      (by simp) (fun _ h => h)
    simp only [State.setv_loc, Function.update_self, Expr.val, Op.eval, h16, h14]
    unfold dval
    rw [min_eq_left (by exact_mod_cast hc)]
    push_cast; ring

theorem radX_succ (S : Setup n) (γ : ℝ) (C i : ℕ) (hi : i < (recList S C).length) :
    radX S γ C (i + 1) = (Dset S γ ((recList S C)[i])).card :: radX S γ C i := by
  unfold radX
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]

set_option maxHeartbeats 1000000 in
theorem X_step {lim : Limits} {P : Program} (hX : P[iX]? = some bodyX) {d K b p q d0 : ℕ}
    {S : Setup n} {C : ℕ} {i tb Wc : ℕ}
    (hi : i < (recList S C).length) (hd : d < lim.depth) (hWc : Wc = W S C)
    (htb : tbl0 n K b ≤ tb) (hsp : tb + nRows S (gam p q) C * (Wc + 1) ≤ lim.space)
    (IH : XSpec lim P (d + 1) K b p q d0 S C i tb Wc) :
    XSpec lim P d K b p q d0 S C (i + 1) tb Wc := by
  intro mem xv acc cx env hacc
  set L := recList S C with hL
  set g := L[i] with hg
  set γ := gam p q with hγ
  have hgrec : g ∈ recent S C := (mem_sort' _ _).1 (List.getElem_mem hi)
  have hgG : g ∈ groups S := recent_sub S C hgrec
  have hok := cx.ok
  have hW := wordOk_of_ok hok
  have hWl := hW.lin
  have hspZ : (0 : ℤ) ≤ lim.space := by positivity
  have hgn : (g : ℕ) ≤ n := g.isLt.le
  have hin : i + 1 ≤ n := by have h := len_le_n (recent S C); change L.length ≤ n at h; omega
  have hcard := card_le_n2 S γ g
  rw [radX_succ S γ C i hi]
  simp only [costR]
  set cR := costR (radX S γ C i) (Tx0 S b C γ) with hcR
  set cd := (Dset S γ g).card with hcd
  set σ0 : State := ⟨frame [(n : ℤ), (K : ℤ), (b : ℤ), (p : ℤ), (q : ℤ), (C : ℤ), ((i + 1 : ℕ) : ℤ),
      (acc : ℤ), (tb : ℤ), (Wc : ℤ)], mem⟩ with hσ0
  have f0 : σ0.loc 0 = n := by simp [hσ0, frame]
  have f6 : σ0.loc 6 = (i + 1 : ℕ) := by simp [hσ0, frame]
  unfold bodyX
  refine Ends.iteL (by simp [Cond.Safe]; omega) (by simp [Cond.cost]) ?_ ?_
  · intro hc; exfalso
    simp only [Cond.Holds, Expr.val, f6] at hc
    omega
  intro _

  have hs12 : (Expr.op .add (vbE 19) (.op .sub (.var 6) (.const 1))).Safe lim σ0 ∧
      lim.Addr ((Expr.op .add (vbE 19) (.op .sub (.var 6) (.const 1))).val σ0) ∧
      (Expr.op .add (vbE 19) (.op .sub (.var 6) (.const 1))).val σ0 = ((vb n 19 + i : ℕ) : ℤ) := by
    have e1 : (Expr.op .add (vbE 19) (.op .sub (.var 6) (.const 1))).val σ0 =
        ((vb n 19 + i : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, vbE_val 19 σ0 f0, f6]; push_cast; ring
    have hv := vaE_safe hok σ0 f0 19 (by norm_num) 6 (i + 1) f6 hin
    have e2 : (Expr.op .add (vbE 19) (.var 6)).val σ0 = ((vb n 19 + (i + 1) : ℕ) : ℤ) :=
      vaE_val 19 6 σ0 f0 (i + 1) f6
    obtain ⟨⟨s1, -, -⟩, ⟨a1, a2⟩⟩ := hv
    rw [e2] at a2
    refine ⟨⟨s1, ⟨trivial, by show ((1 : ℕ) : ℤ) ≤ lim.word; push_cast; omega, ?_⟩, ?_⟩, ?_, e1⟩
    · simp only [Expr.val, Op.eval, f6, abs_le]; constructor <;> push_cast <;> omega
    · rw [show Op.add.eval (Expr.val σ0 (vbE 19)) (Expr.val σ0 (.op .sub (.var 6) (.const 1))) =
        (Expr.op .add (vbE 19) (.op .sub (.var 6) (.const 1))).val σ0 from rfl, e1, abs_le]
      push_cast at a2 ⊢; constructor <;> omega
    · rw [e1]; unfold Limits.Addr; push_cast at a2 ⊢; constructor <;> omega
  obtain ⟨s12, a12, e12⟩ := hs12
  have v12 : (Expr.load (.op .add (vbE 19) (.op .sub (.var 6) (.const 1)))).val σ0 = ((g : ℕ) : ℤ) := by
    rw [load_val, e12, tn1]; exact env.lrec i hi
  refine Ends.setB ⟨s12, a12⟩ (by simp) ?_
  rw [v12]
  set σ2 := σ0.setv 12 ((g : ℕ) : ℤ) with hσ2
  have m2 : σ2.mem = mem := by simp [hσ2, hσ0]
  have k0 : σ2.loc 0 = n := by simp [hσ2, f0]
  have k12 : σ2.loc 12 = g := by simp [hσ2]

  obtain ⟨a13, b13⟩ := vaE_safe hok σ2 k0 15 (by norm_num) 12 g k12 hgn
  have v13 : (Expr.load (.op .add (vbE 15) (.var 12))).val σ2 = ((cd : ℕ) : ℤ) := by
    rw [load_val, vaE_val 15 12 σ2 k0 g k12, tn1, m2]; exact env.sm.crd g hgG
  refine Ends.setB ⟨a13, b13⟩ (by simp) ?_
  rw [v13]
  set σ3 := σ2.setv 13 ((cd : ℕ) : ℤ) with hσ3
  have m3 : σ3.mem = mem := by simp [hσ3, m2]
  have j0 : σ3.loc 0 = n := by simp [hσ3, k0]
  have j12 : σ3.loc 12 = g := by simp [hσ3, k12]

  obtain ⟨a14, b14⟩ := vaE_safe hok σ3 j0 14 (by norm_num) 12 g j12 hgn
  have v14 : (Expr.load (.op .add (vbE 14) (.var 12))).val σ3 = ((delta S γ g : ℕ) : ℤ) := by
    rw [load_val, vaE_val 14 12 σ3 j0 g j12, tn1, m3]; exact env.sm.dlt g hgG
  refine Ends.setB ⟨a14, b14⟩ (by simp) ?_
  rw [v14]
  set σ4 := σ3.setv 14 ((delta S γ g : ℕ) : ℤ) with hσ4
  have m4 : σ4.mem = mem := by simp [hσ4, m3]
  have i0 : σ4.loc 0 = n := by simp [hσ4, j0]
  have i12 : σ4.loc 12 = g := by simp [hσ4, j12]

  obtain ⟨a15, b15⟩ := vaE_safe hok σ4 i0 13 (by norm_num) 12 g i12 hgn
  have v15 : (Expr.load (.op .add (vbE 13) (.var 12))).val σ4 = ((gsize S g : ℕ) : ℤ) := by
    rw [load_val, vaE_val 13 12 σ4 i0 g i12, tn1, m4]; exact env.sm.gsz g (groups_notRej hgG)
  refine Ends.setB ⟨a15, b15⟩ (by simp) ?_
  rw [v15]
  set σ5 := σ4.setv 15 ((gsize S g : ℕ) : ℤ) with hσ5
  refine Ends.setB (by show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; omega) (by simp) ?_
  set σ6 := σ5.setv 11 ((Expr.const 0).val σ5) with hσ6
  have m6 : σ6.mem = mem := by simp [hσ6, hσ5, m4]
  have hloc6 : ∀ x, x ≤ 9 → σ6.loc x = σ0.loc x := by
    intro x hx
    simp only [hσ6, hσ5, hσ4, hσ3, hσ2, State.setv_loc]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hcdZ : ((cd : ℕ) : ℤ) ≤ n + 2 := by exact_mod_cast hcard
  have hPs := prX_succ S γ C i hi
  refine Ends.forB 0 cd (cR + 50)
    (fun j σ => IXv S C i hi K b p q acc tb Wc mem xv j σ)
    (by show ((0 : ℕ) : ℤ) ≤ lim.word; push_cast; omega) (by simp) (Nat.zero_le _)
    (by push_cast; omega) ?_ ?_ ?_ ?_ ?_
  · have e09 : ∀ x, x ≤ 9 → (σ6.setv 16 ((0 : ℕ) : ℤ)).loc x = σ0.loc x := by
      intro x hx; simp only [State.setv_loc]
      rw [Function.update_of_ne (by omega), hloc6 x hx]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [hσ6], by simp [hσ6, hσ5, hσ4, hσ3, hσ2] <;> rfl,
      by simp [hσ6, hσ5, hσ4, hσ3] <;> rfl, by simp [hσ6, hσ5, hσ4] <;> rfl, by simp [hσ6, hσ5] <;> rfl,
      by simp, fun a _ _ => by simp [m6], fun x _ _ hlt => by omega⟩
    all_goals (rw [e09 _ (by norm_num)]; simp [hσ0, frame])
  · rintro j σ - hj ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13, -, -, h16, -⟩
    exact ⟨h16, trivial, by simp [h13] <;> rfl⟩
  · rintro j σ - hj hI
    exact X_body hX cx hi hd env hacc hWc htb hsp IH j hj σ hI
  · simp only [Expr.cost, forOv, vbE_cost, Cond.cost, Nat.sub_zero]
    have := Nat.mul_le_mul_left cd (show 1 + 7 + (cR + 50) ≤ cR + 200 by omega)
    omega
  · rintro σ ⟨-, -, -, -, -, -, -, -, -, -, h11, -, -, -, -, -, hfr, hrw⟩
    refine Ends.setL trivial (by
      simp only [Expr.cost, forOv, vbE_cost, Cond.cost, Nat.sub_zero]
      have := Nat.mul_le_mul_left cd (show 1 + 7 + (cR + 50) ≤ cR + 200 by omega)
      omega) ?_
    refine ⟨?_, fun x hx hxv t ht => ?_, ?_⟩
    · simp only [State.setv_loc, Function.update_self, Expr.val, h11, hPs]
      push_cast; ring
    · simp only [State.setv_mem]
      exact hrw x hx hxv (ddig_lt_card' S γ (hx g hgrec)) t ht
    · simp only [State.setv_mem]; exact hfr

theorem X_spec {lim : Limits} {P : Program} (hX : P[iX]? = some bodyX) (hY : P[iY]? = some bodyY)
    (hB : P[iBot]? = some bodyBot) (hLoc : SpecLocG P)
    (hH : SpecHornerG P) (hS : P[iSum]? = some bodySum) (hP0 : P[iT0]? = some bodyT0)
    (hP1 : P[iT1]? = some bodyT1) {K b p q d0 : ℕ} {S : Setup n} {C tb Wc : ℕ}
    (hWc : Wc = W S C) (htb : tbl0 n K b ≤ tb)
    (hsp : tb + nRows S (gam p q) C * (Wc + 1) ≤ lim.space) :
    ∀ i d : ℕ, i ≤ (recList S C).length → d + i + (ownList S C).length + 3 < lim.depth →
      XSpec lim P d K b p q d0 S C i tb Wc
  | 0, d, _, hd => X_base hY hB hLoc hH hS hP0 hP1 hWc htb hsp (by omega)
  | i + 1, d, hi, hd =>
    X_step hX (by omega) (by omega) hWc htb hsp
      (X_spec hX hY hB hLoc hH hS hP0 hP1 hWc htb hsp i (d + 1) (by omega) (by omega))

end IntervalMaxCutEPTAS.Impl.F5
end


