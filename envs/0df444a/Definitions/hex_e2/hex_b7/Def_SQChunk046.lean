-- Prove2me | Definitions.hex_e2.hex_b7.Def_SQChunk046
-- name    : SQChunk046
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:08:10.389821+00:00
-- url     : https://prove2.me/theorems/e2b7b8e4-2585-5a34-b6c5-277d6d1c6e4e
-- title:
--   SQChunk046
-- statement:
--   SQChunk046 following staged handoff handoffs/squareexp/chunk_46.lean. Imports include Definitions.Def_SQChunk045 (predecessor chunk 45, PUBLISHED run137 tid c4e95911) plus Def_SQChunk041/044; metadata STAGED-READY-DO-NOT-SUBMIT-BY-LANE, sandbox lake build Definitions.Def_SQChunk046 OK wall 81.6s; depends_on_chunks [41,44,45].
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_46.lean (gate run137).

import Definitions.hex_ea.hex_04.Def_SQChunk041
import Definitions.hex_dc.hex_08.Def_SQChunk044
import Definitions.hex_c4.hex_e9.Def_SQChunk045

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Processor.LocalReceive -/

/-! # Exact semantics of the worker's packet kernel -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Diagonal Classical Finset
variable {F : Type} [Field F] {n h p w t r N d : ℕ} (A : Expansion F n h)
  {hn : 2 ≤ n} {R : A.Report r d} {c : Class r}

def agrees (e : MemberOrder A hn R c p) (mode : Mode) (x : Inputs A p w t → Bool)
    (z : A.Alphabet hn N R c) : Prop :=
  symbol A e z = raw A x ∧ (mode.share = true →
    ∀ j, A.alphabetCode hn N R c z j = compact A x (Fin.ofNat (2 ^ t) j.val))

def product (e : MemberOrder A hn R c p) (mode : Mode) (x : Inputs A p w t → Bool)
    (z : A.Alphabet hn N R c) : F :=
  ∏ j, modeValue A mode (z.1.val (e j)) R.1 (fun s => row A x j (.inl (false, s)))
    (fun s => row A x j (.inl (true, s))) (A.shared N R c) (z.2 (e j))

private theorem check_iff (e : MemberOrder A hn R c p) (mode : Mode) (x : Inputs A p w t → Bool)
    (z : A.Alphabet hn N R c) (hz : symbol A e z = raw A x)
    (hcut : mode.cut = A.shared N R c) (hcap : p * (prefixSize A + reserve A) ≤ 2 ^ t) :
    (mode.share = true → PackCode.Matches t (valueAt A x) (markAt A R.1 mode x) (compact A x)) ↔
      agrees A e mode x z := by
  simp only [agrees, hz, true_and]
  by_cases hm : mode.share = true
  · have hh : A.shared N R c = true := by rw [← hcut]; cases mode <;> simp_all [Mode.share, Mode.cut]
    have h := (symbol_width A e z).trans hcap
    have he (j : Fin (A.classWidth R c)) : Fin.ofNat (2 ^ t) j.val = Fin.castLE h j :=
      Fin.ext (Nat.mod_eq_of_lt (j.isLt.trans_le h))
    simp only [hm, true_implies, match_code A e z mode x hz hcut hh hcap, funext_iff,
      Function.comp_apply, he]
  · simp [hm]

/-- Each private code string represents at most one class symbol.
Ill-formed code strings contribute zero. -/
theorem kernel_eq (e : MemberOrder A hn R c p) (mode : Mode) (x : Inputs A p w t → Bool)
    (hcut : mode.cut = A.shared N R c) (hcap : p * (prefixSize A + reserve A) ≤ 2 ^ t)
    (he : ∀ s, expected A x s = (R.2 (c, s)).val) :
    kernel A R.1 mode x = ∑ z : A.Alphabet hn N R c, if agrees A e mode x z then product A e mode x z else 0 := by
  by_cases ht : ∃ z : A.Alphabet hn N R c, symbol A e z = raw A x
  · have hc := ((symbol_iff A e x).mpr ht).2
    obtain ⟨z, hz⟩ := ht
    rw [Fintype.sum_eq_single z]
    · simp only [kernel, he, hc, implies_true, true_and, check_iff A e mode x z hz hcut hcap]
      congr 1
      exact prod_congr rfl fun j _ => entry_encode A R.1 mode _ hcut _ _ _ (congrFun hz j).symm
    · intro z' hn
      exact if_neg fun h => hn (symbol_injective A e (h.1.trans hz.symm))
  · have hall (z : A.Alphabet hn N R c) : ¬ agrees A e mode x z := fun hz => ht ⟨z, hz.1⟩
    simp only [hall, ite_false, sum_const_zero, kernel]
    split_ifs with hk
    · have hb : ¬∀ j, ok A R.1 mode.cut (raw A x j) := by
        intro hv
        apply ht
        apply (symbol_iff A e x).mp
        exact ⟨hcut ▸ hv, fun s => (hk.1 s).trans (he s)⟩
      obtain ⟨j, hj⟩ := not_forall.mp hb
      apply prod_eq_zero (mem_univ j)
      exact if_neg hj
    · rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

/-!
# Summing the private records of a packet class

The external positions supply the packet data, the reported counts,
and the compacted stream. Each contributing symbol has exactly one
fixed-width encoding in the private positions.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Diagonal Classical Install
variable {F : Type} [Field F] {n h r d N p w t : ℕ} (A : Expansion F n h)
  {hn : 2 ≤ n} {R : A.Report r d} {c : Class r}

abbrev Given (p w t : ℕ) :=
  (Fin p × Bool × Spectral.Cube n × Fin h) ⊕ (A.I × Fin w) ⊕ PackCode.Index t
abbrev Private (p : ℕ) := Fin p × Code A

private def layout : Inputs A p w t ≃ Given A p w t ⊕ Private A p :=
  ((Equiv.prodSumDistrib _ _ _).sumCongr (.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans
      (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm))

def assemble (x : Given A p w t → Bool) (y : Private A p → Bool) : Inputs A p w t → Bool :=
  Sum.elim x y ∘ layout A

def closed (i : Fin n) (mode : Mode) (x : Given A p w t → Bool) : F :=
  ∑ y, kernel A i mode (assemble A x y)

theorem closed_net (i : Fin n) (pick : (Fin 2 → Bool) → Mode) (hp : p < 2 ^ w) :
    Weight F (fun x : Fin 2 ⊕ Given A p w (height A p) → Bool =>
      closed A i (pick (x ∘ Sum.inl)) (x ∘ Sum.inr))
      (rate A * (1 + p) * (1 + w) ^ 3 + p * Fintype.card (Code A)) := by
  let e := ((Equiv.refl (Fin 2)).sumCongr (layout (p := p) (w := w) (t := height A p) A)).trans
    (Equiv.sumAssoc _ _ _).symm
  have h := ((switched_net A i pick hp).rename e).sum_right
  rw [Fintype.card_prod, Fintype.card_fin] at h
  convert h using 1
  funext x
  unfold closed
  apply Finset.sum_congr rfl
  intro y _
  apply congrArg
  funext j
  change Sum.elim (x ∘ Sum.inr) y (layout A j) = Sum.elim x y ((Equiv.sumAssoc _ _ _).symm (.inr (layout A j)))
  cases layout A j <;> rfl

def stream (mode : Mode) (data : PackCode.Index t → Bool) (z : A.Alphabet hn N R c) : Prop :=
  mode.share = true → ∀ j, A.alphabetCode hn N R c z j = data (Fin.ofNat (2 ^ t) j.val)

def term (e : MemberOrder A hn R c p) (mode : Mode) (x : Given A p w t → Bool)
    (z : A.Alphabet hn N R c) : F :=
  ∏ j, modeValue A mode (z.1.val (e j)) R.1 (fun k => x (.inl (j, false, k)))
    (fun k => x (.inl (j, true, k))) (A.shared N R c) (z.2 (e j))

theorem closed_eq (e : MemberOrder A hn R c p) (mode : Mode) (x : Given A p w t → Bool)
    (hcut : mode.cut = A.shared N R c) (hcap : p * (prefixSize A + reserve A) ≤ 2 ^ t)
    (he : ∀ s, number (fun j => x (.inr (.inl (s, j)))) = (R.2 (c, s)).val) :
    closed A R.1 mode x = ∑ z : A.Alphabet hn N R c,
      if stream A mode (fun j => x (.inr (.inr j))) z then term A e mode x z else 0 := by
  have hh (y) := kernel_eq A e mode (assemble A x y) hcut hcap he
  unfold closed
  simp_rw [hh]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_eq_single (Function.uncurry (symbol A e z))]
  · have hs : symbol A e z = raw A (assemble A x (Function.uncurry (symbol A e z))) := rfl
    have he : agrees A e mode (assemble A x (Function.uncurry (symbol A e z))) z ↔
        stream A mode (fun j => x (.inr (.inr j))) z := by
      simp only [agrees, ← hs, true_and]
      rfl
    simp only [he]
    rfl
  · intro y hy
    apply if_neg
    intro h
    exact hy (congrArg Function.uncurry h.1.symm)

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

/-!
# The packet contribution at one worker

Only data delivered to the worker can affect its factor. In particular
the remaining rows of the fixed layout may be filled with zeros.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel

open Finset Diagonal Classical
variable {F : Type} [Field F] {n h r d p w t : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (u : Worker r)

abbrev Incident :=
  {c : Class r // A.src hn N R (.inr c) = u ∨ A.dst hn N R (.inr c) = u}

private def chooseMode (l : Bool) (left right u : Worker r) : Mode :=
  if l then if left = right then .both else .side (decide (right = u)) else .joint

def modeAt (c : Class r) : Mode :=
  chooseMode (A.shared N R c) (A.src hn N R (.inr c)) (A.dst hn N R (.inr c)) u

theorem modeAt_cut (c : Class r) : (modeAt A hn N R u c).cut = A.shared N R c := by
  unfold modeAt chooseMode
  split_ifs <;> simp_all [Mode.cut]

theorem modeAt_share (c : Class r) :
    (modeAt A hn N R u c).share = true ↔ A.src hn N R (.inr c) ≠ A.dst hn N R (.inr c) := by
  unfold modeAt chooseMode
  split_ifs <;> simp_all [Mode.share, Expansion.src, Expansion.dst]

private theorem pieces (s : A.I) (i : Fin n) (x y : Block n h) (l : Bool)
    (v : Fin (A.width s i l) → Bool) (left right : Worker r)
    (hl : l = false → left = right) (hu : left = u ∨ right = u) :
    (∏ b : Bool, if (if b then right else left) = u then A.piece s i x y b l v else 1) =
      modeValue A (chooseMode l left right u) s i x y l v := by
  cases l
  · obtain rfl := hl rfl
    have h := hu.elim id id
    simp [h, Expansion.piece, modeValue]
  · by_cases he : left = right
    · subst right
      have h := hu.elim id id
      simp [chooseMode, h, Expansion.piece, modeValue, Expansion.value, mul_comm]
    · rcases hu with rfl | rfl <;> simp [chooseMode, he, Ne.symm he, Expansion.piece, modeValue]

private def contribution (a : A.Assignment hn N R) (c : Class r) : F :=
  ∏ b, if A.worker hn N R c b = u then A.half a c b else 1

def supplied (a : A.Assignment hn N R) (c : Class r) (e : MemberOrder A hn R c p)
    (x : Given A p w t → Bool) : Prop :=
  ∀ j b k, A.dst hn N R (.inl (((e j).val, k), b)) = u →
    x (.inl (j, b, k)) = A.rows a b (e j).val k

private theorem term_eq (a : A.Assignment hn N R) (c : Incident A hn N R u)
    (e : MemberOrder A hn R c.val p) (x : Given A p w t → Bool)
    (hx : supplied A hn N R u a c.val e x) :
    contribution A hn N R u a c.val = term A e (modeAt A hn N R u c.val) x (a (.inr c.val)) := by
  let z := a (.inr c.val)
  let f (b : Bool) (j : Fin p) :=
    A.piece (z.1.val (e j)) R.1 (fun k => x (.inl (j, false, k))) (fun k => x (.inl (j, true, k))) b
      (A.shared N R c.val) (z.2 (e j))
  have hb (b : Bool) : (if A.worker hn N R c.val b = u then A.half a c.val b else 1) =
      ∏ j, if A.worker hn N R c.val b = u then f b j else 1 := by
    by_cases he : A.worker hn N R c.val b = u
    · simp only [he, ite_true, Expansion.half]
      rw [← e.toEquiv.prod_comp]
      apply prod_congr rfl
      intro j _
      apply A.piece_local
      · intro k hk
        exact (hx j false k ((A.row_dst hn N R c.val (e j) k false b hk).trans he)).symm
      · intro k hk
        have ht : A.shared N R c.val = true → (!(k.1 R.1)) = b := fun h =>
          (show ∀ x y : Bool, x ≠ y → (!x) = y by decide) _ _ (hk h)
        exact (hx j true k ((A.row_dst hn N R c.val (e j) k true b ht).trans he)).symm
    · simp [he]
  unfold contribution term
  simp only [hb]
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  apply pieces
  · intro hs
    simp [Expansion.src, Expansion.dst, hs]
  · exact c.property

private theorem product_contribution (a : A.Assignment hn N R) :
    A.factor a u = ∏ c : Incident A hn N R u, contribution A hn N R u a c.val := by
  let s := univ.filter (fun c => A.src hn N R (.inr c) = u ∨ A.dst hn N R (.inr c) = u)
  rw [← prod_subtype s (by simp [s])]
  symm
  apply prod_subset (subset_univ _)
  intro c _ hc
  simp only [s, mem_filter, mem_univ, true_and, not_or] at hc
  unfold contribution
  apply prod_eq_one
  intro b _
  cases b <;> simp [Expansion.worker, hc]

abbrev Family := (c : Incident A hn N R u) → A.Alphabet hn N R c.val

/-- Private summation in the class kernels computes exactly the worker's
sum over incident symbols, constrained by the received physical bits.
Slots whose destination is another worker are unrestricted. -/
theorem product_eq
    (e : (c : Incident A hn N R u) → MemberOrder A hn R c.val p)
    (x : Incident A hn N R u → Given A p w t → Bool)
    (a : Family A hn N R u → A.Assignment hn N R)
    (hcap : p * (prefixSize A + reserve A) ≤ 2 ^ t)
    (he : ∀ c s, number (fun j => x c (.inr (.inl (s, j)))) = (R.2 (c.val, s)).val)
    (ha : ∀ z c, a z (.inr c.val) = z c)
    (hx : ∀ z c, supplied A hn N R u (a z) c.val (e c) (x c)) :
    (∏ c, closed A R.1 (modeAt A hn N R u c.val) (x c)) =
      ∑ z : Family A hn N R u,
        if ∀ c, stream A (modeAt A hn N R u c.val) (fun j => x c (.inr (.inr j))) (z c)
        then A.factor (a z) u else 0 := by
  have hh (c) := closed_eq A (e c) (modeAt A hn N R u c.val) (x c)
    (modeAt_cut A hn N R u c.val) hcap (he c)
  simp_rw [hh]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  have hf : A.factor (a z) u = ∏ c, term A (e c) (modeAt A hn N R u c.val) (x c) (z c) := by
    rw [product_contribution]
    apply prod_congr rfl
    intro c _
    rw [term_eq A hn N R u (a z) c _ _ (hx z c), ha]
  simp only [prod_ite_zero, mem_univ, forall_const, hf]

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

section
/-! # Network cost of checking the physical link schedule -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed

open Coloring Diagonal.Links
variable {F S I : Type} [Field F] [Fintype I] {w R N c : ℕ} {inp : S → I → Bool}

private def test (u low sender relay mate idx limit here there : ℕ) :=
  let off := if u = low then (if here = 0 then 1 else 0) else 1
  let on := if relay = u then (if mate = u then 1 else (if here = there then 1 else 0)) else 1
  if sender = mate then off else if idx < limit then on else off

private theorem test_le (u l a v b k q x y : ℕ) : test u l a v b k q x y ≤ 1 := by
  simp only [test]
  split_ifs <;> decide

private theorem test_eq (u : Fin R) (q : Fin R → Fin R → ℕ) (t : ℕ → Bool) (p : Slot R N) :
    test u.val p.1.val.1.val (sender p).val (relay p).val (mate q p).val
      (Diagonal.Links.index q p) (q (sender p) (mate q p)) (t (address p).val).toNat
        (t (peer q p)).toNat = 1 ↔ relayCheck q u t p := by
  simp only [test, relayCheck, active, ← Fin.ext_iff]
  cases t (address p).val <;> cases t (peer q p) <;> simp <;> grind

private theorem test_net {u l a v b k q x y : Array S w}
    (hu : packed (U := raw I) F inp u c) (hl : packed (U := raw I) F inp l c)
    (ha : packed (U := raw I) F inp a c) (hv : packed (U := raw I) F inp v c)
    (hb : packed (U := raw I) F inp b c) (hk : packed (U := raw I) F inp k c)
    (hq : packed (U := raw I) F inp q c) (hx : packed (U := raw I) F inp x c)
    (hy : packed (U := raw I) F inp y c) (hu' : fits u) (hl' : fits l) (ha' : fits a)
    (hv' : fits v) (hb' : fits b) (hk' : fits k) (hq' : fits q) (hx' : fits x) (hy' : fits y) :
    packed (U := raw I) F inp (fun s i =>
      test (u s i) (l s i) (a s i) (v s i) (b s i) (k s i) (q s i) (x s i) (y s i)) (c + 114) := by
  have c0 := const (U := raw I) F inp (fun _ => 0) hu.width
  have c1 := const (U := raw I) F inp (fun _ => 1) hu.width
  have off := hu.choose_eq hl (hx.choose_eq c0 c1 c0 hx' (fun _ _ => Nat.two_pow_pos _)) c1 hu' hl'
  have on := hv.choose_eq hu (hb.choose_eq hu c1 (hx.choose_eq hy c1 c0 hx' hy') hb' hu') c1 hv' hu'
  exact (ha.choose_eq hb off (hk.select hq on off hk' hq') ha' hb').mono (by omega)

open Classical in
/-- A single circuit checks all unused-slot pins and relay equalities.
The pair counts, skip offsets and current processor may vary with the
input. The link tape is selected by a fixed list of bit names. -/
theorem valid [NeZero R] {q : S → Fin R → Fin R → ℕ} {u : S → Fin R}
    (hr : 2 ≤ R) (hn : 64 * R ^ 2 ≤ N) (hw : N ≤ 2 ^ w)
    (hs : ∀ s a b, q s a b = q s b a) (hq : ∀ s a, ∑ b, q s a b ≤ N / 64)
    (hcount : packed (U := raw I) F inp (matrix w q) c)
    (hskip : packed (U := raw I) F inp (matrix w (fun s => Diagonal.Links.skip (q s))) c)
    (hu : packed (U := raw I) F inp (fun s (_ : B w) => (u s).val) c)
    (t : Fin (N / 4) → I) :
    ∃ b : (I → Bool) → Unit → Bool, Install.BNet F b (2 ^ w * (100 + w) ^ (c + 416)) ∧
      ∀ s, b (inp s) () = decide (Diagonal.Links.valid (hs s) (hq s) hn (u s) (inp s ∘ t)) := by
  have hr' : R ≤ R ^ 2 := Nat.le_pow (by decide)
  have h2 : 1 < 2 ^ w := by omega
  have h1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr (fun h => by simp [h] at h2)
  let _ : NeZero (N / 4) := ⟨by omega⟩
  let ix (j : B w) := t (Fin.ofNat (N / 4) j.val)
  let tape (s : S) (j : ℕ) := inp s (ix (Fin.ofNat (2 ^ w) j))
  have ht (s : S) : (fun i : Fin (N / 4) => tape s i.val) = inp s ∘ t := by
    funext i
    have hi : i.val < 2 ^ w := by omega
    have he : Fin.ofNat (N / 4) (Fin.ofNat (2 ^ w) i.val).val = i :=
      Fin.ext (by simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt i.isLt])
    simp only [tape, ix, he, Function.comp_apply]
  obtain ⟨p, hp, hcover, ha, hrelay, hj, hlo, haddr⟩ := relay_lanes hr hn hw hu
  obtain ⟨hm, hk, hlen, hpeer⟩ :=
    decode_slot hn hw hq (hcount.mono (by omega)) (hskip.mono (by omega)) ha hrelay hj
  have hbit := named F inp ix hu.width
  have hx := hbit.lookup haddr
  have hy := hbit.lookup hpeer
  have fit (a : S → B w → Fin R) : fits (fun s i => (a s i).val) :=
    fun s i => (a s i).isLt.trans_le (by omega)
  have hkey : fits (fun s i => Diagonal.Links.index (q s) (p s i)) :=
    fun _ _ => (index_lt_of_size _).trans_le hw
  have hq' (s) (a b : Fin R) : q s a b < 2 ^ w := by
    have hg := (Finset.single_le_sum (fun i _ => Nat.zero_le (q s a i)) (Finset.mem_univ b)).trans (hq s a)
    omega
  have hb (b : Bool) : b.toNat < 2 ^ w := by cases b <;> simp [h2]
  let f (s : S) (i : B w) :=
    let j := p s i
    test (u s).val j.1.val.1.val (sender j).val (relay j).val (mate (q s) j).val
      (Diagonal.Links.index (q s) j) (q s (sender j) (mate (q s) j)) (tape s (address j).val).toNat
      (tape s (peer (q s) j)).toNat
  have hf : packed (U := raw I) F inp f (c + 300 + 114) :=
    test_net (hu.mono (by omega)) (hlo.mono (by omega)) (ha.mono (by omega))
      (hrelay.mono (by omega)) (hm.mono (by omega)) (hk.mono (by omega))
      (hlen.mono (by omega)) (hx.mono (by omega)) (hy.mono (by omega))
      (fit _) (fit _) (fit _) (fit _) (fit _) hkey (fun s _ => hq' s _ _)
      (fun _ _ => hb _) (fun _ _ => hb _)
  obtain ⟨b, hb, he⟩ := conjunction h1 hf (fun s i => (test_le ..).trans_lt h2)
  refine ⟨b, hb, fun s => ?_⟩
  rw [he, decide_eq_decide, ← ht, valid_iff_check]
  constructor
  · intro h p' hp'
    obtain ⟨i, rfl⟩ := hcover s p' hp'
    exact (test_eq ..).mp (h i)
  · intro h i
    exact (test_eq ..).mpr (h _ (hp s i))

end OAI.LinearAlgebra.MatrixExponent.Processor.Vector.packed
end

/-!
# Pair lengths and processor offsets for accepted reports

The register bound need only hold at the guaranteed input reports.
All circuit statements still involve a single computation independent
of the report.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Classical Diagonal Install Coloring
variable {F S I : Type} [Field F] [Fintype I] {N l n h r d w : ℕ}
  [LinearOrder (Name n r)] (A : Expansion F n h) (hn : 2 ≤ n)
  (fa : Machine.Ports N l l → Label n r)

/-- Bounds with slack so all addresses in the table fit in a register. -/
structure Limits (A : Expansion F n h) (N r d w : ℕ) : Prop where
  large : 100000000 ≤ w
  cube : 2 ^ n ≤ w
  bits : N ≤ 2 ^ w
  pos : 0 < r
  power : r ^ (16 * n) ≤ 2 ^ w
  pairs : (3 * r) ^ 5 ≤ 2 ^ w
  selectors : Fintype.card A.I ≤ w
  charge : ∀ i z, 512 * A.chargeBits i z ≤ w
  packets : Fintype.card (Packet n r d) < (2 ^ w) ^ 8
  queries : Fintype.card (Query n r) ≤ 2 ^ w
  counts : Fintype.card (A.CountBit r d) ≤ 2 ^ w

private theorem capacity_bound {X Y Z w : ℕ} (hX : X ≤ 2 ^ w) (hY : Y ≤ 2 ^ w) (hZ : Z ≤ 2 ^ w) :
    X + 4 * 2 ^ w * w + Z * w + (X + 2 * Y + 2 ^ w * w ^ 48) ≤ 2 ^ w * (100 + w) ^ 49 := by
  have he : 1 + w ≤ (100 + w) ^ 48 :=
    (by omega : 1 + w ≤ 100 + w) |>.trans (Nat.le_pow (by decide : 0 < 48))
  have hp : w ^ 48 ≤ (100 + w) ^ 48 := by gcongr; omega
  calc
    _ ≤ 2 ^ w + 4 * 2 ^ w * w + 2 ^ w * w + (2 ^ w + 2 * 2 ^ w + 2 ^ w * w ^ 48) := by gcongr
    _ = 2 ^ w * (4 + 5 * w + w ^ 48) := by ring
    _ ≤ 2 ^ w * ((100 + w) ^ 48 * 6) := by apply Nat.mul_le_mul_left; omega
    _ ≤ _ := by rw [show (100 + w) ^ 49 = (100 + w) ^ 48 * (100 + w) from pow_succ ..]; gcongr; omega

theorem packed_lengths (hw : Limits A N r d w) (hi : Fintype.card I ≤ 2 ^ w)
    (inp : S → I → Bool) (idx : A.CountBit r d → I) (rep : S → A.Report r d) (i : Fin n)
    (hc : ∀ s, (rep s).1 = i) (he : ∀ s, inp s ∘ idx = A.countBits (rep s))
    (q : B w → Query n r) :
    Vector.packed (U := Vector.raw I) F inp
      (fun s j => addressSum A hn fa (rep s).1 (q j) (A.countBits (rep s))) 49 := by
  have hg := (addresses_size A hn fa i hw.large hw.bits hw.pos hw.power hw.cube hw.selectors
    (hw.charge i) hw.packets).1.pull idx
  refine Vector.packed.reshape _ q hg (capacity_bound hi hw.counts hw.queries) ?_
  intro s j b
  rw [he, hc]
  rfl

variable [Fintype F] {t B : ℕ} {P : Processor.Format N l t n r h}
  {M : Bank (Fin n)} {A hn} (C : Controller P A hn M B)

namespace Controller

def pairCount (R : P.Reports A hn B) : Fin (3 * r) → Fin (3 * r) → ℕ :=
  Links.count (Encoded.left (A.extraSrc hn N R.1 (Worker.index r) (Pin.src (P.route A hn B R)))
    (A.extraDst hn N R.1 (Worker.index r) (Pin.dst (P.route A hn B R))) (A.extraSize R.1))
    (Encoded.right (A.extraSrc hn N R.1 (Worker.index r) (Pin.src (P.route A hn B R)))
    (A.extraDst hn N R.1 (Worker.index r) (Pin.dst (P.route A hn B R))) (A.extraSize R.1))

omit [LinearOrder (Name n r)] in
include C in
theorem pairSum (R : P.Reports A hn B) (u : Fin (3 * r)) :
    ∑ v, pairCount R u v ≤ N / 64 :=
  Encoded.count_bound _ _ _
    (A.extra_bound hn N R.1 (Worker.index r) R.2.2 _ _ (C.pins R.1)) u

variable [NeZero (3 * r)] (hw : Limits A N r (B * P.count) w) (hi : Fintype.card I ≤ 2 ^ w)
  (inp : S → I → Bool) (idx : A.CountBit r (B * P.count) → I)
  (rep : S → P.Reports A hn B) (i : Fin n)
  (hc : ∀ s, (rep s).1.1 = i) (he : ∀ s, inp s ∘ idx = A.countBits (rep s).1)

omit [Fintype F] in
include hw hi hc he in
theorem packed_count :
    Vector.packed (U := Vector.raw I) F inp (Vector.matrix w (fun s => pairCount (rep s))) 49 := by
  let get (u : Coloring.B w) : Query n r :=
    ((Vector.atPair (3 * r) u).1, (Vector.atPair (3 * r) u).2, none)
  have hp := packed_lengths A hn P.colors hw hi inp idx (fun s => (rep s).1) i hc he get
  convert hp using 1
  funext s j
  unfold Vector.matrix get
  rw [addressSum_total]
  exact (grouping P.colors A hn (rep s).1).channels.count _ _

include C hw hi hc he in
theorem packed_skip :
    Vector.packed (U := Vector.raw I) F inp (Vector.matrix w (fun s => Links.skip (pairCount (rep s)))) 62 := by
  apply (packed_count hw hi inp idx rep i hc he).skip hw.pairs
  intro s u v
  have ht : pairCount (rep s) u v ≤ N / 64 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans (C.pairSum _ u)
  have := Nat.lt_two_pow_self (n := w)
  have := hw.large
  have := hw.bits
  omega

end Controller
end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # Inspecting arbitrary endpoint metadata in parallel -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Classical Diagonal Install

variable {F S I : Type} [Field F] [Fintype I] {N l n h r d w : ℕ}
  [LinearOrder (Name n r)] (A : Expansion F n h) (hn : 2 ≤ n)
  (fa : Machine.Ports N l l → Label n r)

include fa in
theorem packed_observe (hw : Limits A N r d w) (hi : Fintype.card I ≤ 2 ^ w)
    (inp : S → I → Bool) (idx : A.CountBit r d → I) (rep : S → A.Report r d) (i : Fin n)
    (hc : ∀ s, (rep s).1 = i) (he : ∀ s, inp s ∘ idx = A.countBits (rep s))
    (keys : Coloring.B w → Name n r) (f : Coloring.B w → Worker r → Worker r → ℕ) :
    Vector.packed (U := Vector.raw I) F inp (fun s j =>
      f j (descriptor A hn N (rep s) (keys j)).1 (descriptor A hn N (rep s) (keys j)).2.1) 49 := by
  let read (t : Fin r → Bool) (p : Coloring.B w × slots (word w)) :=
    let q := pairOf hn i t (keys p.1)
    digits w (f p.1 q.1 q.2) p.2
  have hr : Depends read 3 := by
    intro p
    obtain ⟨T, hT, h⟩ := support hn i (keys p.1)
    exact ⟨T, hT, fun x y he => by unfold read; rw [h x y he]⟩
  have hg := (addresses_size A hn fa i hw.large hw.bits hw.pos hw.power hw.cube hw.selectors
    (hw.charge i) hw.packets).2.pull idx
  apply Vector.packed.of_net _ (hg.comp (hr.bnet F))
  · have h₁ : r ≤ 2 ^ w := (Nat.le_pow (by omega : 0 < 16 * n)).trans hw.power
    have h₂ : 5 + 135 * w ≤ (100 + w) ^ 48 := by
      refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 48))
      ring_nf
      omega
    have h₃ : w ^ 48 ≤ (100 + w) ^ 48 := by gcongr; omega
    simp only [Fintype.card_prod (Coloring.B w), Fintype.card_fin, card_slots, wd_word]
    calc
      _ ≤ 2 ^ w + 2 ^ w * w + (2 ^ w + 2 * 2 ^ w + 2 ^ w * w ^ 48 + (2 ^ w + 134 * (2 ^ w * w))) := by
        change _ + _ + (_ + 2 * Fintype.card (A.CountBit r d) + _ + (_ + 134 * _)) ≤ _
        have := hw.counts
        gcongr
      _ = 2 ^ w * (5 + 135 * w + w ^ 48) := by ring
      _ ≤ 2 ^ w * ((100 + w) ^ 48 * 2) := by apply Nat.mul_le_mul_left; omega
      _ ≤ _ := by rw [pow_succ (100 + w) 48]; gcongr; omega
  · intro s j k
    change read (A.groupFlags N i (inp s ∘ idx)) (j, k) = _
    simp only [read, he, ← hc s, pairOf_report]

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # Checking relay consistency directly from the public input bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal Install Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B)

structure Invocation (i : Fin n) where
  site : Fin (3 * r)
  script : M.Bits F → Bool
  report : P.Reports A hn B
  physical : Fin (N / 4) → Bool
  cut : report.val.1 = i
  feasible : A.feasible hn report.val

variable {i : Fin n}

def input (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) :
    Machine.Ports N l l → Bool :=
  Sum.elim (C.code (some (s.site, s.script)))
    (Sum.elim (A.encodeReport hn N r (B * P.count) l C.fits (some s.report)) s.physical)

def countPort (c : A.CountBit r (B * P.count)) : Machine.Ports N l l :=
  .inr (.inl (A.reportPort _ _ _ C.fits (.inr (.inr c))))

theorem counts_eq (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) :
    C.input s ∘ C.countPort = A.countBits s.report.val :=
  funext fun j => A.encodeReport_count _ _ _ _ _ _ _ j

theorem worker_net (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
    (hr : 3 * r ≤ 2 ^ w) :
    packed (U := raw _) F (C.input (i := i)) (fun s (_ : Coloring.B w) => s.site.val) 5 := by
  let read : Fin (3 * r) → Machine.Ports N l l :=
    fun j => .inl (M.literalPort F l r C.literal (.inr (.inl j)))
  let f (x : Machine.Ports N l l → Bool) (t : Unit × slots (word w)) :=
    digits w (∑ j, if x (read j) then j.val else 0) t.2
  have hn := (BNet.pull (Register.weighted F w (fun j : Fin (3 * r) => j.val)) read).rename
    (.refl _) (Equiv.uniqueProd _ Unit).symm
  apply packed.reshape f (fun _ => ()) hn
  · simp only [Fintype.card_unit, Fintype.card_fin]
    have he : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    have hs : 50000 * (w + 1) ≤ (100 + w) ^ 5 := by ring_nf; omega
    have hc := Nat.mul_le_mul_left (2 ^ w) hs
    nlinarith only [hc, hr, hi, he, Nat.mul_le_mul_right w hr, Nat.mul_le_mul_right w he]
  · intro s j b
    simp only [f, input, read, Sum.elim_inl, code, Bank.literalCode_worker, decide_eq_true_eq,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [Fintype F] in
theorem pairSymm (R : P.Reports A hn B) (u v : Fin (3 * r)) : pairCount R u v = pairCount R v u :=
  Links.count_symm _ _ _ _

variable [NeZero (3 * r)] [LinearOrder (Name n r)]

def relay (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) :=
  Links.valid (pairSymm s.report) (C.pairSum s.report) C.links s.site s.physical

/-- One circuit works for all feasible reports, processor identifiers
and scripts at this cut. It pins unused slots and checks every relay. -/
theorem relay_net (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (i : Fin n) :
    ∃ t : (Machine.Ports N l l → Bool) → Unit → Bool,
      BNet F t (2 ^ w * (100 + w) ^ (62 + 416)) ∧ ∀ s, t (C.input (i := i) s) () = decide (C.relay s) := by
  let X := Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i
  have hg := packed_count hw hi C.input C.countPort (fun s : X => s.report) i Invocation.cut (C.counts_eq)
  have hs := C.packed_skip hw hi C.input C.countPort (fun s : X => s.report) i Invocation.cut (C.counts_eq)
  have hr := hw.pos
  have he := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  obtain ⟨f, hf, hf'⟩ := packed.valid (u := fun s : X => s.site) (c := 62) (by omega)
    C.links hw.bits (fun s : X => pairSymm s.report) (fun s : X => C.pairSum s.report)
    (hg.mono (by decide)) hs (he.mono (by decide)) (fun j => .inr (.inr j))
  exact ⟨f, hf, fun s => hf' s⟩

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-!
# Separating bit and class symbols at one worker

A shared bit has exactly one specified physical address. Private
bits and class symbols remain independent summation variables.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

abbrev Bit (P : Format N l d n r h) (B : ℕ) := Pin N l l r ⊕ (Position n r (B * P.count) h × Bool)
abbrev Edge (P : Format N l d n r h) (B : ℕ) := Pin N l l r ⊕ Expansion.Edge n r (B * P.count) h

def wrap : Bit P B → Edge P B
  | .inl q => .inl q
  | .inr q => .inr (.inl q)

abbrev source (s : X) := A.extraSrc hn N s.report.1 (Worker.index r) (Pin.src (P.route A hn B s.report))
abbrev target (s : X) := A.extraDst hn N s.report.1 (Worker.index r) (Pin.dst (P.route A hn B s.report))
abbrev width (s : X) : Edge P B → ℕ := A.extraSize s.report.1
abbrev workerAt (s : X) := (Worker.index r).symm s.site
abbrev incident (s : X) (e : Edge P B) := source s e = s.site ∨ target s e = s.site

def receive (s : X) (z : Encoded.Bits (source s) (target s) (width s)) (he : incident s z.1.val) :=
  s.physical (Encoded.location (source s) (target s) (width s)
    (A.extra_bound hn N s.report.1 (Worker.index r) s.report.2.2 _ _ (C.pins s.report.1))
    C.links (C.number s.report) s.site z he)

def physicalBit (s : X) (e : Edge P B) (j : ℕ) : Bool :=
  if h : source s e ≠ target s e ∧ incident s e ∧ j < width s e then
    C.receive s ⟨⟨e, h.1⟩, ⟨j, h.2.2⟩⟩ h.2.1 else false

abbrev LocalBit (s : X) := {q : Bit P B // incident s (wrap q)}

def fullBit (s : X) (x : LocalBit s → Bool) (q : Bit P B) :=
  if h : incident s (wrap q) then x ⟨q, h⟩ else false

def Matches (s : X) (x : LocalBit s → Bool) : Prop :=
  ∀ q, source s (wrap q.val) ≠ target s (wrap q.val) → x q = C.physicalBit s (wrap q.val) 0

abbrev Classes (s : X) := PacketKernel.Incident A hn N s.report.1 (workerAt s)
abbrev Symbols (s : X) := PacketKernel.Family A hn N s.report.1 (workerAt s)
abbrev Local (s : X) :=
  Encoded.Local (source s) (target s) (A.ExtraSymbol hn N s.report.1) s.site

omit [Fintype F] in
theorem class_here (s : X) (c : Class r) : incident s (.inr (.inr c)) ↔
    A.src hn N s.report.1 (.inr c) = workerAt s ∨ A.dst hn N s.report.1 (.inr c) = workerAt s := by
  simp only [workerAt, incident, source, target, Expansion.extraSrc, Expansion.extraDst,
    Function.comp_apply, Sum.elim_inr, Equiv.eq_symm_apply]

def localEquiv (s : X) : (LocalBit s → Bool) × Symbols s ≃ Local s where
  toFun y
    | ⟨.inl j, h⟩ => y.1 ⟨.inl j, h⟩
    | ⟨.inr (.inl j), h⟩ => y.1 ⟨.inr j, h⟩
    | ⟨.inr (.inr c), h⟩ => y.2 ⟨c, (class_here s c).mp h⟩
  invFun x := (fun
    | ⟨.inl j, h⟩ => x ⟨.inl j, h⟩
    | ⟨.inr j, h⟩ => x ⟨.inr (.inl j), h⟩,
    fun c => x ⟨.inr (.inr c.val), (class_here s _).mpr c.property⟩)
  left_inv y := by
    apply Prod.ext
    · funext k; rcases k with ⟨j|j, h⟩ <;> rfl
    · rfl
  right_inv x := by funext k; rcases k with ⟨j|j|j, h⟩ <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-!
# A fixed-size table of potentially incident slot keys

A home or station worker uses just its coordinate slice of the
possible endpoints. A packet worker instead uses the auxiliary
coordinate of the first template label. The size is the same for
all three roles, regardless of the heavy set.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Spectral Classical Finset
abbrev SlotKey (n r : ℕ) := Template n r × Cube n × Bool

namespace SlotKey
variable {n r h t : ℕ}

def key (p : Position n r t h × Bool) : SlotKey n r := (p.1.1.1, p.1.2.1, p.2)
def atRow (k : SlotKey n r) (i : Fin t) (j : Fin h) : Position n r t h × Bool :=
  (((k.1, i), k.2.1, j), k.2.2)

def label (k : SlotKey n r) := corner k.1 (if k.2.2 then Cube.flip univ k.2.1 else k.2.1)

variable (hn : 2 ≤ n) (i : Fin n)

def focus (u : Worker r) (k : SlotKey n r) : Fin r :=
  match u with
  | .home _ => k.label i
  | .station _ => k.label (other hn i)
  | .packet _ => k.1.1 (other hn i)

abbrev Visible (u : Worker r) := {k : SlotKey n r // focus hn i u k = Layout.symbol u}

private theorem template_uniform (j : Fin n) (b : Bool) (g : Fin r) :
    multiplicity (fun t : Template n r => group t j b) g * r = Fintype.card (Template n r) := by
  have h := group_uniform (d := 1) j b g
  let e := Equiv.prodUnique (Template n r) (Fin 1)
  have hf : multiplicity (fun t : Packet n r 1 => group t.1 j b) g =
      multiplicity (fun t : Template n r => group t j b) g :=
    Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
  rwa [hf, Fintype.card_congr e] at h

theorem visible_uniform (u : Worker r) :
    Fintype.card (Visible hn i u) * r = Fintype.card (SlotKey n r) := by
  have h (x : Cube n × Bool) :
      multiplicity (fun t : Template n r => focus hn i u (t, x)) (Layout.symbol u) * r =
        Fintype.card (Template n r) := by
    cases u with
    | home g => exact template_uniform i ((if x.2 then Cube.flip univ x.1 else x.1) i) g
    | station g =>
      exact template_uniform (other hn i)
          ((if x.2 then Cube.flip univ x.1 else x.1) (other hn i)) g
    | packet g => exact template_uniform (other hn i) false g
  have he : Fintype.card (Visible hn i u) =
      ∑ x : Cube n × Bool, multiplicity (fun t : Template n r => focus hn i u (t, x)) (Layout.symbol u) := by
    simp only [Visible, Diagonal.multiplicity, Fintype.card_subtype]
    have hw (p : SlotKey n r → Prop) [DecidablePred p] :
        (univ.filter p).card = ∑ x, if p x then 1 else 0 := by simp
    rw [hw, Fintype.sum_prod_type, sum_comm]
    simp
  rw [he, sum_mul]
  simp only [h, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  rw [Fintype.card_prod (Template n r), mul_comm]

def count (n r : ℕ) := Fintype.card (SlotKey n r) / r

def enumerate (u : Worker r) : Fin (count n r) ≃ Visible hn i u :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, count, ← visible_uniform hn i u]
    exact Nat.mul_div_cancel _ (Layout.symbol u).pos)

variable {F : Type} [Field F] (A : Expansion F n h) (N : ℕ) (R : A.Report r t)

theorem visible_src (q : Position n r t h × Bool) :
    let u := A.src hn N R (.inl q)
    focus hn R.1 u (key q) = Layout.symbol u := by
  rcases q with ⟨p, b⟩
  simp only [Expansion.src, Expansion.owner]
  split <;> rfl

theorem visible_dst (q : Position n r t h × Bool) :
    let u := A.dst hn N R (.inl q)
    focus hn R.1 u (key q) = Layout.symbol u := by
  rcases q with ⟨p, b⟩
  simp only [Expansion.dst]
  split
  · exact visible_src hn A N R (p, b)
  · rfl

end SlotKey
end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # Separating the bit and class checks in the physical input -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

abbrev Received (v : Local s) :=
  Encoded.receives (source s) (target s) (A.ExtraSymbol hn N s.report.1) (width s)
    (A.extraCode hn N s.report.1)
    (A.extra_bound hn N s.report.1 (Worker.index r) s.report.2.2 _ _ (C.pins s.report.1))
    C.links (C.number s.report) s.site s.physical v

private theorem received_iff (v : Local s) :
    C.Received s v ↔ ∀ (e : Edge P B) (he : incident s e), source s e ≠ target s e →
      ∀ j, A.extraCode hn N s.report.1 e (v ⟨e, he⟩) j = C.physicalBit s e j.val := by
  have atBit (e : Edge P B) (hi : incident s e) (he : source s e ≠ target s e)
      (j : Fin (width s e)) : C.physicalBit s e j.val = C.receive s ⟨⟨e, he⟩, j⟩ hi := by
    rw [physicalBit, dif_pos ⟨he, hi, j.isLt⟩]
  constructor
  · intro h e hi he j
    rw [atBit e hi he j]
    exact h ⟨e, he⟩ hi j
  · rintro h ⟨e, he⟩ hi j
    exact (h e hi he j).trans (atBit e hi he j)

def streams (z : Symbols s) : Prop :=
  ∀ c : Classes s, A.src hn N s.report.1 (.inr c.val) ≠ A.dst hn N s.report.1 (.inr c.val) →
    ∀ j, A.alphabetCode hn N s.report.1 c.val (z c) j = C.physicalBit s (.inr (.inr c.val)) j.val

theorem received_split (x : LocalBit s → Bool) (z : Symbols s) :
    C.Received s (localEquiv s (x, z)) ↔ C.Matches s x ∧ C.streams s z := by
  rw [received_iff]
  constructor
  · intro h
    constructor
    · rintro ⟨e|e, hi⟩ he
      · exact h (.inl e) hi he (0 : Fin 1)
      · exact h (.inr (.inl e)) hi he (0 : Fin 1)
    · intro c he j
      exact h (.inr (.inr c.val)) ((class_here s _).mpr c.2) ((Worker.index r).injective.ne he) j
  · rintro ⟨hx, hz⟩ (e|e|c) hi he j
    · change Fin 1 at j
      rw [Fin.eq_zero j]
      exact hx ⟨.inl e, hi⟩ he
    · change Fin 1 at j
      rw [Fin.eq_zero j]
      exact hx ⟨.inr e, hi⟩ he
    · exact hz ⟨c, (class_here s c).mp hi⟩ (fun h => he (congrArg (Worker.index r) h)) j

omit [Fintype F] in
theorem symbols_exist :
    Nonempty ((e : Edge P B) → A.ExtraSymbol hn N s.report.1 e) :=
  (A.feasible_symbols hn s.report.1 N).mp s.feasible

/-- This is the extension in the localization of a vertex table. -/
def extendLocal (x : LocalBit s → Bool) (z : Symbols s) (e : Edge P B) :
    A.ExtraSymbol hn N s.report.1 e :=
  if he : incident s e then localEquiv s (x, z) ⟨e, he⟩ else (choice (symbols_exist s)) e

def localAssignment (x : LocalBit s → Bool) (z : Symbols s) : A.Assignment hn N s.report.1 :=
  fun e => extendLocal s x z (.inr e)

omit [Fintype F] in
theorem assigned_class (x : LocalBit s → Bool) (z : Symbols s) (c : Classes s) :
    localAssignment s x z (.inr c.val) = z c := by
  unfold localAssignment extendLocal
  rw [dif_pos ((class_here s c.val).mpr c.2)]
  rfl

omit [Fintype F] in
theorem fullBit_at (x : LocalBit s → Bool) (q : Bit P B) (he : incident s (wrap q)) :
    fullBit s x q = x ⟨q, he⟩ := by rw [fullBit, dif_pos he]

omit [Fintype F] in
theorem assigned_row (x : LocalBit s → Bool) (z : Symbols s) (p : Position n r (B * P.count) h × Bool)
    (hp : incident s (.inr (.inl p))) :
    localAssignment s x z (.inl p) = fullBit s x (.inr p) := by
  unfold localAssignment extendLocal
  rw [dif_pos hp, fullBit_at s x (.inr p) hp]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Processor.LocalBank -/

/-!
# Uniform classes and their member order

The three labels use distinct keys. Once these are specified, all
other keys and the repetition index are unrestricted.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
open Diagonal Classical
variable {F : Type} [Field F] {n h r d : ℕ}

abbrev OrderedTemplate (n r : ℕ) := Lex (Lex (Label n r) × Lex (Label n r))

def templateClass (hn : 2 ≤ n) (i : Fin n) (p : Template n r) : Class r :=
  (group p i false, group p i true, group p (other hn i) false)

abbrev Templates (hn : 2 ≤ n) (i : Fin n) (c : Class r) :=
  {s : OrderedTemplate n r // templateClass hn i s = c}

def templates (n r : ℕ) := (r ^ n) ^ 2 / r ^ 3

theorem templates_uniform (hn : 2 ≤ n) (i : Fin n) (c : Class r) :
    Fintype.card (Templates hn i c) * r ^ 3 = (r ^ n) ^ 2 := by
  let a : Key n := (i, false)
  let b : {j // j ≠ a} := ⟨(i, true), by simp [a]⟩
  let z : {j // j ≠ b} := ⟨⟨(other hn i, false), by simp [a, (other_ne hn i).symm]⟩,
    by intro he; have := congrArg (fun j => j.val.2) he; contradiction⟩
  let Z := {j // j ≠ z} → Fin r
  let e₁ := (symbols n r).trans (Equiv.funSplitAt a (Fin r))
  let e₂ := ((Equiv.funSplitAt b (Fin r)).trans
    ((Equiv.refl _).prodCongr (Equiv.funSplitAt z (Fin r)))).trans (Equiv.prodAssoc _ _ _).symm
  let e : Template n r ≃ Class r × Z :=
    (e₁.trans ((Equiv.refl _).prodCongr e₂)).trans (Equiv.prodAssoc _ _ _).symm
  have he (t) : (e t).1 = templateClass hn i t := rfl
  let f : Templates hn i c ≃ Z :=
    { toFun := fun t => (e t.val).2
      invFun := fun j => ⟨e.symm (c, j), by rw [← he, e.apply_symm_apply]⟩
      left_inv := fun t => Subtype.ext (e.symm_apply_eq.mpr (Prod.ext t.2.symm rfl))
      right_inv := fun j => congrArg Prod.snd (e.apply_symm_apply (c, j)) }
  rw [Fintype.card_congr f]
  have hc : Fintype.card (Class r) = r ^ 3 := by simp [Diagonal.Class]; ring
  have ht : Fintype.card (Template n r) = (r ^ n) ^ 2 := by simp [Template, Label, pow_two]
  rw [← ht, Fintype.card_congr e, Fintype.card_prod, hc, mul_comm]

theorem card_templates (hn : 2 ≤ n) (i : Fin n) (c : Class r) :
    Fintype.card (Templates hn i c) = templates n r :=
  Nat.eq_div_of_mul_eq_left (pow_ne_zero _ c.1.pos.ne') (templates_uniform hn i c)

def templateIndex (hn : 2 ≤ n) (i : Fin n) (c : Class r) :
    Fin (templates n r) ≃o Templates hn i c :=
  Fintype.orderIsoFinOfCardEq _ (card_templates hn i c)

variable (A : Expansion F n h) (hn : 2 ≤ n) (R : A.Report r d) (c : Class r)

private def separate : A.Members hn R c ≃ Templates hn R.1 c × Fin d where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun p := ⟨(p.1.val, p.2), p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem member_count : Fintype.card (A.Members hn R c) = templates n r * d := by
  rw [Fintype.card_congr (separate A hn R c), Fintype.card_prod, card_templates, Fintype.card_fin]

theorem members_uniform :
    Fintype.card (A.Members hn R c) * r ^ 3 = Fintype.card (Packet n r d) := by
  rw [member_count, ← card_templates hn R.1 c, mul_right_comm, templates_uniform hn R.1 c]
  simp [Packet, Template, Label, pow_two]

private theorem row_major_le {k : ℕ} (x y : Fin k) (i j : Fin d) :
    finProdFinEquiv (x, i) ≤ finProdFinEquiv (y, j) ↔ x < y ∨ x = y ∧ i ≤ j := by
  have lt (x y : Fin k) (i j : Fin d) (h : x < y) :
      finProdFinEquiv (x, i) < finProdFinEquiv (y, j) := by
    change i.val + d * x.val < j.val + d * y.val
    have := Nat.mul_le_mul_left d (show x.val + 1 ≤ y.val from h)
    rw [mul_add, mul_one] at this
    omega
  rcases lt_trichotomy x y with h | rfl | h
  · exact iff_of_true (lt _ _ _ _ h).le (.inl h)
  · simp only [lt_self_iff_false, true_and, false_or, Fin.le_iff_val_le_val,
      finProdFinEquiv_apply_val, add_le_add_iff_right]
  · exact iff_of_false (lt _ _ _ _ h).not_ge (by omega)

/-- Enumerate templates in order and vary the repetition index fastest. -/
def memberIndex : MemberOrder A hn R c (templates n r * d) where
  toEquiv := (finProdFinEquiv.symm.trans ((templateIndex hn R.1 c).toEquiv.prodCongr (.refl _))).trans
    (separate A hn R c).symm
  map_rel_iff' := by
    intro a b
    obtain ⟨⟨x, i⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨y, j⟩, rfl⟩ := finProdFinEquiv.surjective b
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    let e := templateIndex hn R.1 c
    change toLex ((e x).val, i) ≤ toLex ((e y).val, j) ↔ _
    rw [Prod.Lex.toLex_le_toLex, row_major_le]
    have hh : (e x).val < (e y).val ↔ x < y := e.lt_iff_lt
    simp only [hh, Subtype.val_inj, e.injective.eq_iff]

theorem memberIndex_div_mod (j : Fin (templates n r * d)) :
    (memberIndex A hn R c j).val =
      ((templateIndex hn R.1 c j.divNat).val, j.modNat) := rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

section
/-!
# Reserving a quadratic number of packet classes

An incident class contains the worker's label in at least one of
its three coordinates. Use the first match to break ties.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
open Diagonal

abbrev Spot (r : ℕ) := Fin 3 × Fin r × Fin r

theorem card_spot (r : ℕ) : Fintype.card (Spot r) = 3 * r ^ 2 := by simp [Spot, pow_two]

variable {r : ℕ}

def candidate (u : Worker r) (j : Spot r) : Class r :=
  if j.1 = 0 then (Layout.symbol u, j.2) else
  if j.1 = 1 then (j.2.1, Layout.symbol u, j.2.2) else (j.2.1, j.2.2, Layout.symbol u)

def locate (u : Worker r) (c : Class r) : Spot r :=
  if c.1 = Layout.symbol u then (0, c.2) else
  if c.2.1 = Layout.symbol u then (1, c.1, c.2.2) else (2, c.1, c.2.1)

variable {F : Type} [Field F] {n h d : ℕ}
  (A : Expansion F n h) (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (u : Worker r)

private theorem candidate_locate (c : Incident A hn N R u) :
    candidate u (locate u c.val) = c.val := by
  obtain ⟨⟨x, y, z⟩, he⟩ := c
  have h : x = Layout.symbol u ∨ y = Layout.symbol u ∨ z = Layout.symbol u := by
    simp only [Expansion.src, Expansion.dst] at he
    split_ifs at he <;> rcases he with rfl | rfl <;> simp [Layout.symbol]
  unfold locate
  split_ifs <;> simp_all [candidate]

def index : Incident A hn N R u ↪ Spot r where
  toFun := fun c => locate u c.val
  inj' := fun c d h => Subtype.ext <|
    (candidate_locate A hn N R u c).symm.trans
      ((congrArg (candidate u) h).trans (candidate_locate A hn N R u d))

@[simp] theorem candidate_index (c : Incident A hn N R u) :
    candidate u (index A hn N R u c) = c.val :=
  candidate_locate A hn N R u c

def active (j : Spot r) : Prop :=
  let c := candidate u j
  (A.src hn N R (.inr c) = u ∨ A.dst hn N R (.inr c) = u) ∧ locate u c = j

theorem active_iff (j : Spot r) :
    active A hn N R u j ↔ ∃ c, index A hn N R u c = j := by
  constructor
  · rintro ⟨hc, hj⟩
    exact ⟨⟨candidate u j, hc⟩, hj⟩
  · rintro ⟨c, rfl⟩
    unfold active
    rw [candidate_index]
    exact ⟨c.property, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

/-!
# A fixed batch of class kernels at each worker

A worker reserves three grids indexed by two group names. An enabled
slot computes the kernel for its class. Disabled slots return one.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
open Diagonal Install Classical Finset

def Mode.bits (s : Mode) (j : Fin 2) : Bool :=
  if j = 0 then s.share else match s with
    | .side x => x
    | .both => true
    | .joint => false

def Mode.read (x : Fin 2 → Bool) : Mode :=
  if x 0 then .side (x 1) else if x 1 then .both else .joint

@[simp] theorem Mode.read_bits (s : Mode) : Mode.read s.bits = s := by
  cases s <;> rfl

variable {F : Type} [Field F] {n h p w r d N : ℕ} (A : Expansion F n h)

abbrev Frame (p w : ℕ) := Unit ⊕ Fin 2 ⊕ Given A p w (height A p)

def frame (i : Fin n) (x : Frame A p w → Bool) :=
  if x (.inl ()) then closed A i (Mode.read (fun j => x (.inr (.inl j))))
    (fun j => x (.inr (.inr j))) else 1

def batch (i : Fin n) (x : Spot r × Frame A p w → Bool) :=
  ∏ j, frame A i (fun k => x (j, k))

def frameRate := 4 + Fintype.card (Bool × Spectral.Cube n × Fin h) +
  Fintype.card A.I + 2 * rowSize A

theorem frame_width : Fintype.card (Frame A p w) ≤ frameRate A * (1 + p) * (1 + w) := by
  have hh := (height_bounds A p).2
  simp only [Frame, Given, PackCode.Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, frameRate]
  ring_nf at hh ⊢
  omega

def batchRate := 3000 * (rate A + Fintype.card (Code A) + frameRate A)

theorem batch_net (i : Fin n) (hp : p < 2 ^ w) :
    Weight F (batch (p := p) (w := w) (r := r) A i)
      (batchRate A * r ^ 2 * (1 + p) * (1 + w) ^ 3) := by
  have k := (closed_net A i Mode.read hp).branch
  have hf : Weight F (frame (p := p) (w := w) A i)
      (1000 * (rate A + Fintype.card (Code A) + frameRate A) * (1 + p) * (1 + w) ^ 3) := by
    apply k.mono
    have hh := frame_width (p := p) (w := w) A
    rw [Fintype.card_sum, Fintype.card_unit] at hh
    ring_nf at hh ⊢
    omega
  have ht := Weight.sigma_prod (fun _ : Spot r => frame A i) (fun _ => hf)
  convert ht.rename (Equiv.sigmaEquivProd _ _) using 1 <;> try rfl
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, card_spot, batchRate]
  ring

/-- The active slots are exactly the incident classes, each represented once. -/
theorem batch_eq (hn : 2 ≤ n) (R : A.Report r d) (u : Worker r)
    (x : Spot r × Frame A p w → Bool)
    (ha : ∀ j, x (j, .inl ()) = true ↔ active A hn N R u j)
    (hm : ∀ c, Mode.read (fun j => x (index A hn N R u c, .inr (.inl j))) =
      modeAt A hn N R u c.val) :
    batch A R.1 x = ∏ c : Incident A hn N R u,
      closed A R.1 (modeAt A hn N R u c.val) (fun j => x (index A hn N R u c, .inr (.inr j))) := by
  let idx := index A hn N R u
  have h₀ (j : Spot r) (hj : ¬∃ c, idx c = j) : frame A R.1 (fun k => x (j, k)) = 1 := by
    have h : x (j, .inl ()) ≠ true := fun h => hj ((active_iff A hn N R u j).mp ((ha j).mp h))
    exact if_neg h
  unfold batch
  rw [prod_padded idx _ h₀]
  apply prod_congr rfl
  intro c _
  have h := (ha (idx c)).mpr ((active_iff A hn N R u _).mpr ⟨c, rfl⟩)
  simp only [frame, h, ite_true, idx, hm]

end OAI.LinearAlgebra.MatrixExponent.Processor.PacketKernel
end

/-!
# Random access to the scheduled channels

Compute the endpoints and the starting position of every requested
channel. The requests themselves can depend on the input.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Coloring Classical
variable {F S I : Type} [Field F] [Fintype I] {N l n h r d w c : ℕ}
  [LinearOrder (Name n r)] (A : Expansion F n h) (hn : 2 ≤ n)
  (fa : Machine.Ports N l l → Label n r)

def request (N : ℕ) (R : A.Report r d) (j : Name n r) : Query n r :=
  (Worker.index r (descriptor A hn N R j).1, Worker.index r (descriptor A hn N R j).2.1, some j)

def baseAddress (R : A.Report r d) (j : Name n r) : ℕ :=
  addressSum A hn fa R.1 (request A hn N R j) (A.countBits R)

variable (hw : Limits A N r d w) (hi : Fintype.card I ≤ 2 ^ w)
  (inp : S → I → Bool) (idx : A.CountBit r d → I) (rep : S → A.Report r d) (i : Fin n)
  (hc : ∀ s, (rep s).1 = i) (he : ∀ s, inp s ∘ idx = A.countBits (rep s))
  (keys : S → B w → Name n r) (row : Name n r ↪ B w)
  (hk : Vector.packed (U := Vector.raw I) F inp (fun s j => (row (keys s j)).val) c)

include hw hi hc he hk fa in
theorem packed_request (f : Query n r → ℕ) :
    Vector.packed (U := Vector.raw I) F inp
      (fun s j => f (request A hn N (rep s) (keys s j))) (max 49 c + 10) := by
  have : Nonempty (Fin r) := ⟨⟨0, hw.pos⟩⟩
  have : Nonempty (Name n r) := ⟨.inl (.inr (fun _ => ⟨0, hw.pos⟩))⟩
  apply Vector.packed.fetch keys row (fun s j => f (request A hn N (rep s) j)) hk
  intro t
  exact packed_observe A hn fa hw hi inp idx rep i hc he t
    (fun j u v => f (Worker.index r u, Worker.index r v, some (t j)))

include hw hi hc he hk in
theorem packed_base :
    Vector.packed (U := Vector.raw I) F inp
      (fun s j => baseAddress A hn fa (rep s) (keys s j)) (max 49 c + 20) := by
  have : Nonempty (Fin (3 * r)) := ⟨⟨0, Nat.mul_pos (by decide) hw.pos⟩⟩
  obtain ⟨a⟩ : Nonempty (Query n r ↪ B w) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hw.queries)
  have hq := packed_request A hn fa hw hi inp idx rep i hc he keys row hk (fun j => (a j).val)
  have hb := Vector.packed.fetch (fun s j => request A hn N (rep s) (keys s j)) a
    (fun s j => addressSum A hn fa (rep s).1 j (A.countBits (rep s))) hq
    (packed_lengths A hn fa hw hi inp idx rep i hc he)
  exact hb.mono (by omega)

theorem grouping_address (R : A.Report r d)
    (z : Encoded.Bits (A.extraSrc hn N R (Worker.index r) (Pin.src (A.owner hn N R ∘ fa)))
      (A.extraDst hn N R (Worker.index r) (Pin.dst (A.owner hn N R ∘ fa))) (A.extraSize R)) :
    (grouping fa A hn R).channels.address z =
      baseAddress A hn fa R ((records fa h d).key z.1.val) +
        ((records fa h d).index z.1.val * A.extraSize R z.1.val + z.2.val) := by
  let p := grouping fa A hn R
  unfold Channels.address baseAddress request
  rw [addressSum_start, Records.Routing.channels_index, Records.Routing.channels_key]
  change start _ _ + _ = start (p.channels.widthAt (p.fromKey _) (p.toKey _)) _ + _
  rw [p.atSrc, p.atDst]

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # The class frames read the reported counts and the incident bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

open PacketKernel

abbrev packetRows (P : Format N l d n r h) (B : ℕ) := templates n r * (B * P.count)
abbrev countWidth (P : Format N l d n r h) (B : ℕ) := Nat.clog 2 (Fintype.card (Packet n r (B * P.count)) + 1)
abbrev FrameSlot (P : Format N l d n r h) (A : Expansion F n h) (B : ℕ) :=
  Spot r × Frame A (packetRows P B) (countWidth P B)

def given (x : LocalBit s → Bool) (c : Class r) :
    Given A (packetRows P B) (countWidth P B) (height A (packetRows P B)) → Bool
  | .inl (j, b, k) => fullBit s x (.inr (((memberIndex A hn s.report.val c j).val, k), b))
  | .inr (.inl (a, j)) => A.countBits s.report.val ((c, a), j)
  | .inr (.inr j) => C.physicalBit s (.inr (.inr c)) j.val

def frames (x : LocalBit s → Bool) (z : FrameSlot P A B) : Bool :=
  let c := candidate (workerAt s) z.1
  match z.2 with
  | .inl _ => decide (active A hn N s.report.val (workerAt s) z.1)
  | .inr (.inl j) => (modeAt A hn N s.report.val (workerAt s) c).bits j
  | .inr (.inr j) => C.given s x c j

private theorem supplied_given (x : LocalBit s → Bool) (z : Symbols s) (c : Classes s) :
    supplied A hn N s.report.val (workerAt s) (localAssignment s x z) c.val
      (memberIndex A hn s.report.val c.val) (C.given s x c.val) := by
  intro j b k hj
  let p := (((memberIndex A hn s.report.val c.val j).val, k), b)
  have ht : target s (.inr (.inl p)) = s.site := (Worker.index r).eq_symm_apply.mp hj
  exact (assigned_row s x z p (.inr ht)).symm

theorem batch_frames (x : LocalBit s → Bool) :
    batch A i (C.frames s x) =
      ∑ z : Symbols s, if C.streams s z then A.factor (localAssignment s x z) (workerAt s) else 0 := by
  let R := s.report.val
  let u := workerAt s
  let e (c : Classes s) := memberIndex A hn R c.val
  let f (c : Classes s) := C.given s x c.val
  have ha (j) : C.frames s x (j, .inl ()) = true ↔ active A hn N R u j := by
    simp only [frames, decide_eq_true_eq]; rfl
  have hm (c : Classes s) :
      Mode.read (fun j => C.frames s x (PacketKernel.index A hn N R u c, .inr (.inl j))) =
        modeAt A hn N R u c.val := by
    simp only [frames, R, u, candidate_index, Mode.read_bits]
  have hb := batch_eq A hn R u (C.frames s x) ha hm
  have h₁ : batch A i (C.frames s x) = ∏ c, closed A R.1 (modeAt A hn N R u c.val) (f c) := by
    simpa only [frames, R, u, candidate_index, f, s.cut] using hb
  have hs (z : Symbols s) : (∀ c, stream A (modeAt A hn N R u c.val)
      (fun j => f c (.inr (.inr j))) (z c)) ↔ C.streams s z := by
    unfold streams
    apply forall_congr'
    intro c
    unfold stream
    rw [modeAt_share]
    have hlen := (symbol_width A (e c) (z c)).trans (PacketKernel.capacity A (packetRows P B))
    have hmod (j : Fin (A.classWidth R c.val)) : (Fin.ofNat (2 ^ height A (packetRows P B)) j.val).val = j.val :=
      Nat.mod_eq_of_lt (j.isLt.trans_le hlen)
    simp only [f, given, hmod]; rfl
  rw [h₁, product_eq A hn N R u e f (localAssignment s x) (PacketKernel.capacity A _) (fun c z =>
    A.cnt_countBits R (c.val, z)) (assigned_class s x) (C.supplied_given s x)]
  apply Finset.sum_congr rfl
  intro z _
  exact if_congr (hs z) rfl rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! # The bank reads only incident input bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

def localPins (x : LocalBit s → Bool) : Pin N l l r → Bool := fullBit s x ∘ Sum.inl

def localRows (x : LocalBit s → Bool) : A.Assignment hn N s.report.1
  | .inl p => fullBit s x (.inr p)
  | .inr c => (choice (symbols_exist s)) (.inr (.inr c))

def bankData (x : LocalBit s → Bool) : M.Data → Bool :=
  P.fill M A hn B s.report (localRows s x) (Pin.input C.pad (localPins s x)) (workerAt s) C.index

omit [Fintype F] in
private theorem pin_eq (x : LocalBit s → Bool) (z : Symbols s) (e : Pin N l l r)
    (he : incident s (.inl e)) : extendLocal s x z (.inl e) = localPins s x e := by
  unfold extendLocal localPins
  rw [dif_pos he, Function.comp_apply, fullBit_at s x (.inl e) he]
  rfl

private theorem bankData_eq (hw : P.which = (Format.prescribed d h P.count P.colors).which)
    (x : LocalBit s → Bool) (z : Symbols s) :
    P.fill M A hn B s.report (localAssignment s x z)
      (Pin.input C.pad (fun e => extendLocal s x z (.inl e))) (workerAt s) C.index = C.bankData s x := by
  funext j
  unfold bankData Format.fill
  split_ifs with h
  · apply congrArg (fun f => Function.extend (C.index j.1 (Layout.symbol (workerAt s))) f
      (fun _ => false) j.2.2)
    funext k
    split_ifs with hk
    · rw [congrFun hw k.val] at hk
      rcases k with ⟨v|⟨p, b⟩|e|e, hk'⟩
      · rfl
      · apply assigned_row
        left
        exact (Worker.index r).eq_symm_apply.mp hk
      · apply Pin.input_local
        intro q hq
        apply pin_eq
        right
        apply (Worker.index r).eq_symm_apply.mp
        change A.owner hn N s.report.val (P.colors q.position) = workerAt s
        rw [hq]
        exact hk
      · rfl
    · rfl
  · rfl

theorem joint_eq (hw : P.which = (Format.prescribed d h P.count P.colors).which)
    (x : LocalBit s → Bool) (z : Symbols s) :
    C.joint s.report s.script (C.code (some (s.site, s.script))) (workerAt s)
        (fun e => extendLocal s x z (.inl e)) (localAssignment s x z) =
      Pin.mask F (workerAt s) (C.code (some (s.site, s.script))) (localPins s x) *
        (M.result F (Sum.elim (C.bankData s x) s.script) * A.factor (localAssignment s x z) (workerAt s)) := by
  unfold joint
  rw [C.bankData_eq s hw]
  apply congrArg (· * _)
  apply Pin.mask_local _ _ _ _ (P.route A hn B s.report)
  intro e he
  exact pin_eq s x z e (.inl ((Worker.index r).eq_symm_apply.mp he))

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-!
# Batched reads on the physical communication tape

Channel keys are numbered statically. A request specifies a key and a
bit position within that channel. Reduction of addresses modulo the
lane count is harmless on the actual wire positions.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w c : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)]

abbrev channels (R : P.Reports A hn B) := (grouping P.colors A hn R.1).channels

def numberInOrder : Controller P A hn M B :=
  { C with number := fun R => (channels R).serial }

variable {i : Fin n}
local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

variable [NeZero (N / 4)] [NeZero (3 * r)]

def get (w : ℕ) (s : X) (j : Name n r) (k : ℕ) : Bool :=
  let q := request A hn N s.report.1 j
  let x := (baseAddress A hn P.colors s.report.1 j + k) % 2 ^ w
  s.physical (Fin.ofNat (N / 4) (routeAddress N (pairCount s.report) s.site q.1 q.2.1 x % 2 ^ w))

theorem packed_get (hw : Limits A N r (B * P.count) w) (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
    (key : X → Coloring.B w → Name n r) (idx : Name n r ↪ Coloring.B w) (k : Vector.Array X w)
    (hp : packed (U := raw _) F C.input (fun s j => (idx (key s j)).val) c)
    (hk : packed (U := raw _) F C.input k c) :
    packed (U := raw _) F C.input (fun s j => (get w s (key s j) (k s j)).toNat) (c + 250) := by
  let rep (s : X) := s.report.1
  have hg := packed_request A hn P.colors hw hi C.input C.countPort rep i Invocation.cut
    C.counts_eq key idx hp
  have hb := packed_base A hn P.colors hw hi C.input C.countPort rep i Invocation.cut
    C.counts_eq key idx hp
  have hh := C.packed_skip hw hi C.input C.countPort (fun s : X => s.report) i Invocation.cut C.counts_eq
  have hu := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  let physical (p : Coloring.B w) : Machine.Ports N l l := .inr (.inr (Fin.ofNat (N / 4) p.val))
  have hread := packed.named F (C.input (i := i)) physical (c := 0) (by simpa using hi)
  have hr := hw.pos
  have hcap := (Nat.pow_le_pow_right (NeZero.pos (3 * r)) (by decide : 2 ≤ 5)).trans hw.pairs
  let q (s : X) (j : Coloring.B w) := request A hn N (rep s) (key s j)
  apply packed.read_channel (N := N) (c := c + 82) (a := fun s j => (q s j).1)
    (b := fun s j => (q s j).2.1) (u := fun s _ => s.site) (by omega) hcap
    (hh.mono (by omega)) (hu.mono (by omega))
    ((hg (fun a => a.1.val)).mono (by omega)) ((hg (fun a => a.2.1.val)).mono (by omega))
    ((hb.add hk).reduce.mono (by omega)) (hread.mono (by omega))
  · intro s u v
    exact (Links.skip_lt_of_load (C.pairSum s.report) C.links u v).trans_le hw.bits
  · exact fun _ _ => Nat.mod_lt _ (pow_pos (by decide) _)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Processor.PinIndexRead -/

/-!
# A compact index for the old processor inputs

An old physical bit is determined by its tape position and the lower
endpoint of its link. The quotient of the address by the link width
gives the sum of the endpoints modulo the number of processors.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Diagonal
variable {R N l r n : ℕ}

abbrev Domain (N l r : ℕ) := Fin l ⊕ (Fin (4 * N / r) × Fin (3 * r))

def old : Pin N l l r → ℕ
  | .inl t => t.1.val
  | .inr (.inl _) => 0
  | .inr (.inr t) => t.1.val.1.val

theorem old_lt (q : Pin N l l r) (hr : 0 < 3 * r) : old q < 3 * r := by
  rcases q with q | q | q
  · exact q.1.isLt
  · exact hr
  · exact q.1.val.1.isLt

def physical (p : Fin (N / 4)) (u : Fin R) : Option (Links.Slot R N) :=
  if h : p.val < R * (N / (4 * R)) then
    let z := finProdFinEquiv.symm ⟨p.val, h⟩
    let v := z.1 - u
    if k : u < v then some (⟨(u, v), k⟩, z.2) else none
  else none

theorem physical_address (e : Links.Slot R N) :
    physical (Links.address e) e.1.val.1 = some e := by
  let z := (e.1.val.1 + e.1.val.2, e.2)
  have h : (Links.address e).val < R * (N / (4 * R)) := (finProdFinEquiv z).isLt
  have he : (⟨(Links.address e).val, h⟩ : Fin (R * (N / (4 * R)))) = finProdFinEquiv z := rfl
  let _ : NeZero R := ⟨e.1.val.1.pos.ne'⟩
  simp [physical, h, he, z, e.1.property]

theorem physical_spec {p : Fin (N / 4)} {u : Fin R} {e : Links.Slot R N}
    (h : physical p u = some e) : Links.address e = p ∧ e.1.val.1 = u := by
  let _ : NeZero R := ⟨u.pos.ne'⟩
  unfold physical at h
  split at h <;> try contradiction
  rename_i hp
  let z := finProdFinEquiv.symm (⟨p.val, hp⟩ : Fin (R * (N / (4 * R))))
  dsimp only at h
  split at h <;> try contradiction
  cases Option.some.inj h
  refine ⟨Fin.ext ?_, rfl⟩
  change (finProdFinEquiv (u + (z.1 - u), z.2)).val = p.val
  rw [add_sub_cancel]
  exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨p.val, hp⟩)

def prior (p : Machine.Ports N l l) (j : Fin (3 * r)) : Option (Pin N l l r) :=
  match p with
  | .inl x => some (.inl (j, x))
  | .inr (.inl x) => if j.val = 0 then some (.inr (.inl x)) else none
  | .inr (.inr x) => (physical x j).map (fun t => .inr (.inr t))

theorem prior_old (q : Pin N l l r) (j : Fin (3 * r)) (h : old q = j.val) :
    prior q.position j = some q := by
  rcases q with ⟨u, v⟩ | q | q
  · rw [← (show u = j from Fin.ext h)]; rfl
  · change 0 = j.val at h
    simp [Pin.position, prior, h.symm]
  · rw [← (show q.1.val.1 = j from Fin.ext h)]
    simp [Pin.position, prior, physical_address]

theorem prior_spec {p : Machine.Ports N l l} {j : Fin (3 * r)} {q : Pin N l l r}
    (h : prior p j = some q) : q.position = p ∧ old q = j.val := by
  rcases p with p | p | p
  · cases Option.some.inj h; exact ⟨rfl, rfl⟩
  · simp only [prior] at h
    split at h <;> try contradiction
    cases Option.some.inj h
    exact ⟨rfl, by symm; assumption⟩
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hp, hj⟩ := physical_spec he
    simp [Pin.position, old, hp, hj]

variable (fa : Machine.Ports N l l → Label n r) (hfa : ∀ z, multiplicity fa z * r ^ n ≤ 4 * N)
  (i : Fin n) (g : Fin r)

abbrev Selected := {p // fa p i = g}

/-- The numbering depends only on the coordinate and symbol, not on
the worker role or current report. -/
def portIndex : Selected fa i g ↪ Fin (4 * N / r) :=
  (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb ((Nat.le_div_iff_mul_le g.pos).mpr (project_bound fa hfa i g)))

def readPort (j : Fin (4 * N / r)) : Option (Machine.Ports N l l) :=
  if h : j.val < Fintype.card (Selected fa i g) then
    some ((Fintype.equivFin (Selected fa i g)).symm ⟨j.val, h⟩).val else none

theorem readPort_index (p : Selected fa i g) :
    readPort fa i g (portIndex fa hfa i g p) = some p.val := by
  have he : (portIndex fa hfa i g p).val = (Fintype.equivFin _ p).val := rfl
  simp [readPort, he]

theorem index_readPort (p : Selected fa i g) (j : Fin (4 * N / r))
    (he : readPort fa i g j = some p.val) : portIndex fa hfa i g p = j := by
  unfold readPort at he
  split at he <;> try contradiction
  rename_i hj
  have h : (Fintype.equivFin (Selected fa i g)).symm ⟨j.val, hj⟩ = p :=
    Subtype.ext (Option.some.inj he)
  apply Fin.ext
  change (Fintype.equivFin _ p).val = j.val
  rw [← h, Equiv.apply_symm_apply]

open Controller Classical
variable {F : Type} [Field F] {d h B : ℕ} {i}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h} {hn : 2 ≤ n}
  (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)

variable (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

abbrev Here := {q : Pin N l l r // incident s (.inl q)}

def own (q : Pin N l l r) := ∃ j, q = .inl (s.site, j)

private theorem here_iff (q : Pin N l l r) :
    incident s (.inl q) ↔ own s q ∨ target s (.inl q) = s.site := by
  rcases q with ⟨u, j⟩ | q
  · simp [incident, own, source, Expansion.extraSrc, Pin.src]
  · simp [incident, own, source, target, Expansion.extraSrc, Expansion.extraDst, Pin.src]

def axis := Layout.axis hn i (workerAt s)
def symbol := Layout.symbol (workerAt s)

theorem selected (q : Pin N l l r) (ht : target s (.inl q) = s.site) :
    P.colors q.position (axis s) = symbol s := by
  have h : A.owner hn N s.report.val (P.colors q.position) = workerAt s :=
    (Worker.index r).eq_symm_apply.mpr ht
  unfold axis symbol
  rw [← h, ← congrArg (Layout.axis (r := r) hn) s.cut]
  unfold Expansion.owner
  split <;> rfl

def cellPort : Domain N l r → Option (Machine.Ports N l l)
  | .inl j => some (.inl j)
  | .inr p => readPort P.colors (axis s) (symbol s) p.1

def cellWorker : Domain N l r → Fin (3 * r)
  | .inl _ => s.site
  | .inr p => p.2

def candidate (e : Domain N l r) : Option (Pin N l l r) :=
  (cellPort s e).bind fun p => prior p (cellWorker s e)

/-- A literal emitted at this site always uses its own direct cell.
The second copy is suppressed even for a local literal. -/
def decode (e : Domain N l r) : Option (Pin N l l r) :=
  (candidate s e).bind (fun q =>
    if e.isLeft ∨ target s (.inl q) = s.site ∧ ¬ own s q then some q else none)

theorem decode_left (j : Fin l) : decode s (.inl j) = some (.inl (s.site, j)) := by
  simp [decode, candidate, cellPort, cellWorker, prior]

theorem decode_right (k : Fin (4 * N / r)) (u : Fin (3 * r)) (q : Pin N l l r) :
    decode s (.inr (k, u)) = some q ↔
      readPort P.colors (axis s) (symbol s) k = some q.position ∧
        old q = u.val ∧ target s (.inl q) = s.site ∧ ¬own s q := by
  unfold decode candidate cellPort cellWorker
  simp only [Sum.isLeft_inr, Bool.false_eq_true, false_or, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q', ⟨p, hp, hp'⟩, h⟩
    split at h <;> try contradiction
    cases Option.some.inj h
    obtain ⟨rfl, he⟩ := prior_spec hp'
    exact ⟨hp, he, by assumption⟩
  · rintro ⟨hp, he, h⟩
    exact ⟨q, ⟨q.position, hp, prior_old q u he⟩, if_pos h⟩

private def place (q : Here s) : Domain N l r :=
  if h : own s q.val then .inl h.choose else
    .inr (portIndex _ hf _ _ ⟨q.val.position, selected s q.val ((here_iff s _).mp q.2 |>.resolve_left h)⟩,
      ⟨old q.val, old_lt _ s.site.pos⟩)

private theorem decode_place (q : Here s) : decode s (place hf s q) = some q.val := by
  unfold place
  split
  · rename_i h
    exact (decode_left s _).trans (congrArg some h.choose_spec.symm)
  · rename_i h
    exact (decode_right ..).mpr ⟨readPort_index .., rfl, ((here_iff s _).mp q.2).resolve_left h, h⟩

def encode : Here s ↪ Domain N l r :=
  ⟨place hf s, fun x y h => Subtype.ext (Option.some.inj
    ((decode_place hf s x).symm.trans ((congrArg (decode s) h).trans (decode_place hf s y))))⟩

theorem decode_encode (q : Here s) : decode s (encode hf s q) = some q.val := decode_place hf s q

theorem decode_eq (e : Domain N l r) (q : Pin N l l r) :
    decode s e = some q ↔ ∃ hq, encode hf s ⟨q, hq⟩ = e := by
  constructor
  · intro he
    rcases e with j | ⟨k, u⟩
    · rw [decode_left, Option.some.injEq] at he
      have h : own s q := ⟨j, he.symm⟩
      refine ⟨(here_iff s q).mpr (.inl h), ?_⟩
      change place hf s _ = _
      simp only [place, dif_pos h, Sum.inl.injEq]
      exact congrArg Prod.snd (Sum.inl.inj (h.choose_spec.symm.trans he.symm))
    · obtain ⟨hp, hu, ht, h⟩ := (decode_right ..).mp he
      refine ⟨.inr ht, ?_⟩
      change place hf s _ = _
      simp only [place, dif_neg h, Sum.inr.injEq]
      exact Prod.ext (index_readPort _ hf _ _ _ _ hp) (Fin.ext hu)
  · rintro ⟨hq, rfl⟩
    exact decode_encode hf s ⟨q, hq⟩

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

section
/-! # Agreement of batched reads with the message decoder -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)]
  {i : Fin n}

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

noncomputable def key (P : Format N l d n r h) (B : ℕ) (e : Edge P B) : Name n r :=
  (records P.colors h (B * P.count)).key e

noncomputable def offset (P : Format N l d n r h) (B : ℕ) (e : Edge P B) : ℕ :=
  (records P.colors h (B * P.count)).index e

omit [LinearOrder (Name n r)] [Fintype F] in
theorem ends_eq (s : X) (e : Edge P B) :
    request A hn N s.report.val (key P B e) = (source s e, target s e, some (key P B e)) := by
  let t := grouping P.colors A hn s.report.1
  exact Prod.ext (t.atSrc e) (Prod.ext (t.atDst e) rfl)

variable [NeZero (N / 4)]

theorem get_eq (hw : N ≤ 2 ^ w) (s : X) (z : Encoded.Bits (source s) (target s) (width s))
    (he : incident s z.1.val) :
    C.numberInOrder.receive s z he =
      get w s (key P B z.1.val) (offset P B z.1.val * width s z.1.val + z.2.val) := by
  let c := channels s.report
  have hq := C.pairSum s.report
  let v := Links.token _ _ c.serial z z.1.2
  have hv : v.2.val < N :=
    v.2.isLt.trans_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans
      ((hq _).trans (Nat.div_le_self ..)))
  have haddr : c.address z < 2 ^ w := by rw [← c.token_address z z.1.2]; exact hv.trans_le hw
  let loc := Links.location _ _ c.serial hq C.links s.site z z.1.2 he
  have hx : loc.val = routeAddress N (pairCount s.report) s.site (source s z.1.val)
      (target s z.1.val) (c.address z) := c.location_eq _ _ _ _ _ _
  unfold get
  rw [ends_eq]
  change s.physical loc = s.physical (Fin.ofNat (N / 4) (routeAddress N (pairCount s.report) s.site
    (source s z.1.val) (target s z.1.val)
    ((baseAddress A hn P.colors s.report.val (key P B z.1.val) +
      (offset P B z.1.val * width s z.1.val + z.2.val)) % 2 ^ w) % 2 ^ w))
  have ha := grouping_address A hn P.colors s.report.val z
  change c.address z = baseAddress A hn P.colors s.report.val (key P B z.1.val) +
    (offset P B z.1.val * width s z.1.val + z.2.val) at ha
  rw [← ha, Nat.mod_eq_of_lt haddr, ← hx, Nat.mod_eq_of_lt (loc.isLt.trans_le ((Nat.div_le_self ..).trans hw))]
  exact congrArg s.physical (Fin.ext (Nat.mod_eq_of_lt loc.isLt).symm)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-!
# Metadata for a candidate pin

The tape position determines the label and literal offset. To decide
whether an old physical bit exists, only its matching number and
the proposed lower processor index are needed.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Controller Diagonal Classical
variable {N l r n : ℕ}

inductive Kind (r : ℕ) where
  | empty
  | literal
  | broadcast
  | link (j : Fin (3 * r))
  deriving DecidableEq, Fintype

theorem card_kind (r : ℕ) : Fintype.card (Kind r) = 3 * r + 3 := by
  let e : Kind r ≃ Option (Option (Option (Fin (3 * r)))) := {
    toFun
      | .empty => none
      | .literal => some none
      | .broadcast => some (some none)
      | .link j => some (some (some j))
    invFun
      | none => .empty
      | some none => .literal
      | some (some none) => .broadcast
      | some (some (some j)) => .link j
    left_inv x := by cases x <;> rfl
    right_inv x := by rcases x with _ | (_ | (_ | _)) <;> rfl
  }
  rw [Fintype.card_congr e]
  simp

def kind : Option (Machine.Ports N l l) → Kind r
  | none => .empty
  | some (.inl _) => .literal
  | some (.inr (.inl _)) => .broadcast
  | some (.inr (.inr p)) =>
    if hp : p.val < 3 * r * (N / (4 * (3 * r))) then .link (finProdFinEquiv.symm ⟨p.val, hp⟩).1
    else .empty

/-- Zero means absent, one means literal, and two means a private pin. -/
def mode (k : Kind r) (j : Fin (3 * r)) : ℕ :=
  match k with
  | .empty => 0
  | .literal => 1
  | .broadcast => if j.val = 0 then 2 else 0
  | .link a => if j < a - j then 2 else 0

def tag : Option (Pin N l l r) → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr _) => 2

theorem mode_spec (p : Option (Machine.Ports N l l)) (j : Fin (3 * r)) :
    mode (kind p) j = tag (p.bind fun t => prior t j) := by
  rcases p with _ | (x|x|x)
  · rfl
  · rfl
  · simp only [kind, mode, Option.bind_some, prior]
    split <;> rfl
  · simp only [kind, Option.bind_some, prior, physical]
    split
    · unfold mode
      dsimp only
      split <;> rfl
    · rfl

variable {F : Type} [Field F] {d h B w : ℕ} {i : Fin n}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h} {hn : 2 ≤ n}
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

def shared (e : Domain N l r) := (decode s e).any (fun q => decide (source s (.inl q) ≠ target s (.inl q)))

def label [NeZero r] (fa : Machine.Ports N l l → Label n r) (p : Option (Machine.Ports N l l)) :=
  (p.map fa).getD (fun _ => 0)

/-- Using a literal key even for a private pin gives the correct
destination, the only endpoint needed for that case. -/
def query [NeZero r] (e : Domain N l r) : Name n r :=
  .inl (.inl (cellWorker s e, label P.colors (cellPort s e)))

def placeInClass (fa : Machine.Ports N l l → Label n r) : Option (Machine.Ports N l l) → ℕ
  | some (.inl j) => (Records.partition (fun t => fa (.inl t))).index j
  | _ => 0

def state (u a b : Fin (3 * r)) : ℕ := if u = b then (if u = a then 1 else 2) else 0

def status [NeZero r] (e : Domain N l r) :=
  let k := request A hn N s.report.val (query s e)
  state s.site k.1 k.2.1

private theorem occupied {e : Domain N l r} {q : Pin N l l r} (he : candidate s e = some q) :
    cellPort s e = some q.position ∧ (cellWorker s e).val = old q := by
  obtain ⟨p, hp, hp'⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨rfl, ho⟩ := prior_spec hp'
  exact ⟨hp, ho.symm⟩

variable [NeZero r]

private theorem literal_key {e : Domain N l r} {u : Fin (3 * r)} {j : Fin l}
    (he : candidate s e = some (.inl (u, j))) :
    query s e = key P B (.inl (.inl (u, j))) ∧
      placeInClass P.colors (cellPort s e) = offset P B (.inl (.inl (u, j))) := by
  obtain ⟨hp, ho⟩ := occupied s he
  rw [query, hp, show cellWorker s e = u from Fin.ext ho]
  exact ⟨rfl, rfl⟩

private theorem status_eq {e : Domain N l r} {q : Pin N l l r} (he : candidate s e = some q) :
    status s e = state s.site (cellWorker s e) (target s (.inl q)) := by
  unfold status query
  rw [(occupied s he).1]
  change state _ ((Worker.index r) ((Worker.index r).symm _)) _ = _
  rw [Equiv.apply_symm_apply]
  rfl

def mark (e : Domain N l r) :=
  if e.isLeft then 3 else mode (kind (cellPort s e)) (cellWorker s e)

/-- Zero for absent cells, one for private cells and two for shared cells. -/
def activity (mark status : ℕ) : ℕ :=
  if mark = 3 then (if status = 0 then 2 else 1) else
  if mark = 2 then (if status = 0 then 0 else 1) else
  if mark = 1 ∧ status = 2 then 2 else 0

omit [NeZero r] in
private theorem literal_src (u : Fin (3 * r)) (j : Fin l) :
    source s (.inl (.inl (u, j))) = u := (Worker.index r).apply_symm_apply u

theorem activity_eq (e : Domain N l r) :
    activity (mark s e) (status s e) =
      if (decode s e).isSome then if shared s e then 2 else 1 else 0 := by
  unfold mark
  rw [mode_spec]
  change activity (if e.isLeft then 3 else tag (candidate s e)) _ = _
  unfold shared
  cases e with
  | inl j =>
    have h : candidate s (.inl j) = some (.inl (s.site, j)) := rfl
    rw [decode_left, status_eq s h]
    simp [cellWorker, activity, literal_src, state]
  | inr t =>
    cases h : candidate s (.inr t) with
    | none => simp [decode, h, activity, tag]
    | some q =>
      rw [status_eq s h]
      rcases q with ⟨u, j⟩ | q
      · have he : cellWorker s (.inr t) = u := Fin.ext (occupied s h).2
        rw [he]
        by_cases hh : target s (.inl (.inl (u, j))) = s.site ∧ ¬own s (.inl (u, j))
        · simp only [decode, h, Option.bind_some, Sum.isLeft_inr, Bool.false_eq_true, false_or,
            if_pos hh, Option.any_some, literal_src]
          simp [own] at hh
          simp [tag, activity, state, hh.1, hh.2, Ne.symm hh.2]
        · simp only [decode, h, Option.bind_some, Sum.isLeft_inr, Bool.false_eq_true, false_or,
            if_neg hh]
          simp [own] at hh
          simp [tag, activity, state]
          grind
      · have he : source s (.inl (.inr q)) = target s (.inl (.inr q)) := rfl
        simp [decode, h, tag, activity, own, state]
        grind

variable [Fintype F] [LinearOrder (Name n r)] (C : Controller P A hn M B)

def expected (C : Controller P A hn M B)
    (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i) (e : Domain N l r) := (decode s e).any fun q => C.numberInOrder.physicalBit s (.inl q) 0

theorem expected_eq [NeZero (N / 4)] (hw : N ≤ 2 ^ w) (e : Domain N l r) :
    expected C s e =
      if shared s e then get w s (query s e) (placeInClass P.colors (cellPort s e)) else false := by
  unfold expected shared
  cases he : decode s e with
  | none => rfl
  | some q =>
    obtain ⟨q', hc, hc'⟩ := Option.bind_eq_some_iff.mp he
    split at hc' <;> try contradiction
    cases Option.some.inj hc'
    have hi : incident s (.inl q) := by
      rcases e with j | ⟨k, u⟩
      · rw [decode_left, Option.some.injEq] at he
        rw [← he]
        exact .inl (literal_src ..)
      · exact .inr ((decode_right ..).mp he).2.2.1
    by_cases hne : source s (.inl q) ≠ target s (.inl q)
    · rcases q with ⟨u, j⟩ | q
      · obtain ⟨hk, ho⟩ := literal_key s hc
        simp only [Option.any_some, decide_eq_true_eq, if_pos hne, hk, ho]
        have h : width s (.inl (.inl (u, j))) = 1 := rfl
        unfold physicalBit
        rw [dif_pos ⟨hne, hi, by omega⟩, C.get_eq hw]
        simp only [h, mul_one, add_zero]
      · exact (hne rfl).elim
    · simp [physicalBit, hne]

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

/-! # Batched reads of static metadata depending on the worker identifier -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n} (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)

include hi hw in
theorem workerTable {J : Type} [Fintype J] (col : Coloring.B w → J)
    (hc : 3 * r * Fintype.card J ≤ 2 ^ w) (f : Fin (3 * r) → J → ℕ) :
    packed (U := raw _) F (C.input (i := i)) (fun s j => f s.site (col j)) 37 := by
  have : Nonempty J := ⟨col 0⟩
  have : Nonempty (Fin (3 * r)) := ⟨⟨0, Nat.mul_pos (by decide) hw.pos⟩⟩
  let a : Fin (3 * r) ≃ Fin (Fintype.card (Fin (3 * r))) := finCongr (Fintype.card_fin _).symm
  let b := Fintype.equivFin J
  have ht := packed.const (U := raw _) F (C.input (i := i)) (fun j => (b (col j)).val)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hu := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  exact packed.named_table (U := raw _) (inp := C.input (i := i)) (c := 5) (d := 0 + 2) f (by rwa [Fintype.card_fin]) (fun s (_ : Coloring.B w) => s.site) (fun _ j => col j)
    a b hu ht

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

/-- The reachability tests on source, destination and current site
form an arbitrary static table of at most `(3*r)^3` entries. -/
theorem packed_pair [LinearOrder (Name n r)] {c : ℕ} (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
    (key : X → Coloring.B w → Name n r) (idx : Name n r ↪ Coloring.B w)
    (hk : packed (U := raw _) F C.input (fun s j => (idx (key s j)).val) c)
    (f : Fin (3 * r) → Fin (3 * r) → Fin (3 * r) → ℕ) :
    packed (U := raw _) F C.input (fun s j =>
      let e := request A hn N s.report.val (key s j)
      f s.site e.1 e.2.1) (c + 92) := by
  have hr : 0 < 3 * r := Nat.mul_pos (by decide) hw.pos
  let _ : NeZero (3 * r) := ⟨Nat.ne_of_gt hr⟩
  let fwd : Query n r → Fin ((3 * r) * (3 * r)) := fun e => finProdFinEquiv (e.1, e.2.1)
  have hp := packed_request A hn P.colors hw hi C.input C.countPort (fun s : X => s.report.val) i
    Invocation.cut C.counts_eq key idx hk (fun j => (fwd j).val)
  have hu := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  have hcap : 3 * r * ((3 * r) * (3 * r)) ≤ 2 ^ w := by
    rw [show 3 * r * ((3 * r) * (3 * r)) = (3 * r) ^ 3 by ring]
    exact (Nat.pow_le_pow_right hr (by decide : 3 ≤ 5)).trans hw.pairs
  let k (u v : ℕ) :=
    let p := finProdFinEquiv.symm (Fin.ofNat ((3 * r) * (3 * r)) v)
    f (Fin.ofNat (3 * r) u) p.1 p.2
  have H := packed.binary k hcap hu hp (fun _ _ => Fin.isLt _) (fun _ _ => Fin.isLt _)
  convert H.mono (n := c + 92) (by omega) using 1
  funext s j
  have e {a : ℕ} [NeZero a] (v : Fin a) : Fin.ofNat a v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  simp only [k, e, fwd, Equiv.symm_apply_apply]

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! # Reading worker-specific pin metadata from small fixed tables -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Controller Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n} (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (hb : 100 * N ≤ 2 ^ w)
  (cell : Coloring.B w → Domain N l r)

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

include hw hi in
private theorem left {f g : Vector.Array X w} {a b : ℕ}
    (hf : packed (U := raw _) F C.input f a) (hg : packed (U := raw _) F C.input g b) :
    packed (U := raw _) F C.input (fun s j => if (cell j).isLeft then f s j else g s j)
      (max a b + 26) := by
  have ht := packed.const (U := raw _) F (C.input (i := i))
    (fun j => if (cell j).isLeft then 0 else 1) (m := 0) (w := w) (by rw [pow_zero, mul_one]; exact hi)
  have hz := packed.const (U := raw _) F (C.input (i := i)) (fun _ => 0) (m := 0) (w := w) (by rw [pow_zero, mul_one]; exact hi)
  have h2 : 1 < 2 ^ w := Nat.one_lt_pow (by have := hw.large; omega) (by decide)
  have h := ht.choose_eq hz hf hg (by intro s j; dsimp; split <;> omega) (fun _ _ => Nat.two_pow_pos w)
  convert h.mono (n := max a b + 26) (by omega) using 1
  funext s j
  cases (cell j).isLeft <;> rfl

include hw hi hb in
/-- Any function of the worker's selected port can be tabulated before
the old processor index is attached to each copy. -/
theorem packed_port (f : Option (Machine.Ports N l l) → ℕ) :
    packed (U := raw _) F C.input (fun (s : X) j => f (cellPort s (cell j))) 64 := by
  let col : Coloring.B w → Option (Fin (4 * N / r)) := fun j =>
    Sum.elim (fun _ => none) (fun p => some p.1) (cell j)
  have hsize : 3 * r * Fintype.card (Option (Fin (4 * N / r))) ≤ 2 ^ w := by
    rw [Fintype.card_option, Fintype.card_fin]
    have hg := Nat.mul_div_le (4 * N) r
    have hr : 3 * r ≤ (3 * r) ^ 2 := Nat.le_pow (by decide)
    have := C.links
    nlinarith
  let v (u : Fin (3 * r)) (k : Option (Fin (4 * N / r))) :=
    let a := (Worker.index r).symm u
    f (k.bind (readPort P.colors (Layout.axis hn i a) (Layout.symbol a)))
  have hp := C.workerTable (i := i) hw hi col hsize v
  have hl := packed.const (U := raw _) F (C.input (i := i))
    (fun j => Sum.elim (fun x => f (some (.inl x))) (fun _ => 0) (cell j))
    (m := 0) (w := w) (by rw [pow_zero, mul_one]; exact hi)
  convert (left C hw hi cell hl hp).mono (n := 64) (by decide) using 1
  funext s j
  unfold col
  cases cell j <;> rfl

include hw hi in
theorem packed_worker :
    packed (U := raw _) F C.input (fun (s : X) j => (cellWorker s (cell j)).val) 31 := by
  have hp := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  have h := packed.const (U := raw _) F (C.input (i := i))
    (fun j => Sum.elim (fun _ => 0) (fun p => p.2.val) (cell j)) (m := 0) (w := w) (by rw [pow_zero, mul_one]; exact hi)
  convert (left C hw hi cell hp h).mono (n := 31) (by decide) using 1
  funext s j
  cases cell j <;> rfl

include hw hi hb in
private theorem packed_table {T : Type} [Fintype T] [Nonempty T]
    (hsize : Fintype.card T * (3 * r) ≤ 2 ^ w)
    (f : Option (Machine.Ports N l l) → T) (g : T → Fin (3 * r) → ℕ) :
    packed (U := raw _) F C.input
      (fun (s : X) j => g (f (cellPort s (cell j))) (cellWorker s (cell j))) 96 := by
  let _ : Nonempty (Fin (3 * r)) := ⟨⟨0, by have := hw.pos; omega⟩⟩
  let e := Fintype.equivFin T
  let v : Fin (3 * r) ≃ Fin (Fintype.card (Fin (3 * r))) := finCongr (Fintype.card_fin _).symm
  have hv := packed_worker (i := i) C hw hi cell
  have hp := packed_port (i := i) C hw hi hb cell (fun k => (e (f k)).val)
  have ht := packed.named_table g (by rwa [Fintype.card_fin])
    (fun (s : X) j => f (cellPort s (cell j))) (fun s j => cellWorker s (cell j)) e v hp hv
  exact ht.mono (by decide)

include hw hi hb in
theorem packed_query [NeZero r] (idx : Name n r ↪ Coloring.B w) :
    packed (U := raw _) F C.input (fun (s : X) j => (idx (query s (cell j))).val) 96 := by
  have hcap : Fintype.card (Label n r) * (3 * r) ≤ 2 ^ w := by
    have := Fintype.card_le_of_injective idx idx.injective
    rw [name_card, Fintype.card_fin] at this
    rw [show Fintype.card (Label n r) = r ^ n by simp [Label], mul_comm]
    omega
  exact packed_table C hw hi hb cell hcap (label P.colors) (fun z u => (idx (.inl (.inl (u, z)))).val)

include hw hi hb in
theorem packed_kind (f : Kind r → Fin (3 * r) → ℕ) :
    packed (U := raw _) F C.input
      (fun (s : X) j => f (kind (cellPort s (cell j))) (cellWorker s (cell j))) 96 := by
  let _ : Nonempty (Kind r) := ⟨.empty⟩
  have hcap : Fintype.card (Kind r) * (3 * r) ≤ 2 ^ w := by
    rw [card_kind]
    have := C.links
    have := hw.pos
    nlinarith
  exact packed_table C hw hi hb cell hcap kind f

include hw hi hb in
theorem packed_mark :
    packed (U := raw _) F C.input (fun (s : X) j => mark s (cell j)) 122 := by
  have hm := packed_kind (i := i) C hw hi hb cell mode
  have h := packed.const (U := raw _) F (C.input (i := i)) (fun _ => 3) (m := 0) (w := w) (by rw [pow_zero, mul_one]; exact hi)
  exact (left C hw hi cell h hm).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

/-! # Reading class controls from the worker identifier and report -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

def chosen (s : X) (c : PacketKernel.Spot r) := PacketKernel.candidate (workerAt s) c

omit [Fintype F] in
theorem spot_fit (hw : Limits A N r (B * P.count) w) :
    3 * r * Fintype.card (PacketKernel.Spot r) ≤ 2 ^ w := by
  have : 0 < 3 * r := Nat.mul_pos (by decide) hw.pos
  rw [PacketKernel.card_spot]
  calc
    _ ≤ (3 * r) ^ 3 := by ring_nf; omega
    _ ≤ _ := (Nat.pow_le_pow_right this (by decide)).trans hw.pairs

variable [LinearOrder (Name n r)] (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
  (idx : Name n r ↪ Coloring.B w) (a : Coloring.B w → PacketKernel.Spot r)

omit [LinearOrder (Name n r)] in
include hi hw in
theorem packed_chosen :
    packed (U := raw _) F (C.input (i := i))
      (fun s j => (idx (.inr (.inr (chosen s (a j))))).val) 37 :=
  C.workerTable hw hi a (spot_fit hw) (fun u c =>
    (idx (.inr (.inr (PacketKernel.candidate ((Worker.index r).symm u) c)))).val)

include hw hi idx in
theorem packed_class_pair (k : Worker r → Worker r → Worker r → ℕ) :
    packed (U := raw _) F (C.input (i := i)) (fun s j =>
      k (workerAt s) (A.src hn N s.report.1 (.inr (chosen s (a j))))
        (A.dst hn N s.report.1 (.inr (chosen s (a j))))) 129 := by
  let f (s : X) (j : Coloring.B w) : Name n r := .inr (.inr (chosen s (a j)))
  have H := C.packed_pair hw hi f idx (C.packed_chosen hw hi idx a)
    (fun u x y => k ((Worker.index r).symm u) ((Worker.index r).symm x) ((Worker.index r).symm y))
  simpa only [f, request, descriptor, Equiv.symm_apply_apply] using H

include hw hi idx in
theorem packed_enabled :
    packed (U := raw _) F (C.input (i := i)) (fun s j =>
      (decide (PacketKernel.active A hn N s.report.1 (workerAt s) (a j))).toNat) 150 := by
  have h₁ := C.packed_class_pair (i := i) hw hi idx a (fun u x y => if x = u ∨ y = u then 1 else 0)
  have h₂ := C.workerTable (i := i) hw hi a (spot_fit hw) (fun u j =>
    let v := (Worker.index r).symm u
    if PacketKernel.locate v (PacketKernel.candidate v j) = j then 1 else 0)
  have hz := packed.const (U := raw _) F (C.input (i := i)) (fun _ : Coloring.B w => 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hpow : 1 < 2 ^ w := Nat.one_lt_pow (by have := hw.large; omega) (by decide)
  have hk := hz.select h₁ h₂ hz (fun _ _ => by positivity) (fun _ _ => by split <;> omega)
  convert hk.mono (n := 150) (by decide) using 1
  funext s j
  simp only [PacketKernel.active, chosen, workerAt]
  split_ifs <;> simp_all [Bool.toNat]

private def fromEnds (u x y : Worker r) : PacketKernel.Mode :=
  match x with
  | .home _ => if x = y then .both else .side (decide (y = u))
  | _ => .joint

omit [Fintype F] [LinearOrder (Name n r)] in
private theorem mode_ends (s : X) (c : Class r) :
    PacketKernel.modeAt A hn N s.report.1 (workerAt s) c =
      fromEnds (workerAt s) (A.src hn N s.report.1 (.inr c)) (A.dst hn N s.report.1 (.inr c)) := by
  let u := workerAt s
  let x := A.src hn N s.report.1 (.inr c)
  let y := A.dst hn N s.report.1 (.inr c)
  change (if A.shared N s.report.1 c then if x = y then PacketKernel.Mode.both
    else .side (decide (y = u)) else .joint) = fromEnds u x y
  unfold x
  cases hh : A.shared N s.report.1 c <;> simp [fromEnds, Expansion.src, hh]

include hw hi idx in
theorem packed_mode (b : Coloring.B w → Fin 2) :
    packed (U := raw _) F (C.input (i := i)) (fun s j =>
      ((PacketKernel.modeAt A hn N s.report.1 (workerAt s) (chosen s (a j))).bits (b j)).toNat) 150 := by
  have H (v : Fin 2) := C.packed_class_pair (i := i) hw hi idx a
    (fun u x y => ((fromEnds u x y).bits v).toNat)
  have h := packed.const (U := raw _) F (C.input (i := i)) (fun j => (b j).val)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have ho := packed.const (U := raw _) F (C.input (i := i)) (fun _ : Coloring.B w => 1)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hpow : 1 < 2 ^ w := Nat.one_lt_pow (by have := hw.large; omega) (by decide)
  have hk := h.select ho (H 0) (H 1) (fun _ j => (b j).isLt.trans_le hpow) (fun _ _ => hpow)
  convert hk.mono (n := 150) (by decide) using 1
  funext s j
  rw [mode_ends]
  generalize b j = k
  fin_cases k <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! # Batched access to the counts and total widths of classes -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

private theorem class_card : Fintype.card (Class r) = r ^ 3 := by simp [Diagonal.Class]; ring

variable (hw : Limits A N r (B * P.count) w) (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
  (a : Coloring.B w → PacketKernel.Spot r)

include hw hi in
theorem packed_counts_frame (hc : 9 * Fintype.card (A.CountBit r (B * P.count)) ≤ 2 ^ w)
    (b : Coloring.B w → A.I × Fin (countWidth P B)) :
    packed (U := raw _) F (C.input (i := i)) (fun s j =>
      (A.countBits s.report.val ((chosen s (a j), (b j).1), (b j).2)).toNat) 47 := by
  let D := A.CountBit r (B * P.count)
  let J := PacketKernel.Spot r × A.I × Fin (countWidth P B)
  let f (u : Fin (3 * r)) (z : J) : D :=
    ((PacketKernel.candidate ((Worker.index r).symm u) z.1, z.2.1), z.2.2)
  have cap : 3 * r * Fintype.card J ≤ 2 ^ w := by
    calc
      _ = 9 * Fintype.card D := by
        simp only [J, D, Expansion.CountBit, PacketKernel.Spot, Diagonal.Class, Fintype.card_prod, Fintype.card_fin, countWidth]
        ring
      _ ≤ _ := hc
  have : Nonempty D := ⟨f ⟨0, by have := hw.pos; omega⟩ (a 0, b 0)⟩
  obtain ⟨e⟩ : Nonempty (D ↪ Coloring.B w) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hw.counts)
  have hk := C.workerTable (i := i) hw hi (fun j => (a j, b j)) cap (fun u j => (e (f u j)).val)
  have ht (j : Coloring.B w → D) : packed (U := raw _) F (C.input (i := i))
      (fun s k => (A.countBits s.report.val (j k)).toNat) 2 := by
    have h := packed.named F (C.input (i := i)) (C.countPort ∘ j) (c := 0) (by simpa using hi)
    convert h using 1
    funext s k
    exact congrArg Bool.toNat (congrFun (C.counts_eq s) (j k)).symm
  have H := packed.fetch (fun (s : X) j => f s.site (a j, b j)) e
    (fun s k => (A.countBits s.report.val k).toNat) hk ht
  exact H.mono (by decide)

include hw hi in
private theorem packed_all_widths (j : Coloring.B w → Class r) :
    packed (U := raw _) F (C.input (i := i)) (fun s k => A.classWidth s.report.val (j k)) 7 := by
  let v := countWidth P B
  let f := A.chargeBits i
  have hb := Install.BNet.copies (linear_register F f w v) (Class r)
  let addr : Class r × (A.I × Fin v) → Machine.Ports N l l :=
    fun p => C.countPort ((p.1, p.2.1), p.2.2)
  have h := hb.pull addr
  apply packed.reshape _ j h
  · have h₁ : Fintype.card (Class r) ≤ 2 ^ w := by
      rw [class_card]
      exact (Nat.pow_le_pow_right hw.pos (by omega)).trans hw.power
    have h₂ : Fintype.card (Class r) * (Fintype.card A.I * v) ≤ 2 ^ w := by
      simpa only [v, countWidth, Expansion.CountBit, Fintype.card_prod, Fintype.card_fin, mul_assoc] using hw.counts
    rw [Fintype.card_prod (Class r) (A.I × Fin v), Fintype.card_prod A.I (Fin v), Fintype.card_fin]
    have h₃ : Fintype.card (Class r) * (20000 * (1 + Fintype.card A.I * v) * (1 + w)) ≤
        40000 * 2 ^ w * (1 + w) := by
      have hh := Nat.mul_le_mul_right (20000 * (1 + w)) (Nat.add_le_add h₁ h₂)
      nlinarith only [hh]
    have h₄ : 50000 * (1 + w) ≤ (100 + w) ^ 7 := by ring_nf; omega
    nlinarith only [h₂, h₃, hi, Nat.mul_le_mul_right w h₁, Nat.mul_le_mul_left (2 ^ w) h₄]
  · intro s k t
    change digits w (linear f (fun y => C.input s (addr (j k, y)))) t = _
    have hh (z : A.I) : Processor.number (fun y => C.input s (addr (j k, (z, y)))) =
        (s.report.val.2 (j k, z)).val := by
      change Processor.number (fun y => (C.input s ∘ C.countPort) ((j k, z), y)) = _
      rw [C.counts_eq s]
      exact A.cnt_countBits _ _
    simp only [linear, hh, Expansion.classWidth, f, Expansion.chargeBits, s.cut]

include hw hi in
theorem packed_frame_width :
    packed (U := raw _) F (C.input (i := i))
      (fun s j => A.classWidth s.report.val (chosen s (a j))) 47 := by
  have : Nonempty (Fin r) := ⟨⟨0, hw.pos⟩⟩
  obtain ⟨idx⟩ : Nonempty (Class r ↪ Coloring.B w) := Function.Embedding.nonempty_of_card_le
    (by rw [class_card, Fintype.card_fin]; exact (Nat.pow_le_pow_right hw.pos (by omega)).trans hw.power)
  have hk := C.workerTable (i := i) hw hi a (spot_fit hw)
    (fun u c => (idx (PacketKernel.candidate ((Worker.index r).symm u) c)).val)
  have H := packed.fetch (fun (s : X) j => chosen s (a j)) idx
    (fun s c => A.classWidth s.report.1 c) hk (C.packed_all_widths hw hi)
  exact H.mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! # Static lookups on worker numbers and variable keys -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w c : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

theorem packed_workerLookup (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
    {J : Type} [Fintype J] [Nonempty J] (hc : 3 * r * Fintype.card J ≤ 2 ^ w)
    (col : X → Coloring.B w → J) (idx : J ↪ Coloring.B w)
    (hk : packed (U := raw _) F C.input (fun s j => (idx (col s j)).val) c)
    (f : Worker r → J → ℕ) :
    packed (U := raw _) F C.input (fun s j => f (workerAt s) (col s j)) (c + 44) := by
  have : Nonempty (Fin (3 * r)) := ⟨⟨0, Nat.mul_pos (by decide) hw.pos⟩⟩
  let a : Fin (3 * r) ≃ Fin (Fintype.card (Fin (3 * r))) := finCongr (Fintype.card_fin _).symm
  let b := Fintype.equivFin J
  have hu := C.worker_net (i := i) hi ((Nat.le_pow (by decide : 0 < 5)).trans hw.pairs)
  have hslot := packed.remap col idx hk (fun j => (b j).val)
  have hv := packed.named_table (U := raw _) (inp := C.input (i := i))
    (c := 5) (d := c + 12) (fun u j => f ((Worker.index r).symm u) j)
    (by rwa [Fintype.card_fin]) (fun s (_ : Coloring.B w) => s.site) col a b hu hslot
  exact hv.mono (by omega)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Processor.Slots -/

/-!
# Local slot numbers at a fixed cut

The key number can depend on the worker. The two large indices
of a slot, its repetition number and bit index, are unchanged.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.SlotKey

open Diagonal Controller
variable {F : Type} [Field F] {N l d B n r h : ℕ}
  {P : Format N l d n r h} {A : Expansion F n h} {M : Bank (Fin n)} {hn : 2 ≤ n} {i : Fin n}

abbrev Domain (n r t h : ℕ) := Fin (count n r) × Fin t × Fin h

def expand (hn : 2 ≤ n) (i : Fin n) (u : Worker r) {t : ℕ} (x : Domain n r t h) :=
  atRow (enumerate hn i u x.1).val x.2.1 x.2.2

theorem expand_injective (hn : 2 ≤ n) (i : Fin n) (u : Worker r) {t : ℕ} :
    Function.Injective (expand (h := h) hn i u (t := t)) := by
  intro a b he
  have hk := congrArg SlotKey.key he
  have ha := congrArg (fun p => (p.1.1.2, p.1.2.2)) he
  exact Prod.ext ((enumerate hn i u).injective (Subtype.ext hk)) ha

variable (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

abbrev Here := {q : Position n r (B * P.count) h × Bool // incident s (.inr (.inl q))}

private theorem seen (q : Here s) :
    focus hn i (workerAt s) (SlotKey.key q.1) = Layout.symbol (workerAt s) := by
  have hq : A.src hn N s.report.1 (.inl q.val) = workerAt s ∨
      A.dst hn N s.report.1 (.inl q.val) = workerAt s :=
    q.2.imp (Worker.index r).eq_symm_apply.mpr (Worker.index r).eq_symm_apply.mpr
  rcases hq with hq | hq
  · simpa only [s.cut, hq] using visible_src hn A N s.report.1 q.val
  · simpa only [s.cut, hq] using visible_dst hn A N s.report.1 q.val

private def shrink (q : Here s) : Domain n r (B * P.count) h :=
  ((enumerate hn i (workerAt s)).symm ⟨SlotKey.key q.val, seen s q⟩, q.val.1.1.2, q.val.1.2.2)

private theorem expand_shrink (q : Here s) : expand hn i (workerAt s) (shrink s q) = q := by
  simp only [expand, shrink, Equiv.apply_symm_apply]
  rfl

def encode : Here s ↪ Domain n r (B * P.count) h :=
  ⟨shrink s, fun a b h => Subtype.ext ((expand_shrink s a).symm.trans
    ((congrArg (expand hn i (workerAt s)) h).trans (expand_shrink s b)))⟩

theorem expand_encode (q : Here s) : expand hn i (workerAt s) (encode s q) = q := expand_shrink s q

theorem range_encode (x : Domain n r (B * P.count) h) :
    (∃ q, encode s q = x) ↔ incident s (.inr (.inl (expand hn i (workerAt s) x))) := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [expand_encode]
    exact q.property
  · intro he
    exact ⟨⟨_, he⟩, expand_injective hn i _ (expand_encode s _)⟩

end OAI.LinearAlgebra.MatrixExponent.Processor.SlotKey
end

/-! # Physical stream bits for each candidate class -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

private def onLink (u x y : Worker r) := if x ≠ y ∧ (x = u ∨ y = u) then 1 else 0

private def gate (s : X) (c : Class r) :=
  onLink (workerAt s) (A.src hn N s.report.val (.inr c)) (A.dst hn N s.report.val (.inr c))

variable [LinearOrder (Name n r)] [NeZero (N / 4)]

private theorem stream_eq (hw : N ≤ 2 ^ w) (s : X) (c : Class r) (j : ℕ) :
    (C.numberInOrder.physicalBit s (.inr (.inr c)) j).toNat =
      if 0 < gate s c then
        if j < A.classWidth s.report.val c then (get w s (.inr (.inr c)) j).toNat else 0
      else 0 := by
  let e : Edge P B := .inr (.inr c)
  have he : 0 < gate s c ↔ source s e ≠ target s e ∧ incident s e := by
    unfold gate onLink
    simp only [e, class_here, source, target, Expansion.extraSrc, Expansion.extraDst,
      Function.comp_apply, Sum.elim_inr, ne_eq, Equiv.apply_eq_iff_eq]
    split_ifs <;> simp_all
  change (C.numberInOrder.physicalBit s e j).toNat = _
  simp only [← ite_and, he, and_assoc]
  change (C.numberInOrder.physicalBit s e j).toNat =
    if source s e ≠ target s e ∧ incident s e ∧ j < width s e then _ else _
  unfold physicalBit
  split_ifs with hh
  · rw [C.get_eq hw]
    have hkey : key P B e = .inr (.inr c) := rfl
    have hoff : offset P B e = 0 := rfl
    simp only [hoff, hkey, zero_mul, zero_add]
  · rfl

theorem packed_frame_stream (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w)
    (ht : 2 ^ PacketKernel.height A (packetRows P B) < 2 ^ w)
    (idx : Name n r ↪ Coloring.B w) (a : Coloring.B w → PacketKernel.Spot r)
    (b : Coloring.B w → PackCode.Index (PacketKernel.height A (packetRows P B))) :
    packed (U := raw _) F (C.input (i := i)) (fun s j =>
      (C.numberInOrder.physicalBit s (.inr (.inr (chosen s (a j)))) (b j).val).toNat) 315 := by
  have : NeZero (3 * r) := ⟨by have := hw.pos; omega⟩
  let k (s : X) (j : Coloring.B w) : Name n r := .inr (.inr (chosen s (a j)))
  have hkey := C.packed_chosen (i := i) hw hi idx a
  have hindex := packed.const (U := raw _) F (C.input (i := i)) (fun j => (b j).val)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hz := packed.const (U := raw _) F (C.input (i := i)) (fun _ : Coloring.B w => 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hg := C.packed_get hw hi k idx _ hkey (hindex.mono (by decide))
  have hf := C.packed_frame_width (i := i) hw hi a
  have hl (s : X) (j : Coloring.B w) : A.classWidth s.report.val (chosen s (a j)) < 2 ^ w := by
    let c := chosen s (a j)
    let z : A.Alphabet hn N s.report.val c := (choice (symbols_exist s)) (.inr (.inr c))
    exact ((PacketKernel.symbol_width A (PacketKernel.memberIndex A hn _ c) z).trans
      (PacketKernel.capacity A _)).trans_lt ht
  have ok := hindex.select hf hg hz (fun _ j => (b j).isLt.trans ht) hl
  have hm := C.packed_class_pair (i := i) hw hi idx a onLink
  have hh : 1 < 2 ^ w := Nat.one_lt_pow (by have := hw.large; omega) (by decide)
  have hv := hz.select hm ok hz (fun _ _ => by positivity) (fun _ _ => by unfold onLink; split <;> omega)
  convert hv.mono (n := 315) (by decide) using 1
  funext s j
  exact C.stream_eq hw.bits s (chosen s (a j)) (b j).val

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Processor.FetchSlot -/

/-! # Reading old physical bits at either endpoint -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Diagonal
variable {N l r : ℕ}

def value (y : Pin N l l r → Bool) (u : Fin (3 * r)) : Machine.Ports N l l → Bool :=
  Sum.elim (Pin.literal y u) (Sum.elim (Pin.broadcast y) (Links.view u (Pin.link y)))

/-- Matching `a` pairs `u` with `a-u`, except for a missing self-link. -/
def number (k : Kind r) (u : Fin (3 * r)) : Option (Fin (3 * r)) :=
  match k with
  | .empty => none
  | .literal => some u
  | .broadcast => some ⟨0, u.pos⟩
  | .link a => if u = a - u then none else some (min u (a - u))

private theorem match_of_address (e : Links.Slot (3 * r) N) (h : Fin (N / 4))
    (he : Links.address e = h) : kind (r := r) (l := l) (some (.inr (.inr h))) =
      .link (e.1.val.1 + e.1.val.2) := by
  subst h
  let k := finProdFinEquiv (e.1.val.1 + e.1.val.2, e.2)
  have hp : (Links.address e).val < 3 * r * (N / (4 * (3 * r))) := k.isLt
  have hk : (⟨(Links.address e).val, hp⟩ : Fin _) = k := rfl
  simp [kind, hp, hk, k]

private theorem covered (u : Fin (3 * r)) (e : Links.Slot (3 * r) N) (he : Links.sees u e.1) :
    number (kind (l := l) (some (.inr (.inr (Links.address e))))) u = some e.1.val.1 := by
  let _ : NeZero (3 * r) := ⟨u.pos.ne'⟩
  rw [match_of_address e _ rfl]
  have h := e.1.property
  rcases he with rfl | rfl <;> simp [number, h.ne, h.ne', min_eq_left h.le, min_eq_right h.le]

private theorem has_position (u j : Fin (3 * r)) (p : Fin (N / 4))
    (he : number (kind (l := l) (some (.inr (.inr p)))) u = some j) :
    ∃ e : Links.Slot (3 * r) N, Links.sees u e.1 ∧ Links.address e = p ∧ e.1.val.1 = j := by
  let _ : NeZero (3 * r) := ⟨u.pos.ne'⟩
  by_cases hp : p.val < 3 * r * (N / (4 * (3 * r)))
  swap; · simp [kind, hp, number] at he
  let z := finProdFinEquiv.symm (⟨p.val, hp⟩ : Fin (3 * r * (N / (4 * (3 * r)))))
  let v := z.1 - u
  simp only [kind, dif_pos hp, number] at he
  change (if u = v then none else some (min u v)) = some j at he
  have hn : u ≠ v := by intro h; rw [if_pos h] at he; contradiction
  rw [if_neg hn, Option.some.injEq] at he
  have hi : min u v < max u v := by grind
  let e : Links.Slot (3 * r) N := (⟨(min u v, max u v), hi⟩, z.2)
  refine ⟨e, ?_, Fin.ext ?_, he⟩
  · change u = min u v ∨ u = max u v
    grind
  · change (finProdFinEquiv (min u v + max u v, z.2)).val = p.val
    rw [min_add_max, show u + v = z.1 by simp [v]]
    exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)

theorem number_spec (y : Pin N l l r → Bool) (u : Fin (3 * r)) (p : Machine.Ports N l l) :
    match number (kind (some p)) u with
    | none => value y u p = false
    | some j => ∃ q, prior p j = some q ∧ value y u p = y q := by
  rcases p with k | k | k
  · exact ⟨.inl (u, k), rfl, rfl⟩
  · exact ⟨.inr (.inl k), rfl, rfl⟩
  · cases he : number (kind (l := l) (some (.inr (.inr k)))) u with
    | some j =>
      obtain ⟨e, hu, rfl, rfl⟩ := has_position u j k he
      exact ⟨.inr (.inr e), prior_old (l := l) (.inr (.inr e)) _ rfl, Links.view_address u (Pin.link y) e hu⟩
    | none =>
      have hh : ¬∃ s : {s : Links.Slot (3 * r) N // Links.sees u s.1}, Links.address s.val = k := by
        rintro ⟨s, rfl⟩
        rw [covered u s.val s.property] at he
        contradiction
      change Links.view u (Pin.link y) k = false
      exact Function.extend_apply' (fun s => Pin.link y s.val) (fun _ => false) _ hh

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

/-! # Cost of testing and receiving compactly indexed pins -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Controller Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n} (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (hb : 100 * N ≤ 2 ^ w)
  [NeZero r] [NeZero (3 * r)] [NeZero (N / 4)] [LinearOrder (Name n r)]
  (idx : Name n r ↪ Coloring.B w) (cell : Coloring.B w → Domain N l r)

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

include hw hi hb idx in
theorem packed_pins :
    packed (U := raw _) F C.input (fun (s : X) j => (decode s (cell j)).isSome.toNat) 512 ∧
    packed (U := raw _) F C.input (fun (s : X) j => (shared s (cell j)).toNat) 512 ∧
    packed (U := raw _) F C.input (fun (s : X) j => (expected C s (cell j)).toNat) 512 := by
  let k (s : X) j := query s (cell j)
  let off (s : X) j := placeInClass P.colors (cellPort s (cell j))
  have hk := packed_query (i := i) C hw hi hb cell idx
  have ho := packed_port (i := i) C hw hi hb cell (placeInClass P.colors)
  have hget := C.packed_get hw hi k idx off hk (ho.mono (by decide))
  have hstatus : packed (U := raw _) F C.input (fun (s : X) j => status s (cell j)) 188 :=
    C.packed_pair hw hi k idx hk state
  have hm := packed_mark (i := i) C hw hi hb cell
  have hw' : 12 ≤ 2 ^ w := by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega
  have hmark (s : X) j : mark s (cell j) < 4 := by
    unfold mark
    rw [mode_spec]
    split
    · decide
    · unfold tag; split <;> decide
  have hstate (s : X) j : status s (cell j) < 3 := by
    simp only [status, state]
    split_ifs <;> decide
  have H := packed.binary activity (m := 4) (n := 3) hw' hm hstatus hmark hstate
  have val (s : X) j : activity (mark s (cell j)) (status s (cell j)) < 3 := by
    rw [activity_eq]
    split_ifs <;> decide
  have hfit : fits (fun (s : X) j => activity (mark s (cell j)) (status s (cell j))) :=
    fun s j => (val s j).trans_le (by omega)
  have hs (s : X) j : (decode s (cell j)).isSome = false → shared s (cell j) = false := by
    unfold shared
    cases decode s (cell j) <;> simp
  refine ⟨?_, ?_, ?_⟩
  · convert (H.unary hfit (fun k => if k = 0 then 0 else 1)).mono (n := 512) (by decide) using 1
    funext s j
    rw [activity_eq]
    cases (decode s (cell j)).isSome <;> cases shared s (cell j) <;> rfl
  · convert (H.unary hfit (fun k => if k = 2 then 1 else 0)).mono (n := 512) (by decide) using 1
    funext s j
    rw [activity_eq]
    cases he : (decode s (cell j)).isSome
    · rw [hs s j he]; rfl
    · cases shared s (cell j) <;> rfl
  · have hl := packed.binary (fun k x => if k = 2 then x else 0) (m := 3) (n := 2)
      (by omega) H hget val (fun s j => by cases get w s (k s j) (off s j) <;> decide)
    convert hl.mono (n := 512) (by decide) using 1
    funext s j
    rw [expected_eq s C hw.bits, activity_eq]
    cases he : (decode s (cell j)).isSome
    · rw [hs s j he]; rfl
    · cases shared s (cell j) <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

/-! # The activity and transfer checks for candidate slot bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.SlotKey
open Diagonal Controller Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i
local notation "D" => SlotKey.Domain n r (B * P.count) h

def edge (s : X) (t : D) : Edge P B := .inr (.inl (expand hn i (workerAt s) t))

def active (s : X) (t : D) := decide (incident s (edge s t))

def shared (s : X) (t : D) := decide (incident s (edge s t) ∧ source s (edge s t) ≠ target s (edge s t))

variable [LinearOrder (Name n r)] [NeZero (N / 4)] [NeZero (3 * r)]

def expected (w : ℕ) (s : X) (t : D) : Bool :=
  Controller.get w s (Controller.key P B (edge s t)) (t.2.2.val + h * t.2.1.val)

omit [NeZero (3 * r)] in
theorem expected_eq (hw : N ≤ 2 ^ w) (s : X) (t : D) (hs : shared s t = true) :
    expected w s t = C.numberInOrder.physicalBit s (edge s t) 0 := by
  obtain ⟨hi, hn⟩ := of_decide_eq_true hs
  have he : width s (edge s t) = 1 := rfl
  have hf : source s (edge s t) ≠ target s (edge s t) ∧ incident s (edge s t) ∧ 0 < width s (edge s t) :=
    ⟨hn, hi, he.ge⟩
  rw [physicalBit, dif_pos hf, C.get_eq hw]
  simp only [he, mul_one, add_zero]
  rfl

theorem packed_slots (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (hc : 3 * r * Fintype.card (Name n r) ≤ 2 ^ w)
    (idx : Name n r ↪ Coloring.B w) (cell : Coloring.B w → D) :
    packed (U := raw _) F (C.input (i := i)) (fun s j => (active s (cell j)).toNat) 129 ∧
    packed (U := raw _) F (C.input (i := i)) (fun s j => (shared s (cell j)).toNat) 129 ∧
    packed (U := raw _) F (C.input (i := i)) (fun s j => (expected w s (cell j)).toNat) (37 + 250) := by
  let keys (s : X) (j : Coloring.B w) := Controller.key P B (edge s (cell j))
  have hsize : 3 * r * Fintype.card (Fin (count n r)) ≤ 2 ^ w := by
    apply le_trans _ hc
    apply Nat.mul_le_mul_left
    rw [Fintype.card_fin]
    refine (Nat.div_le_self _ _).trans ?_
    exact Fintype.card_le_of_injective (fun k : SlotKey n r => (Sum.inr (.inl k) : Name n r))
      (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
  have hk : packed (U := raw _) F (C.input (i := i)) (fun s j => (idx (keys s j)).val) 37 :=
    C.workerTable hw hi (fun j => (cell j).1) hsize
      (fun u t => (idx (.inr (.inl (enumerate hn i ((Worker.index r).symm u) t).val))).val)
  have ht := C.packed_pair hw hi keys idx hk
  have ha := ht (fun u x y => (decide (x = u ∨ y = u)).toNat)
  have hs := ht (fun u x y => (decide ((x = u ∨ y = u) ∧ x ≠ y)).toNat)
  simp only [keys, ends_eq] at ha hs
  refine ⟨ha, hs, ?_⟩
  have he := packed.const (U := raw _) F (C.input (i := i)) (fun j => (cell j).2.2.val + h * (cell j).2.1.val)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  exact C.packed_get hw hi keys idx _ hk (he.mono (by decide))

end OAI.LinearAlgebra.MatrixExponent.Processor.SlotKey
end

/-! # A fixed private tape shared by all workers and feasible reports -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w k : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

abbrev Guess (P : Format N l d n r h) (B : ℕ) :=
  PinIndex.Domain N l r ⊕ SlotKey.Domain n r (B * P.count) h

abbrev XIn (P : Format N l d n r h) (B : ℕ) := Machine.Ports N l l ⊕ Guess P B

abbrev WithGuess (P : Format N l d n r h) (A : Expansion F n h) (hn : 2 ≤ n)
    (M : Bank (Fin n)) (B : ℕ) (i : Fin n) :=
  Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i × (Guess P B → Bool)

def tapeIn (z : WithGuess P A hn M B i) : XIn P B → Bool := Sum.elim (C.input z.1) z.2

theorem lift (hx : Fintype.card (XIn P B) ≤ 2 ^ w) {f : Array X w}
    (hf : packed (U := raw _) F C.input f k) :
    packed (U := raw _) F C.tapeIn (fun z => f z.1) (k + 2) :=
  hf.lift C.tapeIn Prod.fst Sum.inl hx (fun _ => rfl)

def collect (s : X) (p : {e : Pin N l l r // incident s (.inl e)} ↪ PinIndex.Domain N l r) :
    LocalBit s ↪ Guess P B :=
  Equiv.subtypeSum.toEmbedding.trans (p.sumMap (SlotKey.encode s))

abbrev gather (hfa : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N) (s : X) : LocalBit s ↪ Guess P B :=
  collect s (PinIndex.encode hfa s)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! # Checking a fixed private tape in place of a variable set of local bits -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal Finset

variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}

variable (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

def used : Guess P B → Bool := Sum.elim (fun j => (PinIndex.decode s j).isSome) (SlotKey.active s)

def sent : Guess P B → Bool := Sum.elim (PinIndex.shared s) (SlotKey.shared s)

omit [Fintype F] in
theorem used_iff (j : Guess P B) : used s j = true ↔ ∃ e, gather hf s e = j := by
  constructor
  · intro hu
    cases j with
    | inl j =>
      obtain ⟨q, h⟩ := Option.isSome_iff_exists.mp hu
      obtain ⟨hq, he⟩ := (PinIndex.decode_eq hf s j q).mp h
      exact ⟨⟨.inl q, hq⟩, congrArg Sum.inl he⟩
    | inr j =>
      obtain ⟨q, he⟩ := (SlotKey.range_encode s j).mpr (of_decide_eq_true hu)
      exact ⟨⟨.inr q.1, q.2⟩, congrArg Sum.inr he⟩
  · rintro ⟨⟨q|q, h⟩, rfl⟩
    · change (PinIndex.decode s (PinIndex.encode hf s ⟨q, h⟩)).isSome = true
      rw [PinIndex.decode_encode]; rfl
    · change decide (incident s (.inr (.inl (SlotKey.expand hn i (workerAt s)
        (SlotKey.encode s ⟨q, h⟩))))) = true
      rw [SlotKey.expand_encode, decide_eq_true_eq]
      exact h

omit [Fintype F] in
theorem sent_iff (e : LocalBit s) :
    sent s (gather hf s e) = true ↔ source s (wrap e.1) ≠ target s (wrap e.1) := by
  rcases e with ⟨q|q, h⟩
  · change PinIndex.shared s (PinIndex.encode hf s ⟨q, h⟩) = true ↔ _
    simp only [PinIndex.shared, PinIndex.decode_encode, Option.any_some, decide_eq_true_eq, wrap]
  · change SlotKey.shared s (SlotKey.encode s ⟨q, h⟩) = true ↔ _
    have he : incident s (.inr (.inl q)) := h
    simp only [SlotKey.shared, SlotKey.edge, SlotKey.expand_encode, decide_eq_true_eq, he, true_and, wrap]

omit [Fintype F] in
theorem literal_eq (x : Guess P B → Bool) :
    Pin.literal (localPins s (x ∘ gather hf s)) s.site = fun j => x (.inl (.inl j)) := by
  funext j
  obtain ⟨he, hv⟩ := (PinIndex.decode_eq hf s _ _).mp (PinIndex.decode_left s j)
  change fullBit s _ (.inl (.inl (s.site, j))) = _
  have ht : incident s (wrap (.inl (.inl (s.site, j)))) := he
  rw [fullBit, dif_pos ht]
  exact congrArg (fun i => x (.inl i)) hv

variable [LinearOrder (Name n r)] [NeZero (N / 4)]

def expected (w : ℕ) : Guess P B → Bool := Sum.elim (PinIndex.expected C s) (SlotKey.expected w s)

private theorem assigned (hw : N ≤ 2 ^ w) (e : LocalBit s) (he : sent s (gather hf s e) = true) :
    C.expected s w (gather hf s e) = C.numberInOrder.physicalBit s (wrap e.1) 0 := by
  rcases e with ⟨q|q, h⟩
  · change PinIndex.expected C s (PinIndex.encode hf s ⟨q, h⟩) = _
    simp only [PinIndex.expected, PinIndex.decode_encode, Option.any_some, wrap]
  · let v : SlotKey.Here s := ⟨q, h⟩
    exact (SlotKey.expected_eq C hw s (SlotKey.encode s v) he).trans
      (congrArg (fun t => C.numberInOrder.physicalBit s (.inr (.inl t)) 0)
        (SlotKey.expand_encode s v))

def accept (used sent expected bit : Bool) : Bool :=
  if used then (!sent || (expected == bit)) else !bit

def pass (w : ℕ) (x : Guess P B → Bool) : Prop :=
  ∀ j, accept (used s j) (sent s j) (C.expected s w j) (x j) = true

private theorem pass_iff (hw : N ≤ 2 ^ w) (x : Guess P B → Bool) :
    C.pass s w x ↔ C.numberInOrder.Matches s (x ∘ gather hf s) ∧
      ∀ j, x j = false ∨ ∃ e, gather hf s e = j := by
  have h₁ (e : LocalBit s) := (used_iff hf s _).mpr ⟨e, rfl⟩
  constructor
  · intro hp
    constructor
    · intro e he
      have he' := (sent_iff hf s e).mpr he
      have ht := hp (gather hf s e)
      simp only [accept, h₁, he', ite_true, Bool.not_true, Bool.false_or, beq_iff_eq] at ht
      exact ht.symm.trans (C.assigned hf s hw e he')
    · intro j
      by_cases h : used s j = true
      · exact .inr ((used_iff hf s j).mp h)
      · left
        simpa [accept, h] using hp j
  · rintro ⟨hm, hx⟩ j
    by_cases h : used s j = true
    · obtain ⟨e, rfl⟩ := (used_iff hf s j).mp h
      by_cases hp : sent s (gather hf s e) = true
      · have he := hm e ((sent_iff hf s e).mp hp)
        simp [accept, h, hp, C.assigned hf s hw e hp, ←he]
      · simp [accept, h, hp]
    · have he := (hx j).resolve_right (mt (used_iff hf s j).mpr h)
      simp [accept, h, he]

theorem sum_pass (hw : N ≤ 2 ^ w) (f : (LocalBit s → Bool) → F) :
    (∑ x : Guess P B → Bool, if C.pass s w x then f (x ∘ gather hf s) else 0) =
      ∑ x, if C.numberInOrder.Matches s x then f x else 0 := by
  rw [← sum_padded (gather hf s) (fun x => if C.numberInOrder.Matches s x then f x else 0)]
  apply sum_congr rfl
  intro x _
  simp only [C.pass_iff hf s hw, unused, prod_ite_zero, prod_const_one, mem_univ, forall_const,
    ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-!
# Checking the fixed private tape

Unused cells are pinned to zero, shared cells must match their routed
bits, and every worker checks its own literal. The circuit treats the
worker identifier and the report as inputs.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal Classical Install OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] {w : ℕ}

private theorem bit_lt (b : Bool) : b.toNat < 2 := by cases b <;> decide

private theorem packed_accept {S I : Type} [Fintype I] {inp : S → I → Bool}
    {a b c d : S → Coloring.B w → Bool} {k : ℕ} (hw : 16 ≤ 2 ^ w)
    (ha : packed (U := raw _) F inp (fun s j => (a s j).toNat) k)
    (hb : packed (U := raw _) F inp (fun s j => (b s j).toNat) k)
    (hc : packed (U := raw _) F inp (fun s j => (c s j).toNat) k)
    (hd : packed (U := raw _) F inp (fun s j => (d s j).toNat) k) :
    packed (U := raw _) F inp
      (fun s j => (accept (a s j) (b s j) (c s j) (d s j)).toNat) (k + 64) := by
  let pair (x y : ℕ) := 2 * x + y
  have h (x y : Bool) : pair x.toNat y.toNat < 4 := by cases x <;> cases y <;> decide
  have h₁ := packed.binary pair (m := 2) (n := 2) (by omega) ha hb
    (fun _ _ => bit_lt _) (fun _ _ => bit_lt _)
  have h₂ := packed.binary pair (m := 2) (n := 2) (by omega) hc hd
    (fun _ _ => bit_lt _) (fun _ _ => bit_lt _)
  let join (x y : ℕ) := (accept (x / 2 == 1) (x % 2 == 1) (y / 2 == 1) (y % 2 == 1)).toNat
  have H := packed.binary join (m := 4) (n := 4) hw h₁ h₂ (fun _ _ => h _ _) (fun _ _ => h _ _)
  convert H.mono (n := k + 64) (by omega) using 1
  funext s j
  cases a s j <;> cases b s j <;> cases c s j <;> cases d s j <;> simp [join, pair, accept]

variable [Fintype F] {N l d B n r h : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}
  [NeZero r] [NeZero (3 * r)] [NeZero (N / 4)] [LinearOrder (Name n r)]

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i
local notation "Y" => WithGuess P A hn M B i

private abbrev Test (P : Format N l d n r h) (B : ℕ) := Guess P B ⊕ Fin l

private def checkCell (w : ℕ) (z : Y) : Test P B → Bool
  | .inl q => accept (used z.1 q) (sent z.1 q) (C.expected z.1 w q) (z.2 q)
  | .inr j => z.2 (.inl (.inl j)) == C.code (some (z.1.site, z.1.script)) j

variable (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (hb : 100 * N ≤ 2 ^ w)
  (hx : Fintype.card (XIn P B) ≤ 2 ^ w) (hc : 3 * r * Fintype.card (Name n r) ≤ 2 ^ w)
  (idx : Name n r ↪ Coloring.B w) (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N)

include hw hi hb hx hc idx in
private theorem packed_cells (p : Coloring.B w → Test P B) :
    packed (U := raw _) F C.tapeIn (fun (z : Y) j => (C.checkCell w z (p j)).toNat) 606 := by
  have hw' : 16 ≤ 2 ^ w := by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega
  have hw1 : 1 ≤ w := by have := hw.large; omega
  have read (f : Coloring.B w → XIn P B) :
      packed (U := raw _) F C.tapeIn (fun (z : Y) j => (C.tapeIn z (f j)).toNat) 514 :=
    (packed.named F C.tapeIn f (c := 0) (by rwa [pow_zero, mul_one])).mono (by decide)
  have H (p : Coloring.B w → Guess P B)
      (hu : packed (U := raw _) F C.input (fun (s : X) j => (used s (p j)).toNat) 512)
      (hs : packed (U := raw _) F C.input (fun (s : X) j => (sent s (p j)).toNat) 512)
      (he : packed (U := raw _) F C.input (fun (s : X) j => (C.expected s w (p j)).toNat) 512) :
      packed (U := raw _) F C.tapeIn (fun (z : Y) j => (C.checkCell w z (.inl (p j))).toNat) 578 :=
    packed_accept hw' (C.lift hx hu) (C.lift hx hs) (C.lift hx he) (read (Sum.inr ∘ p))
  apply packed.casesOn (c := 592) hw1 (fun z (_ : Unit) j => (C.checkCell w z j).toNat)
    (fun _ => ()) p
  · intro f
    apply packed.casesOn (c := 578) hw1 (fun z (_ : Unit) j => (C.checkCell w z (.inl j)).toNat)
      (fun _ => ()) f
    · intro a
      obtain ⟨hu, hs, he⟩ := PinIndex.packed_pins (i := i) C hw hi hb idx a
      exact H (Sum.inl ∘ a) hu hs he
    · intro a
      obtain ⟨hu, hs, he⟩ := SlotKey.packed_slots (i := i) C hw hi hc idx a
      exact H (Sum.inr ∘ a) (hu.mono (by decide)) (hs.mono (by decide)) (he.mono (by decide))
  · intro a
    have h₁ := read (fun j => .inr (.inl (.inl (a j))))
    have h₂ := read (fun j => .inl (.inl (a j)))
    have hsame := packed.binary (fun x y => (x == y).toNat) (m := 2) (n := 2) (by omega)
      h₁ h₂ (fun _ _ => bit_lt _) (fun _ _ => bit_lt _)
    convert hsame.mono (n := 592) (by decide) using 1
    funext z j
    change (_ == _).toNat = ((z.2 (.inl (.inl (a j)))).toNat ==
      (C.code (some (z.1.site, z.1.script)) (a j)).toNat).toNat
    cases z.2 (.inl (.inl (a j))) <;> cases C.code (some (z.1.site, z.1.script)) (a j) <;> rfl

include hw hi hb hx hc idx in
theorem private_net :
    ∃ f, Weight F f (2 ^ w * (100 + w) ^ 650) ∧ ∀ z : Y, f (C.tapeIn z) =
      if C.pass z.1 w z.2 then Pin.mask F (workerAt z.1) (C.code (some (z.1.site, z.1.script)))
        (localPins z.1 (z.2 ∘ gather hf z.1)) else 0 := by
  have hl : 0 < l := by have := C.literal; omega
  let _ : Nonempty (Test P B) := ⟨.inr ⟨0, hl⟩⟩
  obtain ⟨e⟩ : Nonempty (Test P B ↪ Coloring.B w) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    apply le_trans _ hx
    simp only [Test, XIn, Machine.Ports, Fintype.card_sum, Fintype.card_fin]
    omega)
  let p := Function.invFun e
  have hp : Function.Surjective p := (Function.leftInverse_invFun e.injective).surjective
  have hw' : 16 ≤ 2 ^ w := by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega
  have h := C.packed_cells (i := i) hw hi hb hx hc idx p
  obtain ⟨b, hb, he⟩ := packed.conjunction (by have := hw.large; omega) h
    (fun _ _ => (bit_lt _).trans_le (by omega))
  have hout := hb.weight (Weight.dense F Unit (fun x => if x () then 1 else 0))
  refine ⟨_, hout.mono ?_, fun z => ?_⟩
  · rw [Fintype.card_unit]
    let T := 2 ^ w * (100 + w) ^ 608
    have ht : 16 ≤ T := hw'.trans (Nat.le_mul_of_pos_right _ (by positivity))
    calc
      _ ≤ T * 2 := by
        rw [show 606 + 2 = 608 by decide, show (8 : ℕ) * 2 ^ 1 = 16 by decide]
        exact (Nat.add_le_add_left ht T).trans_eq (mul_two T).symm
      _ ≤ T * (100 + w) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ w * (100 + w) ^ 609 := by unfold T; rw [mul_assoc, ← pow_succ]
      _ ≤ _ := by gcongr <;> omega
  · have ht : (∀ j, (C.checkCell w z (p j)).toNat = 1) ↔
        C.pass z.1 w z.2 ∧ (fun j => z.2 (.inl (.inl j))) = C.code (some (z.1.site, z.1.script)) := by
      have hu : (∀ j, (C.checkCell w z (p j)).toNat = 1) ↔
          ∀ t, C.checkCell w z t = true := by
        simp only [Bool.toNat_eq_one]
        constructor
        · intro h t; obtain ⟨j, rfl⟩ := hp t; exact h j
        · exact fun h _ => h _
      rw [hu, Sum.forall]
      simp only [checkCell, beq_iff_eq, pass, funext_iff]
    simp only [Function.comp_apply, he, decide_eq_true_eq, ht, Pin.mask, workerAt,
      Equiv.apply_symm_apply, literal_eq, ite_and]

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! # Reading a colored processor input from the compact array -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Controller Diagonal Classical
variable {F : Type} [Field F] {N l d B n r h : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)} {i : Fin n}
  (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i
local notation "Y" => WithGuess P A hn M B i

def read (z : Y) (j u : ℕ) : Bool :=
  if hj : j < Fintype.card (Selected P.colors (axis z.1) (symbol z.1)) then
    if hu : u < 3 * r then
      let p := ((Fintype.equivFin (Selected P.colors (axis z.1) (symbol z.1))).symm ⟨j, hj⟩).val
      if A.owner hn N z.1.report.val (P.colors p) = workerAt z.1 then
        value (localPins z.1 (z.2 ∘ gather hf z.1)) ⟨u, hu⟩ p else false
    else false
  else false

private theorem pin_read (z : Y) (e : Domain N l r) {q : Pin N l l r}
    (he : decode z.1 e = some q) :
    localPins z.1 (z.2 ∘ gather hf z.1) q = z.2 (.inl e) := by
  obtain ⟨hq, rfl⟩ := (decode_eq hf z.1 e q).mp he
  change fullBit z.1 _ (.inl q) = _
  rw [fullBit_at _ _ _ hq]
  rfl

def direct : Option (Machine.Ports N l l) → Option (Domain N l r)
  | some (.inl k) => some (.inl k)
  | _ => none

variable [NeZero r]

def access (s : X) (k : Fin (4 * N / r)) (u : Fin (3 * r)) : Option (Domain N l r) :=
  let e := .inr (k, u)
  let p := cellPort s e
  let st := status s e
  if st = 0 then none else
  if st = 1 ∧ (direct (r := r) p).isSome then direct p else
    (number (kind p) u).map (fun j => .inr (k, j))

private theorem status_port (s : X) (k : Fin (4 * N / r)) (u : Fin (3 * r)) (p : Machine.Ports N l l)
    (hp : cellPort s (.inr (k, u)) = some p) :
    status s (.inr (k, u)) = state s.site u (Worker.index r (A.owner hn N s.report.val (P.colors p))) := by
  unfold status query
  rw [hp]
  change state _ ((Worker.index r) ((Worker.index r).symm _)) _ = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem read_access (z : Y) (k : Fin (4 * N / r)) (u : Fin (3 * r)) :
    read hf z k.val u.val = (access z.1 k u).any (fun e => z.2 (.inl e)) := by
  let s := z.1
  let t := Selected P.colors (axis s) (symbol s)
  let y := localPins s (z.2 ∘ gather hf s)
  unfold read
  by_cases hk : k.val < Fintype.card t
  swap
  · have he : cellPort s (.inr (k, u)) = none := dif_neg hk
    rw [dif_neg hk]
    simp [access, show cellPort z.1 (.inr (k, u)) = none from he, direct, kind, number]
  rw [dif_pos hk, dif_pos u.isLt]
  let p := ((Fintype.equivFin t).symm ⟨k.val, hk⟩).val
  let dest := A.owner hn N s.report.val (P.colors p)
  change (if dest = workerAt s then value y u p else false) =
    (access s k u).any _
  have hp : cellPort s (.inr (k, u)) = some p := dif_pos hk
  have hs : status s (.inr (k, u)) = state s.site u (Worker.index r dest) :=
    status_port s k u p hp
  unfold access
  dsimp only
  rw [hs, hp]
  by_cases hd : dest = workerAt s
  swap
  · have he : s.site ≠ Worker.index r dest :=
      fun h => hd ((Worker.index r).eq_symm_apply.mpr h.symm)
    simp [hd, state, he]
  have he : s.site = Worker.index r dest := ((Worker.index r).eq_symm_apply.mp hd).symm
  rw [if_pos hd, state, if_pos he]
  have dir : (direct (r := r) (some p)).isSome = true ↔ ∃ j, p = .inl j := by
    rcases p with j|j <;> simp [direct]
  by_cases own : s.site = u ∧ (direct (r := r) (some p)).isSome
  · obtain ⟨u', hj⟩ := dir.mp own.2
    rw [if_pos own.1, hj]
    simp only [direct, Option.isSome_some, and_self, ite_true, one_ne_zero, ite_false, Option.any_some]
    rw [← own.1]
    exact pin_read hf z _ (decode_left s _)
  have hn' : (if s.site = u then 1 else 2) ≠ 0 := by split <;> decide
  have hd' : ¬ ((if s.site = u then 1 else 2) = 1 ∧ (direct (r := r) (some p)).isSome) := by
    split <;> grind
  rw [if_neg hn', if_neg hd']
  have ht := number_spec y u p
  cases hnum : number (kind (some p)) u with
  | none => rwa [hnum] at ht
  | some j =>
    rw [hnum] at ht
    obtain ⟨q, hq, hv⟩ := ht
    obtain ⟨hq', hj⟩ := prior_spec hq
    have hi : target s (.inl q) = s.site := by
      change Worker.index r (A.owner hn N s.report.val (P.colors q.position)) = _
      rw [hq']; exact he.symm
    have ho : ¬ PinIndex.own s q := by
      rintro ⟨x, rfl⟩
      have hx : p = .inl x := hq'.symm
      rw [hx] at hnum
      have hu : u = j := Option.some.inj hnum
      exact own ⟨(Fin.ext hj).trans hu.symm, dir.mpr ⟨x, hx⟩⟩
    have hi' := (decode_right s k j q).mpr ⟨hq' ▸ hp, hj, hi, ho⟩
    exact hv.trans (pin_read hf z _ hi')

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

/-! # Collecting original tape bits by parallel reads -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex

open Controller Diagonal Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n} (hw : Limits A N r (B * P.count) w)
  (hi : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w) (hb : 100 * N ≤ 2 ^ w)
  (hx : Fintype.card (XIn P B) ≤ 2 ^ w) [NeZero r] [LinearOrder (Name n r)]
  (idx : Name n r ↪ Coloring.B w) (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N)

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i
local notation "Y" => WithGuess P A hn M B i

include hw hi hb idx in
private theorem packed_access (k : Coloring.B w → Fin (4 * N / r)) (u : Coloring.B w → Fin (3 * r))
    (fn : Option (Domain N l r) → ℕ) :
    packed (U := raw _) F C.input (fun (s : X) j => fn (access s (k j) (u j))) 300 := by
  let cell (j : Coloring.B w) : Domain N l r := .inr (k j, u j)
  let f (s : X) j := number (kind (cellPort s (cell j))) (u j)
  let e := Fintype.equivFin (Option (Fin (3 * r)))
  have hf : packed (U := raw _) F C.input (fun s j => (e (f s j)).val) 96 :=
    packed_kind C hw hi hb cell (fun a b => (e (number a b)).val)
  have hcap : Fintype.card (Option (Fin (3 * r))) * Fintype.card (Fin (4 * N / r)) ≤ 2 ^ w := by
    rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
    have := Nat.mul_div_le (4 * N) r
    have := Nat.div_le_self (4 * N) r
    nlinarith
  have H (v : Coloring.B w → ℕ) : packed (U := raw _) F (C.input (i := i)) (fun _ => v) 2 :=
    packed.const (U := raw _) F _ _ (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  let _ : Nonempty (Fin (4 * N / r)) := ⟨k 0⟩
  let e' := Fintype.equivFin (Fin (4 * N / r))
  let g (v : Option (Fin (3 * r))) (j : Fin (4 * N / r)) := fn (v.map (fun x => .inr (j, x)))
  have right := packed.named_table g hcap f (fun _ j => k j) e e' hf (H (fun j => (e' (k j)).val))
  have left := packed_port (i := i) C hw hi hb cell (fun p => fn (direct p))
  have lit := packed_port (i := i) C hw hi hb cell (fun p => (direct (r := r) p).isSome.toNat)
  have hstat : packed (U := raw _) F C.input (fun (s : X) j => status s (cell j)) 188 :=
    C.packed_pair hw hi _ idx (packed_query C hw hi hb cell idx) state
  have h2 : 2 < 2 ^ w := by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega
  have ht : fits (fun (s : X) j => status s (cell j)) := by
    intro s j
    simp only [status, state]
    split_ifs <;> omega
  have hl : fits (fun (s : X) j => (direct (r := r) (cellPort s (cell j))).isSome.toNat) := by
    intro s j
    dsimp only
    cases (direct (r := r) (cellPort s (cell j))).isSome <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have hone : fits (fun (_ : X) (_ : Coloring.B w) => 1) := fun _ _ => (by omega : 1 < 2 ^ w)
  have a := lit.choose_eq (H (fun _ => 1)) left right hl hone
  have b := hstat.choose_eq (H (fun _ => 1)) a right ht hone
  have c := hstat.choose_eq (H (fun _ => 0)) (H (fun _ => fn none)) b ht
    (fun _ _ => Nat.two_pow_pos w)
  convert c.mono (n := 300) (by decide) using 1
  funext s j
  unfold access f g
  change fn (if status s (cell j) = 0 then none else
    if status s (cell j) = 1 ∧ (direct (r := r) (cellPort s (cell j))).isSome
      then _ else _) = _
  cases (direct (r := r) (cellPort s (cell j))).isSome <;>
    simp only [Bool.false_eq_true, and_false, and_true, ite_false, Bool.toNat_true, Bool.toNat_false] <;>
    split_ifs <;> first | rfl | contradiction

include hw hi hb hx idx in
private theorem bounded_read (k : Coloring.B w → Fin (4 * N / r)) (u : Coloring.B w → Fin (3 * r)) :
    packed (U := raw _) F C.tapeIn (fun (z : Y) j => (read hf z (k j).val (u j).val).toNat) 400 := by
  let D := Domain N l r
  let o : D := .inr (k 0, u 0)
  let _ : Nonempty D := ⟨o⟩
  have hcard : Fintype.card D ≤ Fintype.card (Coloring.B w) := by
    rw [Fintype.card_fin]
    apply le_trans _ hx
    exact Fintype.card_le_of_injective (fun j : D => (Sum.inr (.inl j) : XIn P B))
      (fun _ _ he => Sum.inl.inj (Sum.inr.inj he))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let choice (z : Y) j := access z.1 (k j) (u j)
  have H (f : Option D → ℕ) : packed (U := raw _) F C.tapeIn (fun z j => f (choice z j)) 302 :=
    C.lift hx (packed_access C hw hi hb idx k u f)
  have named (p : Coloring.B w → D) :
      packed (U := raw _) F C.tapeIn (fun (z : Y) j => (z.2 (.inl (p j))).toNat) 2 :=
    packed.named F (C.tapeIn (i := i)) (fun j => .inr (.inl (p j))) (c := 0)
      (by rw [pow_zero, mul_one]; exact hx)
  have hget := packed.fetch (fun z j => (choice z j).getD o) e
    (fun z t => (z.2 (.inl t)).toNat) (H (fun p => (e (p.getD o)).val)) named
  have hk := H (fun p => p.isSome.toNat)
  have hbool (b : Bool) : b.toNat < 2 := by cases b <;> decide
  have ht := packed.binary (fun k x => if k = 1 then x else 0) (m := 2) (n := 2)
    (by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega) hk hget
    (fun _ _ => hbool _) (fun _ _ => hbool _)
  convert ht.mono (n := 400) (by decide) using 1
  funext z j
  rw [read_access]
  unfold choice
  cases access z.1 (k j) (u j) <;> rfl

include hw hi hb hx idx in
theorem packed_read (j u : Coloring.B w → ℕ) :
    packed (U := raw _) F C.tapeIn (fun (z : Y) t => (read hf z (j t) (u t)).toNat) 512 := by
  have hR := hw.pos
  have hN := C.links
  let _ : NeZero (3 * r) := ⟨by omega⟩
  let _ : NeZero (4 * N / r) := ⟨(Nat.div_pos (by nlinarith) hR).ne'⟩
  have h := bounded_read (i := i) C hw hi hb hx idx hf (fun t => Fin.ofNat _ (j t))
    (fun t => Fin.ofNat _ (u t))
  let ok (t : Coloring.B w) := j t < 4 * N / r ∧ u t < 3 * r
  have hv := packed.const (U := raw _) F (C.tapeIn (i := i)) (fun t => if ok t then 1 else 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact hx)
  have ht := packed.binary (fun k x => if k = 1 then x else 0) (m := 2) (n := 2)
    (by have := hw.large; have := Nat.lt_two_pow_self (n := w); omega) hv h
    (by intro z t; split <;> decide)
    (fun _ _ => (show ∀ b : Bool, b.toNat < 2 from fun b => by cases b <;> decide) _)
  convert ht.mono (n := 512) (by decide) using 1
  funext z t
  by_cases H : ok t
  · simp only [if_pos H, ite_true, Fin.val_ofNat, Nat.mod_eq_of_lt H.1, Nat.mod_eq_of_lt H.2]
  · rw [if_neg H, if_neg (by decide : 0 ≠ 1)]
    have hp : Fintype.card (Selected P.colors (axis z.1) (symbol z.1)) ≤ 4 * N / r :=
      (Nat.le_div_iff_mul_le hR).mpr (project_bound _ hf _ _)
    unfold read
    split
    · rename_i hj
      rw [dif_neg (fun ht => H ⟨hj.trans_le hp, ht⟩)]
      rfl
    · rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.PinIndex
end

/-! # Fetching slot bits from the private tape at variable template names -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l d B n r h w c : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i
local notation "Slot" => Position n r (B * P.count) h × Bool
local notation "Dom" => SlotKey.Domain n r (B * P.count) h

private def colNumber (hn : 2 ≤ n) (i : Fin n) (u : Worker r) : Name n r → ℕ
  | .inr (.inl k) =>
    if he : SlotKey.focus hn i u k = Layout.symbol u then
      ((SlotKey.enumerate hn i u).symm ⟨k, he⟩).val
    else 0
  | _ => 0

omit [Fintype F] in
private theorem encode_col (s : X) (e : SlotKey.Here s) :
    (SlotKey.encode s e).1.val = colNumber hn i (workerAt s) (key P B (.inr (.inl e.val))) := by
  rw [← SlotKey.expand_encode s e]
  let k := SlotKey.enumerate hn i (workerAt s) (SlotKey.encode s e).1
  change _ = colNumber hn i (workerAt s) (.inr (.inl k.val))
  rw [colNumber, dif_pos k.property]
  exact congrArg Fin.val ((SlotKey.enumerate hn i (workerAt s)).symm_apply_apply _).symm

private def slotCode (hc : Fintype.card Dom ≤ 2 ^ w) : Dom ↪ Coloring.B w :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).toEmbedding.trans
    (Fin.castLEEmb (by simpa [SlotKey.Domain] using hc))

omit [Fintype F] in
private theorem encode_offset (hc : Fintype.card Dom ≤ 2 ^ w) (s : X) (e : SlotKey.Here s) :
    (slotCode hc (SlotKey.encode s e)).val =
      e.val.1.2.2.val + h * e.val.1.1.2.val +
        (B * P.count * h) * colNumber hn i (workerAt s) (key P B (.inr (.inl e.val))) := by
  rw [← encode_col]
  rfl

variable [LinearOrder (Name n r)]

theorem packed_slot (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (XIn P B) ≤ 2 ^ w) (hc : 3 * r * Fintype.card (Name n r) ≤ 2 ^ w)
    (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)
    (slot : X → Coloring.B w → Slot) (idx : Name n r ↪ Coloring.B w)
    (hk : packed (U := raw _) F C.input (fun s j => (idx (key P B (.inr (.inl (slot s j))))).val) c)
    (low : Coloring.B w → ℕ)
    (hlow : ∀ s j, (slot s j).1.2.2.val + h * (slot s j).1.1.2.val = low j) :
    packed (U := raw _) F C.tapeIn
      (fun z j => (fullBit z.1 (z.2 ∘ gather hf z.1) (.inr (slot z.1 j))).toNat) (c + 128) := by
  have : Nonempty (Name n r) := ⟨.inl (.inr (fun _ => ⟨0, hw.pos⟩))⟩
  have hI : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w := by
    rw [Fintype.card_sum] at hi
    omega
  have hD : Fintype.card Dom ≤ 2 ^ w := by
    rw [Fintype.card_sum, Fintype.card_sum (α := PinIndex.Domain N l r)] at hi
    omega
  let keys (s : X) j := key P B (.inr (.inl (slot s j)))
  let K (s : X) j := low j + (B * P.count * h) * colNumber hn i (workerAt s) (keys s j)
  have hb := C.packed_workerLookup hw hI hc keys idx hk (fun u k => (B * P.count * h) * colNumber hn i u k)
  have ha := packed.const (U := raw _) F (C.input (i := i)) low (m := 0) (by rw [pow_zero, mul_one]; exact hI)
  have hK : packed (U := raw _) F C.input K (c + 51) := (ha.add hb).mono (by omega)
  let p : Coloring.B w → XIn P B := Function.extend (slotCode hD)
    (fun j => .inr (.inr j)) (fun _ => .inl (.inl ⟨0, by have := C.literal; omega⟩))
  have hv := packed.named F (C.tapeIn (i := i)) p (c := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hget := hv.lookup (C.lift hi hK)
  let f (s : X) (j : Coloring.B w) := if incident s (.inr (.inl (slot s j))) then 1 else 0
  have hflag : packed (U := raw _) F C.input f (c + 92) := by
    have h := C.packed_pair hw hI keys idx hk (fun u a b => if a = u ∨ b = u then 1 else 0)
    simpa only [keys, ends_eq] using h
  have z0 := packed.const (U := raw _) F (C.tapeIn (i := i)) (fun _ : Coloring.B w => 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact hi)
  have hsize : 1 < 2 ^ w := Nat.one_lt_pow (by have := hw.large; omega) (by decide)
  have H := z0.select (C.lift hi hflag) hget z0
    (fun _ _ => pow_pos (by decide) _) (fun _ _ => by unfold f; split <;> omega)
  convert H.mono (n := c + 128) (by omega) using 1
  funext z j
  by_cases he : incident z.1 (.inr (.inl (slot z.1 j)))
  · let e : SlotKey.Here z.1 := ⟨slot z.1 j, he⟩
    have eq : Fin.ofNat (2 ^ w) (K z.1 j) = slotCode hD (SlotKey.encode z.1 e) := by
      have ho := encode_offset hD z.1 e
      have ho' : (slotCode hD (SlotKey.encode z.1 e)).val = K z.1 j := by
        simpa only [e, hlow, K, keys] using ho
      rw [← ho']
      exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
    have ht : incident z.1 (wrap (.inr (slot z.1 j))) := he
    unfold fullBit
    rw [dif_pos ht]
    simp only [f, he, ite_true, zero_lt_one, eq, p, (slotCode hD).injective.extend_apply]
    rfl
  · simp [f, he, fullBit, wrap]

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Processor.Handle -/

/-! # A worker as a sum over local bits and independent class kernels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal
variable {F : Type} [Field F] [Fintype F] {N l n d r h B : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}
  (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)

private def localCoeff (v : Local s) :=
  Encoded.localize (source s) (target s) (A.ExtraSymbol hn N s.report.1)
    (fun j x => C.joint s.report s.script (C.code (some (s.site, s.script))) ((Worker.index r).symm j)
      (fun e => x (.inl e)) (fun e => x (.inr e))) s.site v

private theorem localCoeff_eq (hw : P.which = (Format.prescribed d h P.count P.colors).which)
    (x : LocalBit s → Bool) (z : Symbols s) :
    C.localCoeff s (localEquiv s (x, z)) =
      Pin.mask F (workerAt s) (C.code (some (s.site, s.script))) (localPins s x) *
        (M.result F (Sum.elim (C.bankData s x) s.script) * A.factor (localAssignment s x z) (workerAt s)) := by
  unfold localCoeff Encoded.localize
  rw [dif_pos (symbols_exist s)]
  exact C.joint_eq s hw x z

private theorem site_local :
    C.site s.site s.script s.report s.physical =
      if C.relay s then ∑ v : Local s, if C.Received s v then C.localCoeff s v else 0 else 0 := by
  unfold site Expansion.extraProcessor
  rw [Encoded.worker_eq]
  apply if_congr
  · exact Iff.rfl
  · refine Finset.sum_congr ?_ ?_
    · ext; simp
    intro z _
    exact if_congr Iff.rfl rfl rfl
  · rfl

/-- After the relay check, sum over just the incident bit symbols. The
packet batch includes the private sums for all incident class symbols. -/
theorem site_eq (hw : P.which = (Format.prescribed d h P.count P.colors).which) :
    C.site s.site s.script s.report s.physical =
      if C.relay s then ∑ x : LocalBit s → Bool, if C.Matches s x then
        Pin.mask F (workerAt s) (C.code (some (s.site, s.script))) (localPins s x) *
          (M.result F (Sum.elim (C.bankData s x) s.script) * PacketKernel.batch A i (C.frames s x))
        else 0 else 0 := by
  rw [C.site_local s]
  split_ifs
  · rw [← (localEquiv s).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    simp only [C.received_split, C.localCoeff_eq s hw, C.batch_frames]
    by_cases he : C.Matches s x
    · simp only [he, true_and, ite_true, Finset.mul_sum, mul_ite, mul_zero]
    · simp only [he, false_and, ite_false, Finset.sum_const_zero]
  · rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-!
# Fixed station data cells

Every potential cell has the same address at all workers. At the end
of the array, reserve the full exterior color-slice capacity, so a
worker with fewer exterior ports simply leaves more cells unused.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells

open Diagonal Classical
variable {N l n d r h : ℕ} (P : Format N l d n r h)
  (hn : 2 ≤ n) (i : Fin n) (g : Fin r)

abbrev Domain := Fin (r ^ n / r) ⊕ SlotKey.Domain n r P.count h ⊕ (Fin (4 * N / r) × Fin d)

def labels : Fin (r ^ n / r) ≃ {z : Label n r // z i = g} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← label_uniform i g, Nat.mul_div_cancel _ g.pos]
    rfl)

/-- Resolve a template address before applying the activation mask. -/
def read : Domain P → Option (Tape N l d n r h P.count)
  | .inl s => some (.inl (labels i g s).val)
  | .inr (.inl s) => some (.inr (.inl (SlotKey.expand hn i (.home g) s)))
  | .inr (.inr (j, k)) => (PinIndex.readPort P.colors i g j).map (fun t =>
      .inr (.inr (.inl ((port (Machine.tape N l l) d).symm (k, (Machine.address N l l).symm t)))))

variable (he : P.which = (Format.prescribed d h P.count P.colors).which)
  (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)

def write : P.LocalTape i g → Domain P
  | ⟨.inl z, hz⟩ => .inl ((labels i g).symm ⟨z, by rw [he] at hz; exact hz⟩)
  | ⟨.inr (.inl s), hs⟩ =>
    let k : SlotKey.Visible hn i (.home g) := ⟨SlotKey.key s, by rw [he] at hs; exact hs⟩
    .inr (.inl ((SlotKey.enumerate hn i (.home g)).symm k, s.1.1.2, s.1.2.2))
  | ⟨.inr (.inr (.inl j)), hj⟩ =>
    let p := port (Machine.tape N l l) d j
    let t : PinIndex.Selected P.colors i g := ⟨Machine.address N l l p.2, by rw [he] at hj; exact hj⟩
    .inr (.inr (PinIndex.portIndex _ hf i g t, p.1))
  | ⟨.inr (.inr (.inr j)), _⟩ => (port .unit d j).2.elim

theorem read_write (t : P.LocalTape i g) :
    read P hn i g (write P hn i g he hf t) = some t.val := by
  rcases t with ⟨z|⟨p, b⟩|j|j, ht⟩
  · simp only [read, write, Equiv.apply_symm_apply]
  · simp only [read, write, SlotKey.expand, Equiv.apply_symm_apply]
    rfl
  · simp only [read, write, PinIndex.readPort_index, Option.map_some, Equiv.symm_apply_apply, Prod.mk.eta]
  · exact (port .unit d j).2.elim

def encode : P.LocalTape i g ↪ Domain P :=
  ⟨write P hn i g he hf, fun x y h => Subtype.ext <| Option.some.inj <|
    (read_write P hn i g he hf x).symm.trans ((congrArg (read P hn i g) h).trans
      (read_write P hn i g he hf y))⟩

theorem read_hit (q : Domain P) {t} (ht : read P hn i g q = some t) :
    ∃ v, (encode P hn i g he hf v = q) ∧ v.1 = t := by
  rcases q with s | k | ⟨j, k⟩
  · obtain rfl := Option.some.inj ht
    refine ⟨⟨_, by rw [he]; exact (labels i g s).2⟩, ?_, rfl⟩
    change Sum.inl ((labels i g).symm (labels i g s)) = _
    rw [Equiv.symm_apply_apply]
  · obtain rfl := Option.some.inj ht
    refine ⟨⟨_, by rw [he]; exact (SlotKey.enumerate hn i (.home g) k.1).2⟩, ?_, rfl⟩
    change Sum.inr (Sum.inl (((SlotKey.enumerate hn i (.home g)).symm
      (SlotKey.enumerate hn i (.home g) k.1)), k.2)) = _
    rw [Equiv.symm_apply_apply]
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ht
    have hh : P.colors p i = g := by
      unfold PinIndex.readPort at hp
      split at hp
      · rw [← Option.some.inj hp]
        rename_i hj
        exact ((Fintype.equivFin (PinIndex.Selected P.colors i g)).symm ⟨j.val, hj⟩).2
      · contradiction
    have hi := PinIndex.index_readPort P.colors hf i g ⟨p, hh⟩ j hp
    let v : P.LocalTape i g := ⟨.inr (.inr (.inl
        ((port (Machine.tape N l l) d).symm (k, (Machine.address N l l).symm p)))), by
      rw [he]
      simpa only [Format.prescribed, Equiv.apply_symm_apply] using hh⟩
    have hv : write P hn i g he hf v = .inr (.inr (j, k)) := by
      simp only [v, write, Equiv.apply_symm_apply, hi]
    exact ⟨v, hv, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

/-! # Decoding template addresses into the common cell format -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells
open Classical Diagonal

variable {N l n d r h : ℕ} {P : Format N l d n r h} {M : Bank (Fin n)}

abbrev Address (P : Format N l d n r h) (M : Bank (Fin n)) :=
  ∀ i, Domain P ↪ Fin (2 ^ M.width i)

variable (hn : 2 ≤ n) (he : P.which = (Format.prescribed d h P.count P.colors).which)
  (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N) (addr : Address P M)

def index : P.Index M := fun i g => (encode P hn i g he hf).trans (addr i)

/-- Unused bank addresses have no corresponding input cell. -/
def lookup (i : Fin n) := Function.extend (addr i) some (fun _ => none)

private theorem expand (i : Fin n) (g : Fin r) (k : Fin (2 ^ M.width i))
    (f : Tape N l d n r h P.count → Bool) :
    Function.extend (index hn he hf addr i g) (fun t => f t.val) (fun _ => false) k =
      ((lookup addr i k).bind (read P hn i g)).any f := by
  by_cases hq : ∃ q, addr i q = k
  · obtain ⟨q, rfl⟩ := hq
    rw [lookup, (addr i).injective.extend_apply, Option.bind_some]
    cases hq : read P hn i g q with
    | none =>
      apply Function.extend_apply'
      rintro ⟨v, hv⟩
      have ht := (addr i).injective hv
      change write P hn i g he hf v = q at ht
      rw [← ht, read_write] at hq
      contradiction
    | some t =>
      obtain ⟨v, rfl, rfl⟩ := read_hit P hn i g he hf q hq
      exact (index hn he hf addr i g).injective.extend_apply (fun x => f x.val) (fun _ => false) v
  · rw [lookup, Function.extend_apply' _ _ _ hq, Option.bind_none]
    apply Function.extend_apply'
    exact fun ⟨v, hv⟩ => hq ⟨_, hv⟩

variable {F : Type} [Field F] [Fintype F] {A : Expansion F n h} {B : ℕ}
  (C : Controller P A hn M B)

def install : Controller P A hn M B := { C with index := index hn he hf addr }

open Controller
variable {i : Fin n} (s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i)
  (x : LocalBit s → Bool)

def probe (j : Fin B) (v : Domain P) :=
  (read P hn (PinIndex.axis s) (PinIndex.symbol s) v).any (fun t =>
    if A.owner hn N s.report.val (P.which t) = workerAt s then
      P.raw A hn B s.report (localRows s x) (Pin.input C.pad (localPins s x)) (workerAt s) j t
    else false)

theorem bank_read (hc : C.index = index hn he hf addr) (k : M.Data) :
    C.bankData s x k = if hv : k.2.1.val < B ∧ k.1 = PinIndex.axis s then
        (lookup addr k.1 k.2.2).any (probe hn C s x ⟨k.2.1.val, hv.1⟩)
      else false := by
  unfold bankData Format.fill
  have hax : Layout.axis hn s.report.val.1 (workerAt s) = PinIndex.axis s :=
    congrArg (fun i => Layout.axis hn i (workerAt s)) s.cut
  simp only [hc, hax]
  by_cases hv : k.2.1.val < B ∧ k.1 = PinIndex.axis s
  · rw [dif_pos hv, dif_pos hv]
    let f t := if A.owner hn N s.report.val (P.which t) = workerAt s then
      P.raw A hn B s.report (localRows s x) (Pin.input C.pad (localPins s x))
        (workerAt s) ⟨k.2.1.val, hv.1⟩ t else false
    refine (expand hn he hf addr k.1 (PinIndex.symbol s) k.2.2 f).trans ?_
    cases lookup addr k.1 k.2.2 with
    | none => rfl
    | some v =>
      exact congrArg (fun t => (read P hn t (PinIndex.symbol s) v).any f) hv.2
  · rw [dif_neg hv, dif_neg hv]

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

/-! # Resolving the three kinds of bank input cells -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells

open Classical Diagonal Controller
variable {F : Type} [Field F] [Fintype F] {N l d B n r h : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {P : Format N l d n r h} {M : Bank (Fin n)}
  (C : Controller P A hn M B) {i : Fin n}
  (he : P.which = (Format.prescribed d h P.count P.colors).which)
  (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i
local notation "Y" => WithGuess P A hn M B i

def owns (s : X) (z : Label n r) := decide (A.owner hn N s.report.1 z = workerAt s)

def slot (s : X) (j : Fin B) (p : SlotKey.Domain n r P.count h) : Position n r (B * P.count) h × Bool :=
  let k := SlotKey.enumerate hn (PinIndex.axis s) (.home (PinIndex.symbol s)) p.1
  SlotKey.atRow k.val (finProdFinEquiv (j, p.2.1)) p.2.2

def value (z : Y) (j : Fin B) : Domain P → Bool
  | .inl k => owns z.1 (labels (PinIndex.axis z.1) (PinIndex.symbol z.1) k).val
  | .inr (.inl v) =>
    let t := slot z.1 j v
    if owns z.1 (Expansion.endpoint t.1 t.2) then
      fullBit z.1 (z.2 ∘ gather hf z.1) (.inr t) else false
  | .inr (.inr (k, t)) => PinIndex.read hf z k.val (finProdFinEquiv (j, t)).val

private theorem pad_zero (k : slots (Machine.tape N l l)) :
    bits (Machine.tape N l l) C.pad k = false := by
  rw [Controller.pad, Machine.bits_feed]
  rcases Machine.address N l l k with s|s|s <;> simp [Controller.code]

include he in
theorem probe_value (z : Y) (j : Fin B) (v : Domain P) :
    probe hn C z.1 (z.2 ∘ gather hf z.1) j v = value hf z j v := by
  unfold probe
  rw [he]
  rcases v with k | q | ⟨k, t⟩
  · simp only [value, read, Option.any_some, Format.prescribed, Format.raw, owns]
    have ha (p : Prop) [Decidable p] : (if p then decide p else false) = decide p := by by_cases hp : p <;> simp [hp]
    exact ha _
  · simp only [value, read, Option.any_some, Format.prescribed, Format.raw, owns, decide_eq_true_eq]
    rfl
  · simp only [value, read, PinIndex.read, PinIndex.readPort]
    split
    · rename_i hk
      simp only [Option.map_some, Option.any_some, Format.prescribed, Equiv.apply_symm_apply, Format.raw]
      simp only [Pin.input, Machine.inputs, bits_bundle, Equiv.apply_symm_apply, Machine.padded]
      split_ifs with h₁ h₂
      all_goals first | rfl | simp only [Machine.bits_feed, Equiv.apply_symm_apply, PinIndex.value] | exact pad_zero C _
    · rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

/-! # Reading the fixed array of packet inputs at a selected class -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i

private abbrev Col (n r : ℕ) :=
  PacketKernel.Spot r × Fin (PacketKernel.templates n r) × Spectral.Cube n × Bool

private theorem col_card (hr : 3 ≤ r) : Fintype.card (Col n r) ≤ Fintype.card (Name n r) := by
  have h : PacketKernel.templates n r * r ^ 3 ≤ (r ^ n) ^ 2 := Nat.div_mul_le_self _ _
  rw [name_card]
  have he : Fintype.card (Col n r) = (3 * r ^ 2 * PacketKernel.templates n r) * (2 ^ n * 2) := by
    simp [Col, PacketKernel.Spot, Spectral.Cube]; ring
  rw [he]
  have hu : 3 * r ^ 2 * PacketKernel.templates n r ≤ (r ^ n) ^ 2 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hr)).trans (by
      simpa only [← pow_succ', mul_comm] using h)
  have hv := Nat.mul_le_mul_right (2 ^ n * 2) hu
  rw [mul_assoc ((r ^ n) ^ 2)]
  omega

abbrev RowSlot (P : Format N l d n r h) (B : ℕ) :=
  Fin (packetRows P B) × Bool × Spectral.Cube n × Fin h

def frameSlot (s : X) (j : PacketKernel.Spot r) (b : RowSlot P B) : Position n r (B * P.count) h × Bool :=
  (((PacketKernel.memberIndex A hn s.report.1 (chosen s j) b.1).val, b.2.2), b.2.1)

theorem packed_frame_slot [LinearOrder (Name n r)] (hw : Limits A N r (B * P.count) w)
    (hi : Fintype.card (XIn P B) ≤ 2 ^ w) (hc : 3 * r * Fintype.card (Name n r) ≤ 2 ^ w)
    (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N) (hr : 3 ≤ r)
    (idx : Name n r ↪ Coloring.B w) (a : Coloring.B w → PacketKernel.Spot r)
    (b : Coloring.B w → RowSlot P B) :
    packed (U := raw _) F (C.tapeIn (i := i)) (fun z j =>
      (fullBit z.1 (z.2 ∘ gather hf z.1) (.inr (frameSlot z.1 (a j) (b j)))).toNat) 165 := by
  let col (j) : Col n r := (a j, (b j).1.divNat, (b j).2.2.1, (b j).2.1)
  let k (u : Fin (3 * r)) (c : Col n r) : Name n r :=
    .inr (.inl ((PacketKernel.templateIndex hn i (PacketKernel.candidate ((Worker.index r).symm u) c.1) c.2.1).val, c.2.2))
  have hI : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w := by rw [Fintype.card_sum] at hi; omega
  have hb := C.workerTable (i := i) hw hI col ((Nat.mul_le_mul_left _ (col_card hr)).trans hc)
    (fun u c => (idx (k u c)).val)
  let slot (s : X) (j : Coloring.B w) := frameSlot s (a j) (b j)
  have he (s : X) (j) : key P B (.inr (.inl (slot s j))) = k s.site (col j) := by
    let name (v : Fin n) : Name n r := .inr (.inl
      ((PacketKernel.templateIndex hn v (chosen s (a j)) (b j).1.divNat).val, (b j).2.2.1, (b j).2.1))
    exact congrArg name s.cut
  have hk : packed (U := raw _) F C.input (fun s j => (idx (key P B (.inr (.inl (slot s j))))).val) 37 := by
    simpa only [he] using hb
  exact C.packed_slot hw hi hc hf slot idx hk
    (fun j => (b j).2.2.2.val + h * (b j).1.modNat.val) (fun _ _ => rfl)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-! # Wiring the entire batch of packet-class kernels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller
open Classical Diagonal OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B w : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) {i : Fin n}

theorem packed_frames [LinearOrder (Name n r)] [NeZero (N / 4)]
    (hw : Limits A N r (B * P.count) w) (hi : Fintype.card (XIn P B) ≤ 2 ^ w)
    (hc : 3 * r * Fintype.card (Name n r) ≤ 2 ^ w) (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)
    (hr : 3 ≤ r) (hn' : 9 * Fintype.card (A.CountBit r (B * P.count)) ≤ 2 ^ w)
    (ht : 2 ^ PacketKernel.height A (packetRows P B) < 2 ^ w) (idx : Coloring.B w → FrameSlot P A B) :
    packed (U := raw _) F (C.tapeIn (i := i)) (fun z j =>
      (C.numberInOrder.frames z.1 (z.2 ∘ gather hf z.1) (idx j)).toNat) 400 := by
  have hI : Fintype.card (Machine.Ports N l l) ≤ 2 ^ w := by rw [Fintype.card_sum] at hi; omega
  obtain ⟨e⟩ : Nonempty (Name n r ↪ Coloring.B w) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact (Nat.le_mul_of_pos_left _ (by omega)).trans hc)
  have hpos : 1 ≤ w := by have := hw.large; omega
  let a := fun j => (idx j).1
  let b := fun j => (idx j).2
  let f (z : WithGuess P A hn M B i) (u : PacketKernel.Spot r)
      (v : PacketKernel.Frame A (packetRows P B) (countWidth P B)) :=
    (C.numberInOrder.frames z.1 (z.2 ∘ gather hf z.1) (u, v)).toNat
  apply packed.casesOn (c := 386) hpos f a b
  · intro j
    exact (C.lift hi (C.packed_enabled hw hI e a)).mono (by decide)
  intro j
  apply packed.casesOn (c := 372) hpos (fun z u v => f z u (.inr v)) a j
  · intro j
    exact (C.lift hi (C.packed_mode hw hI e a j)).mono (by decide)
  intro j
  apply packed.casesOn (c := 358) hpos (fun z u v => f z u (.inr (.inr v))) a j
  · intro j
    exact (C.packed_frame_slot hw hi hc hf hr e a j).mono (by decide)
  intro j
  apply packed.casesOn (c := 344) hpos (fun z u v => f z u (.inr (.inr (.inr v)))) a j
  · intro j
    exact (C.lift hi (C.packed_counts_frame hw hI a hn' j)).mono (by decide)
  · intro j
    exact (C.lift hi (C.packed_frame_stream hw hI ht e a j)).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

section
/-! # Space for padded template addresses -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells
open Diagonal

variable {N l n d r h : ℕ} (P : Format N l d n r h)

theorem domain_size {C : ℕ} (hl : r ^ n ≤ C * N * d) (hc : 1 ≤ C)
    (hp : Fintype.card (Position n r P.count h) ≤ 13 * C * N * d) :
    Fintype.card (Domain P) * r ≤ 100 * C * N * d := by
  have h₁ : (r ^ n / r) * r ≤ C * N * d := (Nat.div_mul_le_self ..).trans hl
  have h₂ : (SlotKey.count n r) * (P.count * h) * r ≤ 2 * (13 * C * N * d) := by
    calc
      _ = (SlotKey.count n r * r) * (P.count * h) := by ring
      _ ≤ Fintype.card (SlotKey n r) * (P.count * h) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ = 2 * Fintype.card (Position n r P.count h) := by
        simp only [SlotKey, Position, Packet, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  have h₃ : (4 * N / r) * d * r ≤ 4 * (C * N * d) := by
    calc
      _ = ((4 * N / r) * r) * d := by ring
      _ ≤ 4 * N * d := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ ≤ 4 * (C * N * d) := by
        rw [mul_assoc, mul_assoc C]
        exact Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ hc)
  simp only [Domain, SlotKey.Domain, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith only [h₁, h₂, h₃, Nat.zero_le (C * N * d)]

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

section
/-! # Bounds shared by the worker circuits -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Diagonal Controller
variable {F : Type} [Field F] [Fintype F] {N l d n r h : ℕ}

/-- The workspace has `2^W` lanes, each containing a `W`-bit register. -/
structure Window (P : Format N l d n r h) (A : Expansion F n h)
    (M : Bank (Fin n)) (B C Q w W : ℕ) : Prop where
  small : W ≤ 2 * w
  cost : 2 ^ W ≤ N * w ^ (Q + 10)
  limits : Limits A N r (B * P.count) W
  three : 3 ≤ r
  big : 100 * N ≤ 2 ^ W
  names : 3 * r * Fintype.card (Name n r) ≤ 2 ^ W
  counts : 9 * Fintype.card (A.CountBit r (B * P.count)) ≤ 2 ^ W
  stream : 2 ^ PacketKernel.height A (packetRows P B) < 2 ^ W
  frames : Fintype.card (FrameSlot P A B) ≤ 2 ^ W
  guess : Fintype.card (XIn P B) ≤ 2 ^ W
  data : Fintype.card M.Data ≤ 2 ^ W
  bits : Fintype.card (M.Bits F) ≤ 2 ^ W
  axes : 3 * r * n ≤ 2 ^ W
  rate : PacketKernel.rate A + PacketKernel.batchRate A ≤ W
  positions : Fintype.card (Position n r P.count h) ≤ 13 * C * N * d

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # Testing activation and fetching a slot in the worker template -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells
open Diagonal Controller Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector

variable {F : Type} [Field F] [Fintype F] {N l n d r h B c Q w W : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)] {i : Fin n}
  (H : Window P A M B c Q w W) (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i
local notation "Y" => WithGuess P A hn M B i

omit [LinearOrder (Name n r)] in
theorem input_le (H : Window P A M B c Q w W) :
    Fintype.card (Machine.Ports N l l) ≤ 2 ^ W := by
  have hx := H.guess
  rw [Fintype.card_sum] at hx
  omega

omit [LinearOrder (Name n r)] in
theorem name_le (H : Window P A M B c Q w W) : Nonempty (Name n r ↪ Coloring.B W) :=
  Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    exact (Nat.le_mul_of_pos_left _ (by have := H.three; omega)).trans H.names)

include H in
private theorem packed_owns {J : Type} [Fintype J] (hJ : Fintype.card J ≤ Fintype.card (Name n r))
    (j : Coloring.B W → J) (z : Worker r → J → Label n r) :
    packed (U := raw _) F (C.tapeIn (i := i))
      (fun s p => (owns s.1 (z (workerAt s.1) (j p))).toNat) 131 := by
  obtain ⟨idx⟩ := name_le H
  let key (s : X) (p : Coloring.B W) : Name n r := .inl (.inr (z (workerAt s) (j p)))
  have hk : packed (U := raw _) F (C.input (i := i)) (fun s p => (idx (key s p)).val) 37 :=
    C.workerTable H.limits (input_le H) j ((Nat.mul_le_mul_left _ hJ).trans H.names)
      (fun u t => (idx (.inl (.inr (z ((Worker.index r).symm u) t)))).val)
  have hh := C.packed_pair H.limits (input_le H) key idx hk (fun u x _ => (decide (x = u)).toNat)
  simp only [key, request, descriptor, ← Equiv.eq_symm_apply] at hh
  exact C.lift H.guess hh

include H in
theorem packed_label (j : Coloring.B W → Fin B) (g : Coloring.B W → Fin (r ^ n / r)) :
    packed (U := raw _) F (C.tapeIn (i := i)) (fun z p => (value hf z (j p) (.inl (g p))).toNat) 131 := by
  have hs : Fintype.card (Fin (r ^ n / r)) ≤ Fintype.card (Name n r) := by
    rw [Fintype.card_fin, name_card]
    have := Nat.div_le_self (r ^ n) r
    omega
  exact packed_owns C H hs g (fun u t => (labels (Layout.axis hn i u) (Layout.symbol u) t).val)

include H in
theorem packed_position (j : Coloring.B W → Fin B)
    (g : Coloring.B W → SlotKey.Domain n r P.count h) :
    packed (U := raw _) F (C.tapeIn (i := i))
      (fun z p => (value hf z (j p) (.inr (.inl (g p)))).toNat) 180 := by
  have hs : Fintype.card (Fin (SlotKey.count n r)) ≤ Fintype.card (Name n r) := by
    rw [Fintype.card_fin]
    refine (Nat.div_le_self _ _).trans ?_
    exact Fintype.card_le_of_injective (fun k : SlotKey n r => (Sum.inr (.inl k) : Name n r))
      (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
  let arg (s : X) (p : Coloring.B W) := slot s (j p) (g p)
  let num (u : Worker r) (q : Fin (SlotKey.count n r)) :=
    (SlotKey.enumerate hn (Layout.axis hn i u) (.home (Layout.symbol u)) q).val
  let lab (u : Worker r) (q : Fin (SlotKey.count n r)) := (num u q).label
  let active (s : Y) p := owns s.1 (lab (workerAt s.1) (g p).1)
  have ha : packed (U := raw _) F C.tapeIn (fun s p => (active s p).toNat) 131 :=
    packed_owns C H hs (fun p => (g p).1) lab
  obtain ⟨idx⟩ := name_le H
  have hk : packed (U := raw _) F C.input (fun s p => (idx (key P B (.inr (.inl (arg s p))))).val) 37 :=
    C.workerTable H.limits (input_le H) (fun p => (g p).1)
      ((Nat.mul_le_mul_left _ hs).trans H.names)
      (fun u t => (idx (.inr (.inl (num ((Worker.index r).symm u) t)))).val)
  let off p := (g p).2.2.val + h * (finProdFinEquiv (j p, (g p).2.1)).val
  have hd := C.packed_slot H.limits H.guess H.names hf arg idx hk off (fun _ _ => rfl)
  have hb := packed.const (U := raw _) F (C.tapeIn (i := i)) (fun _ : Coloring.B W => 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact H.guess)
  have h1 : 1 < 2 ^ W := Nat.one_lt_pow (by have := H.limits.large; omega) (by decide)
  have ht := hb.select ha hd hb (fun _ _ => pow_pos (by decide) _)
    (fun s p => by cases active s p <;> simp [h1])
  convert ht.mono (n := 180) (by decide) using 1
  funext z p
  change (if active z p then fullBit z.1 (z.2 ∘ gather hf z.1) (.inr (arg z.1 p)) else false).toNat = _
  cases active z p <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

/-! # Computing every input bit of the station bank -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Cells
open Diagonal Controller Classical OAI.LinearAlgebra.MatrixExponent.Processor.Vector

variable {F : Type} [Field F] [Fintype F] {N l n d r h B c Q w W : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)] [NeZero r]
  {i : Fin n} (H : Window P A M B c Q w W) (he : P.which = (Format.prescribed d h P.count P.colors).which)
  (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N)

local notation "Y" => WithGuess P A hn M B i

include H in
private theorem packed_value (j : Coloring.B W → Fin B) (t : Coloring.B W → Domain P) :
    packed (U := raw _) F (C.tapeIn (i := i)) (fun z p => (value hf z (j p) (t p)).toNat) 540 := by
  have hw : 1 ≤ W := by have := H.limits.large; omega
  apply packed.casesOn (c := 526) hw (fun (z : Y) j t => (value hf z j t).toNat) j t
  · exact fun g => (packed_label C H hf j g).mono (by decide)
  · intro g
    apply packed.casesOn (c := 512) hw (fun (z : Y) j t => (value hf z j (.inr t)).toNat) j g
    · exact fun t => (packed_position C H hf j t).mono (by decide)
    · intro t
      obtain ⟨idx⟩ := name_le H
      exact PinIndex.packed_read C H.limits (input_le H) H.big H.guess idx hf
        (fun p => (t p).1.val) (fun p => (finProdFinEquiv (j p, (t p).2)).val)

private def findCell (addr : Address P M) (k : M.Data) : Unit ⊕ (Fin B × Domain P) :=
  if hj : k.2.1.val < B then
    match lookup addr k.1 k.2.2 with
    | some p => .inr (⟨k.2.1.val, hj⟩, p)
    | none => .inl ()
  else .inl ()

private def found (z : Y) : Unit ⊕ (Fin B × Domain P) → Bool
  | .inl _ => false
  | .inr t => value hf z t.1 t.2

variable (addr : Address P M) (hidx : C.index = index hn he hf addr)

omit [LinearOrder (Name n r)] [NeZero r] in
include hidx in
private theorem active_cell (z : Y) (k : M.Data) :
    C.bankData z.1 (z.2 ∘ gather hf z.1) k =
      if k.1 = PinIndex.axis z.1 then found hf z (findCell addr k) else false := by
  rw [bank_read hn he hf addr C _ _ hidx]
  by_cases haxis : k.1 = PinIndex.axis z.1
  · rw [if_pos haxis]
    unfold findCell
    by_cases hj : k.2.1.val < B
    · rw [dif_pos ⟨hj, haxis⟩, dif_pos hj]
      cases lookup addr k.1 k.2.2
      · rfl
      · exact probe_value C he hf _ _ _
    · rw [dif_neg (fun h => hj h.1), dif_neg hj]; rfl
  · rw [dif_neg (fun h => haxis h.2), if_neg haxis]

include H hidx in
theorem packed_bank (k : Coloring.B W → M.Data) :
    packed (U := raw _) F (C.tapeIn (i := i)) (fun z j =>
      (C.bankData z.1 (z.2 ∘ gather hf z.1) (k j)).toNat) 570 := by
  have hw : 1 ≤ W := by have := H.limits.large; omega
  have z0 := packed.const (U := raw _) F (C.tapeIn (i := i)) (fun _ : Coloring.B W => 0)
    (m := 0) (by rw [pow_zero, mul_one]; exact H.guess)
  have ht : packed (U := raw _) F (C.tapeIn (i := i))
      (fun z j => (found hf z (findCell addr (k j))).toNat) 554 := by
    apply packed.casesOn (c := 540) hw (fun (z : Y) (_ : Unit) t => (found hf z t).toNat)
      (fun _ => ()) (fun j => findCell addr (k j))
    · exact fun _ => z0.mono (by decide)
    · exact fun t => packed_value C H hf (fun j => (t j).1) (fun j => (t j).2)
  let m (z : Y) j := if (k j).1 = PinIndex.axis z.1 then 1 else 0
  have hm : packed (U := raw _) F (C.tapeIn (i := i)) m 39 :=
    C.lift H.guess (C.workerTable H.limits (input_le H) (fun j => (k j).1)
      (by rw [Fintype.card_fin]; exact H.axes)
      (fun u j => if j = Layout.axis hn i ((Worker.index r).symm u) then 1 else 0))
  have h1 : 1 < 2 ^ W := Nat.one_lt_pow (by omega) (by decide)
  have hg := z0.select hm ht z0
    (fun _ _ => pow_pos (by decide) _) (fun _ _ => by unfold m; split <;> omega)
  convert hg.mono (n := 570) (by decide) using 1
  funext z j
  rw [active_cell C he hf addr hidx]
  by_cases hv : (k j).1 = PinIndex.axis z.1 <;> simp [m, hv]

end OAI.LinearAlgebra.MatrixExponent.Processor.Cells
end

section
/-! # Cost of the packet contribution at a processor -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Diagonal Controller Install
variable {F : Type} [Field F] [Fintype F] {N l n d r h B K Q w W : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h} {hn : 2 ≤ n}

private theorem rows_fit : packetRows P B < 2 ^ countWidth P B := by
  apply lt_of_lt_of_le _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  apply Nat.lt_succ_of_le
  calc
    _ ≤ (r ^ n) ^ 2 * (B * P.count) := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    _ = _ := by simp [Packet, Template, Label, pow_two]

private theorem Window.batch (H : Window P A M B K Q w W) (i : Fin n) :
    Weight F (PacketKernel.batch (p := packetRows P B) (w := countWidth P B) (r := r) A i)
      (2 ^ W * (100 + W) ^ 7) := by
  let p := packetRows P B
  have hb : countWidth P B ≤ W * 8 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact H.limits.packets
  have hn : 1 + p ≤ 2 ^ PacketKernel.height A p := by
    rw [add_comm]
    exact (Nat.le_mul_of_pos_right _ (by unfold PacketKernel.rowSize; omega)).trans
      (PacketKernel.height_bounds A p).1
  have hframe : 1 + p ≤ Fintype.card (PacketKernel.Frame A p (countWidth P B)) := by
    apply hn.trans
    simp only [PacketKernel.Frame, PacketKernel.Given, Fintype.card_sum, PackCode.Index,
      Fintype.card_fin]
    omega
  have hdim : r ^ 2 * (1 + p) ≤ 2 ^ W := by
    refine le_trans ?_ H.frames
    rw [Fintype.card_prod, PacketKernel.card_spot]
    exact Nat.mul_le_mul (by omega) hframe
  have hr : PacketKernel.batchRate A ≤ 100 + W := by have := H.rate; omega
  have hw : 1 + countWidth P B ≤ (100 + W) ^ 2 := by nlinarith
  refine (PacketKernel.batch_net A i (rows_fit (P := P) (B := B))).mono ?_
  calc
    _ = (r ^ 2 * (1 + p)) * PacketKernel.batchRate A * (1 + countWidth P B) ^ 3 := by unfold p; ring
    _ ≤ 2 ^ W * (100 + W) * ((100 + W) ^ 2) ^ 3 := by gcongr
    _ = _ := by ring

private theorem frame_budget {a b c W : ℕ} (h : b ≤ a) (hc : a < c) :
    2 ^ W * (100 + W) ^ a + 2 ^ W * (100 + W) ^ b ≤ 2 ^ W * (100 + W) ^ c := by
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (100 + W) ^ a * 2 := by rw [mul_two]; gcongr; omega
    _ ≤ (100 + W) ^ (a + 1) := by rw [pow_succ]; gcongr; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hc

namespace Controller
open OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable (C : Controller P A hn M B) [LinearOrder (Name n r)] [NeZero (N / 4)]

theorem frame_cost (H : Window P A M B K Q w W) (hf : ∀ z, multiplicity P.colors z * r ^ n ≤ 4 * N)
    (i : Fin n) :
    ∃ f, Weight F f (2 ^ W * (100 + W) ^ 403) ∧ ∀ z : WithGuess P A hn M B i,
      f (C.tapeIn z) = PacketKernel.batch A i (C.numberInOrder.frames z.1 (z.2 ∘ gather hf z.1)) := by
  have hW : 1 ≤ W := by have := H.limits.large; omega
  obtain ⟨f, hnet, he⟩ := packed.output hW H.guess H.frames
    (fun z : WithGuess P A hn M B i => C.numberInOrder.frames z.1 (z.2 ∘ gather hf z.1))
    (C.packed_frames H.limits H.guess H.names hf H.three H.counts H.stream)
  refine ⟨_, (hnet.weight (H.batch i)).mono ?_, fun z => congrArg (PacketKernel.batch A i) (he z)⟩
  exact frame_budget (by decide) (by decide)

end Controller
end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # An exact scalar network for the programmed station bank -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Diagonal Classical Install OAI.LinearAlgebra.MatrixExponent.Processor.Vector
variable {F : Type} [Field F] [Fintype F] {N l n d r h B c Q w W : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)] [NeZero r]

private theorem bank_bound {D X Y Z p : ℕ} (hx : X ≤ 2 ^ D) (hy : Y ≤ 2 ^ D)
    (hb : Z ≤ 2 ^ D * (100 + D) ^ Q) (hp : p < 650) :
    5 * X + 2 ^ D * (100 + D) ^ p + (X + 2 * Y + Y) + Z ≤ 2 ^ D * (100 + D) ^ (Q + 650) := by
  let K := 2 ^ D * (100 + D) ^ (Q + 649)
  have ht (j : ℕ) (hj : j ≤ Q + 649) : 2 ^ D * (100 + D) ^ j ≤ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)
  have h₁ : 2 ^ D ≤ K := by simpa only [pow_zero, mul_one] using ht 0 (by omega)
  have h₂ := ht p (by omega)
  have h₃ := ht Q (by omega)
  calc
    _ ≤ K * 11 := by omega
    _ ≤ K * (100 + D) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold K; rw [mul_assoc, ←pow_succ]

theorem bank_net (H : Window P A M B c Q w W)
    (he : P.which = (Format.prescribed d h P.count P.colors).which)
    (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N)
    (addr : Cells.Address P M) (hidx : C.index = Cells.index hn he hf addr)
    (hM : M.budget F ≤ 2 ^ W * (100 + W) ^ Q) (i : Fin n) :
    ∃ g, Weight F g (2 ^ W * (100 + W) ^ (Q + 650)) ∧ ∀ z : WithGuess P A hn M B i,
      g (C.tapeIn z) = M.result F (Sum.elim (C.bankData z.1 (z.2 ∘ gather hf z.1)) z.1.script) := by
  let f (z : WithGuess P A hn M B i) := C.bankData z.1 (z.2 ∘ gather hf z.1)
  obtain ⟨g, hg, heq⟩ := packed.output (by have := H.limits.large; omega) H.guess H.data f
    (Cells.packed_bank C H he hf addr hidx)
  let p (j : M.Bits F) : XIn P B := .inl (.inl (M.literalPort F l r C.literal (.inr (.inr j))))
  have hv := (hg.pair ((BNet.id F _).pull p)).weight (M.net F)
  refine ⟨_, hv.mono (bank_bound H.guess H.bits hM (by decide)), fun z => ?_⟩
  have hs : C.tapeIn z ∘ p = z.1.script := by
    funext j
    exact M.literalCode_script F l r C.literal _ j
  change M.result F (Sum.elim (g (C.tapeIn z)) (C.tapeIn z ∘ p)) = _
  rw [hs, heq]

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end

/-!
# Assembling one fixed-cut worker

The sum over the fixed tape of guesses is exact. The private check
forces inactive cells to zero and enforces the delivered bits. The
public relay check needs only the processor inputs.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor.Controller

open Classical Diagonal Install Finset
variable {F : Type} [Field F] [Fintype F] {N l n d r h B K Q w W : ℕ}
  {P : Format N l d n r h} {M : Bank (Fin n)} {A : Expansion F n h}
  {hn : 2 ≤ n} (C : Controller P A hn M B) [LinearOrder (Name n r)] [NeZero (N / 4)] [NeZero (3 * r)]
  (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N) {i : Fin n}

local notation "X" => Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i
local notation "Y" => WithGuess P A hn M B i

def checked (W : ℕ) (z : Y) : F :=
  if C.pass z.1 W z.2 then
    Pin.mask F (workerAt z.1) (C.code (some (z.1.site, z.1.script))) (localPins z.1 (z.2 ∘ gather hf z.1))
  else 0

def bankValue (z : Y) : F :=
  M.result F (Sum.elim (C.bankData z.1 (z.2 ∘ gather hf z.1)) z.1.script)

private def packetValue (z : Y) : F :=
  PacketKernel.batch A i (C.numberInOrder.frames z.1 (z.2 ∘ gather hf z.1))

omit [NeZero (3 * r)] in
private theorem expanded (hw : N ≤ 2 ^ W)
    (hP : P.which = (Format.prescribed d h P.count P.colors).which) (s : X) :
    (if C.relay s then 1 else 0) * (∑ x : Guess P B → Bool,
      C.checked hf W (s, x) * (C.bankValue hf (s, x) * C.packetValue hf (s, x))) =
      C.numberInOrder.site s.site s.script s.report s.physical := by
  rw [C.numberInOrder.site_eq s hP]
  have he : C.numberInOrder.relay s ↔ C.relay s := Iff.rfl
  simp only [he, ite_mul, one_mul, zero_mul]
  apply if_congr Iff.rfl _ rfl
  rw [← C.sum_pass hf s hw]
  apply sum_congr rfl
  intro x _
  simp only [checked, ite_mul, zero_mul]
  rfl

private theorem combined_budget {x y z a b c t e : ℕ} (hx : x ≤ 2 ^ W) (hy : y ≤ 2 ^ W)
    (hz : z ≤ 2 ^ W) (ha : a ≤ t) (hb : b ≤ t) (hc : c ≤ t) (he : t < e) :
    5 * x + (2 ^ W * (100 + W) ^ a + 16) +
      (5 * y + 2 ^ W * (100 + W) ^ b + (5 * y + 2 ^ W * (100 + W) ^ t + 2 ^ W * (100 + W) ^ c) + z) ≤
      2 ^ W * (100 + W) ^ e := by
  let m := 2 ^ W * (100 + W) ^ t
  have hm : 0 < m := by unfold m; positivity
  have hh : 2 ^ W ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
  have h (j : ℕ) (hj : j ≤ t) : 2 ^ W * (100 + W) ^ j ≤ m :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)
  have := h _ ha
  have := h _ hb
  have := h _ hc
  calc
    _ ≤ m * 100 := by omega
    _ ≤ m * (100 + W) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ W * (100 + W) ^ (t + 1) := by rw [pow_succ, ← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)

/-- One scalar circuit suffices for every worker, script and feasible
report at the prescribed cut. -/
theorem handles [NeZero r] (H : Window P A M B K Q w W)
    (he : P.which = (Format.prescribed d h P.count P.colors).which)
    (hf : ∀ z, Diagonal.multiplicity P.colors z * r ^ n ≤ 4 * N)
    (addr : Cells.Address P M) (hidx : C.index = Cells.index hn he hf addr)
    (hM : M.budget F ≤ 2 ^ W * (100 + W) ^ Q) (i : Fin n) :
    ∃ g, Weight F g (2 ^ W * (100 + W) ^ (Q + 660)) ∧ C.numberInOrder.Handles i g := by
  have hi := H.guess
  rw [Fintype.card_sum] at hi
  have hi' : Fintype.card (Machine.Ports N l l) ≤ 2 ^ W := by omega
  have hu : Fintype.card (Guess P B) ≤ 2 ^ W := by omega
  obtain ⟨idx⟩ : Nonempty (Name n r ↪ Coloring.B W) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact (Nat.le_mul_of_pos_left _ (by have := H.three; omega)).trans H.names)
  obtain ⟨g, hg, hg'⟩ := C.relay_net H.limits hi' i
  obtain ⟨a, ha, ha'⟩ := C.private_net (i := i) H.limits hi' H.big H.guess H.names idx hf
  obtain ⟨b, hb, hb'⟩ := C.bank_net H he hf addr hidx hM i
  obtain ⟨c, hc, hc'⟩ := C.frame_cost H hf i
  have hpublic := hg.weight (Weight.dense F Unit (fun x => if x () then 1 else 0))
  have htotal := hpublic.mul (ha.mul (hb.mul hc)).sum_right
  refine ⟨_, htotal.mono ?_, ?_⟩
  · rw [Fintype.card_unit]
    exact combined_budget hi' H.guess hu (by omega) (by omega) (by omega) (by omega)
  · intro j script R y hcut hfeas
    let s : Invocation (P := P) (A := A) (hn := hn) (M := M) (B := B) i :=
      ⟨j, script, R, y, hcut, hfeas⟩
    change (if g (C.input s) () then 1 else 0) *
      (∑ x : Guess P B → Bool, a (C.tapeIn (s, x)) * (b (C.tapeIn (s, x)) * c (C.tapeIn (s, x)))) =
        C.numberInOrder.site s.site s.script s.report s.physical
    simp only [hg', decide_eq_true_eq, ha', hb', hc']
    exact C.expanded hf H.limits.bits he s

end OAI.LinearAlgebra.MatrixExponent.Processor.Controller
end


