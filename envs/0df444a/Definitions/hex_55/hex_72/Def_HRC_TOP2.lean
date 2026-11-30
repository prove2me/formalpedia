-- Prove2me | Definitions.hex_55.hex_72.Def_HRC_TOP2
-- name    : HRC_TOP2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:59:31.23266+00:00
-- url     : https://prove2.me/theorems/557276c1-14e6-5ee5-9a7f-49493d68c71a
-- title:
--   Hypergraph recovery library, part TOP2 (TOP)
-- statement:
--   Part `HRC_TOP2` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.TOP.Defs`: TOP / Defs — amplified state layout and the four machine functions
--
--   - `Solutions.TOP.Guard`: TOP / Guard — from intrinsic-size certificates to linear-space (`LS`) functions
--
--   - `Solutions.TOP.State`: TOP / State — functional correctness of init, sub, upd (on well-formed inputs) and of the decoder
--
--   - `Solutions.TOP.Upd`: TOP / Upd — the guarded update functions on well-formed prefixes
--
--   - `Solutions.TOP.Size`: TOP / Size — lengths of states and machine inputs, and polylog-linear bound classes
--
--   - `Solutions.TOP.Certs`: TOP / Certs — the machine certificates (hypotheses for IMPL) and the bridge to TM2 budgets
--
--   - `Solutions.TOP.Prob`: TOP / Prob — majority amplification
--
--   - `Solutions.TOP.Main`: TOP / Main — `theorem_1_1` from a core sketch and the machine certificates
--
--   It builds on the parts `HRC_AGM1`, `HRC_CORE1`, `HRC_LS4`, `HRC_TOP1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_68.hex_f5.Def_HypRecov_IsCorrect
import Definitions.hex_2f.hex_78.Def_HypRecov_encInit
import Definitions.hex_d6.hex_09.Def_HypRecov_encOut
import Definitions.hex_f5.hex_e2.Def_HypRecov_qid
import Definitions.hex_30.hex_bd.Def_HRC_AGM1
import Definitions.hex_3d.hex_26.Def_HRC_CORE1
import Definitions.hex_b0.hex_a7.Def_HRC_LS4
import Definitions.hex_0b.hex_0c.Def_HRC_TOP1

section
namespace HypRecov.TOP
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList frames encFramed)
structure CoreSk where
  N : ℕ → ℕ → ℕ → ℕ
  md : ℕ → ℕ → ℕ → List Bool → List ℕ
  g : ℕ → ℕ → ℕ → List Bool → ℕ → List ℕ → ℕ
  dec : ℕ → ℕ → ℕ → List Bool → List ℕ → List Bool
def nCopies (m : ℕ) : ℕ := 2 * Nat.clog 2 m + 8
def blk (B t : ℕ) (l : List Bool) : List Bool := (l.drop (t * B)).take B
def padW (q v : ℕ) : List Bool := v.bits ++ List.replicate (Nat.size q - v.bits.length) false
abbrev Copy := List Bool × List (List Bool)
def encCopy : Copy ↪ List Bool :=
  encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encBits)
def encSt : List Copy × List Bool ↪ List Bool :=
  encPair (encList encCopy) Turing.MultiTapeTM.encBits
noncomputable def coreVals (Co : CoreSk) (n r k : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) :
    List ℕ :=
  CORE.valsOf (qid r k) (Co.md n r k ρ) (Co.g n r k ρ) y
def mkCopy (Co : CoreSk) (n r k : ℕ) (ρ : List Bool) (vals : List ℕ) : Copy :=
  (ρ, List.zipWith padW (Co.md n r k ρ) vals)
def mkCopies (Co : CoreSk) (n r k m : ℕ) (bits : List Bool) (vals : List Bool → List ℕ) :
    List Copy :=
  (List.range (nCopies m)).map fun t => mkCopy Co n r k (blk (Co.N n r k) t bits) (vals (blk (Co.N n r k) t bits))
def phiP (C c n r k m : ℕ) : ℕ := C * ((n + 1) * (r + 1) * (k + 1)) * (encParams n r k m).length ^ c
noncomputable def skB (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool) (y : Finset (Fin n) → ℤ) :
    List Bool :=
  encSt (mkCopies Co n r k m bits (fun ρ => coreVals Co n r k ρ y),
    List.replicate (phiP C c n r k m) false)
def encCoinsF (l : List ℕ) : List Bool := l.flatMap (fun x => true :: frame x.bits) ++ [false]
theorem encCoinsF_inj_aux : ∀ (l l' : List ℕ) (u u' : List Bool),
    encCoinsF l ++ u = encCoinsF l' ++ u' → l = l' ∧ u = u'
  | [], [], u, u', h => ⟨rfl, by simpa [encCoinsF] using h⟩
  | [], x :: l', u, u', h => by simp [encCoinsF] at h
  | x :: l, [], u, u', h => by simp [encCoinsF] at h
  | x :: l, x' :: l', u, u', h => by
    simp only [encCoinsF, List.flatMap_cons, List.cons_append, List.append_assoc,
      List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := Turing.MultiTapeTM.frame_append_inj h
    have h3 := encCoinsF_inj_aux l l' u u' (by simpa [encCoinsF, List.append_assoc] using h2)
    refine ⟨?_, h3.2⟩
    rw [h3.1, Turing.MultiTapeTM.encNat.injective h1]
def encCoins : List ℕ ↪ List Bool :=
  ⟨encCoinsF, fun l l' h => (encCoinsF_inj_aux l l' [] [] (by simpa using h)).1⟩
def encInitT : ℕ × ℕ × ℕ × ℕ × List ℕ ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat encCoins)))
def encDecT : ℕ × ℕ × ℕ × ℕ × (List Copy × List Bool) ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encFramed encSt))))
def encSubT : ℕ × ℕ × ℕ × ℕ × (List Copy × List Bool) × (List Copy × List Bool) ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat
    (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat
      (encPair encSt (encFramed encSt)))))
def parT {α : Type} (a : ℕ × ℕ × ℕ × ℕ × α) : ℕ × ℕ × ℕ × ℕ := (a.1, a.2.1, a.2.2.1, a.2.2.2.1)
def phiT {α : Type} (C c : ℕ) (a : ℕ × ℕ × ℕ × ℕ × α) : ℕ :=
  phiP C c a.1 a.2.1 a.2.2.1 a.2.2.2.1
def initT (Co : CoreSk) (C c : ℕ) (a : ℕ × ℕ × ℕ × ℕ × List ℕ) : List Copy × List Bool :=
  (mkCopies Co a.1 a.2.1 a.2.2.1 a.2.2.2.1 (a.2.2.2.2.map fun x => decide (x = 1))
      (fun ρ => List.replicate (Co.md a.1 a.2.1 a.2.2.1 ρ).length 0),
    List.replicate (phiP C c a.1 a.2.1 a.2.2.1 a.2.2.2.1) false)
def subCopy (Co : CoreSk) (n r k : ℕ) (x x' : Copy) : Copy :=
  (x.1, (List.range x.2.length).map fun i =>
    padW ((Co.md n r k x.1).getD i 1)
      ((ofBits (x.2.getD i []) + ((Co.md n r k x.1).getD i 1 - ofBits (x'.2.getD i []))) %
        (Co.md n r k x.1).getD i 1))
def subT (Co : CoreSk) (a : ℕ × ℕ × ℕ × ℕ × (List Copy × List Bool) × (List Copy × List Bool)) :
    List Copy × List Bool :=
  (List.zipWith (subCopy Co a.1 a.2.1 a.2.2.1) a.2.2.2.2.1.1 a.2.2.2.2.2.1, a.2.2.2.2.1.2)
def maj (l : List (List Bool)) : List Bool :=
  (l.find? fun x => decide (l.length < 2 * l.count x)).getD []
def decT (Co : CoreSk) (a : ℕ × ℕ × ℕ × ℕ × (List Copy × List Bool)) : List Bool :=
  maj (a.2.2.2.2.1.map fun x => Co.dec a.1 a.2.1 a.2.2.1 x.1 (x.2.map ofBits))
def setElemsF : ℕ → List Bool → List ℕ
  | 0, _ => []
  | f + 1, true :: w => ofBits (unframe w) :: setElemsF f (dropFrame w)
  | _ + 1, _ => []
def parseCopy (w : List Bool) : Copy := (unframe w, frames (dropFrame w))
def parseSt (s : List Bool) : List Copy × List Bool :=
  ((frames (unframe s)).map parseCopy, dropFrame s)
def updMods (Co : CoreSk) (pre : List Bool) : List ℕ :=
  (parseSt (LS.field 4 pre)).1.flatMap fun x =>
    (Co.md (LS.natField 0 pre) (LS.natField 1 pre) (LS.natField 2 pre) x.1).take x.2.length
def updCopy (Co : CoreSk) (n r k : ℕ) (A : List ℕ) (x : Copy) (rs : List ℕ) : Copy :=
  (x.1, (List.range x.2.length).map fun i =>
    padW ((Co.md n r k x.1).getD i 1)
      ((ofBits (x.2.getD i []) + rs.getD i 0 * Co.g n r k x.1 i A) % (Co.md n r k x.1).getD i 1))
def updCopies (Co : CoreSk) (n r k : ℕ) (A : List ℕ) : List Copy → List ℕ → List Copy
  | [], _ => []
  | x :: xs, rs =>
    updCopy Co n r k A x (rs.take ((Co.md n r k x.1).take x.2.length).length) ::
      updCopies Co n r k A xs (rs.drop ((Co.md n r k x.1).take x.2.length).length)
def updHRaw (Co : CoreSk) (p : List Bool × List ℕ) : List Bool :=
  encSt (updCopies Co (LS.natField 0 p.1) (LS.natField 1 p.1) (LS.natField 2 p.1)
      (setElemsF p.1.length (dropFrame^[5] p.1)) (parseSt (LS.field 4 p.1)).1 p.2,
    (parseSt (LS.field 4 p.1)).2)
def phiRaw (C c : ℕ) (pre : List Bool) : ℕ :=
  C * ((LS.natField 0 pre + 1) * (LS.natField 1 pre + 1) * (LS.natField 2 pre + 1)) *
    (pre.length - (dropFrame^[4] pre).length) ^ c
def updModsG (Co : CoreSk) (C c : ℕ) (pre : List Bool) : List ℕ :=
  if phiRaw C c pre ≤ pre.length then updMods Co pre else []
def updHG (Co : CoreSk) (C c : ℕ) (p : List Bool × List ℕ) : List Bool :=
  if phiRaw C c p.1 ≤ p.1.length then updHRaw Co p else []
end HypRecov.TOP

end
section
namespace HypRecov.TOP
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList ComputableInO PolyBounded)
open HypRecov.LS
theorem LS_length :
    LS (fun l : List Bool => l.length) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat :=
  LS.of_poly ComputableInO.lengthNat (polyBounded_succ_pow 2) linB_succ
theorem LS_pow {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : LS f encIn Turing.MultiTapeTM.encNat) (c : ℕ) :
    LS (fun a => f a ^ c) encIn Turing.MultiTapeTM.encNat := by
  induction c with
  | zero => exact LS.congr (LS.const 1) (fun a => by simp)
  | succ c ih => exact LS.congr (LS.mul' ih hf) (fun a => by rw [pow_succ])
theorem LS_phiRaw (C c : ℕ) :
    LS (phiRaw C c) Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encNat := by
  have h1 : ∀ i, LS (fun pre => LS.natField i pre + 1) Turing.MultiTapeTM.encBits
      Turing.MultiTapeTM.encNat := fun i => LS.add' (LS.LS.natField i) (LS.const 1)
  have hprod := LS.mul' (LS.mul' (h1 0) (h1 1)) (h1 2)
  have hlen := LS.sub' LS_length (LS.comp LS_length (LS.LS.dropFrames 4))
  exact LS.mul' (LS.mul' (LS.const C) hprod) (LS_pow hlen c)
theorem guard_pow_le (Φ x d : ℕ) (h : Φ ≤ x) : (Φ + x + 1) ^ d ≤ (x + 1) ^ (2 * d) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  nlinarith
theorem LS_guard {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} (C c : ℕ)
    (pre : α → List Bool) (hpre : LS pre encIn Turing.MultiTapeTM.encBits)
    (hlen : ∀ a, (pre a).length ≤ (encIn a).length) (f : α → β)
    (hf : ∃ d, ComputableInO f encIn encOut
      (fun a => (phiRaw C c (pre a) + (encIn a).length + 1) ^ d)
      (fun a => phiRaw C c (pre a) + (encIn a).length + 1)) (dflt : β) :
    LS (fun a => if phiRaw C c (pre a) ≤ (pre a).length then f a else dflt) encIn encOut := by
  obtain ⟨d, hf⟩ := hf
  have hc : LS (fun a => decide (phiRaw C c (pre a) ≤ (pre a).length)) encIn
      Turing.MultiTapeTM.encBool :=
    LS.le' (LS.comp (LS_phiRaw C c) hpre) (LS.comp LS_length hpre)
  obtain ⟨d₀, hc'⟩ := hc
  obtain ⟨d₂, hg'⟩ := (LS.const dflt : LS (fun _ : α => dflt) encIn encOut)
  have hite := hc'.ite hf hg'
  refine LS.congr (LS.of_poly hite ?_ ?_) (fun a => ?_)
  · refine ((polyBounded_succ_pow d₀).add ((polyBounded_succ_pow (2 * d)).add
      (polyBounded_succ_pow d₂))).mono (fun a => ?_)
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      have := guard_pow_le _ _ d (h.trans (hlen a))
      omega
    · omega
  · refine (linB_succ.add ((LinB.const_mul 2 linB_succ).add linB_succ)).mono (fun a => ?_)
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      have := h.trans (hlen a)
      omega
    · omega
  · simp only [decide_eq_true_eq]
def CertMods (Co : CoreSk) (C c : ℕ) : Prop :=
  ∃ d, ComputableInO (updMods Co) Turing.MultiTapeTM.encBits
    (encList Turing.MultiTapeTM.encNat)
    (fun x => (phiRaw C c x + x.length + 1) ^ d) (fun x => phiRaw C c x + x.length + 1)
def CertH (Co : CoreSk) (C c : ℕ) : Prop :=
  ∃ d, ComputableInO (updHRaw Co)
    (encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat))
    Turing.MultiTapeTM.encBits
    (fun p => (phiRaw C c p.1 +
      (encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat) p).length + 1) ^ d)
    (fun p => phiRaw C c p.1 +
      (encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat) p).length + 1)
theorem LS_updModsG (Co : CoreSk) (C c : ℕ) (h : CertMods Co C c) :
    LS (updModsG Co C c) Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat) :=
  LS.congr (LS_guard C c (fun x => x) LS.id (fun _ => le_rfl) (updMods Co) h [])
    (fun _ => rfl)
theorem len_fst_le (p : List Bool × List ℕ) :
    p.1.length ≤ (encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat) p).length := by
  rw [Turing.MultiTapeTM.length_encPair]
  have : (Turing.MultiTapeTM.encBits p.1).length = p.1.length := rfl
  omega
theorem LS_updHG (Co : CoreSk) (C c : ℕ) (h : CertH Co C c) :
    LS (updHG Co C c) (encPair Turing.MultiTapeTM.encBits (encList Turing.MultiTapeTM.encNat))
      Turing.MultiTapeTM.encBits :=
  by
  have hg := LS_guard (encIn := encPair Turing.MultiTapeTM.encBits
    (encList Turing.MultiTapeTM.encNat)) (encOut := Turing.MultiTapeTM.encBits) C c
    (fun p : List Bool × List ℕ => p.1) LS.fst len_fst_le (updHRaw Co) h []
  refine LS.congr hg (fun p => ?_)
  unfold updHG
  rfl
end HypRecov.TOP

end
section
namespace HypRecov.TOP
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList frames encFramed
  unframe_frame_append dropFrame_frame_append frames_encList)
theorem ofBits_replicate_false (j : ℕ) : ofBits (List.replicate j false) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ]
    show Nat.bit false (ofBits (List.replicate j false)) = 0
    rw [ih]; rfl
theorem ofBits_append_false (l : List Bool) (j : ℕ) :
    ofBits (l ++ List.replicate j false) = ofBits l := by
  unfold ofBits
  rw [List.foldr_append]
  have : (List.replicate j false).foldr Nat.bit 0 = 0 := ofBits_replicate_false j
  rw [this]
@[simp] theorem ofBits_padW (q v : ℕ) : ofBits (padW q v) = v := by
  rw [padW, ofBits_append_false, LS.ofBits_bits]
theorem length_padW {q v : ℕ} (hv : v < q) : (padW q v).length = Nat.size q := by
  have := Nat.size_le_size hv.le
  simp only [padW, List.length_append, List.length_replicate, Nat.size_eq_bits_len]
  omega
theorem zipWith_padW_eq (md vals : List ℕ) (h : vals.length = md.length) :
    List.zipWith padW md vals =
      (List.range md.length).map fun i => padW (md.getD i 1) (vals.getD i 0) := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD]
    have hi : i < md.length := by simpa using h2
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)]
    rfl
theorem length_coreVals (Co : CoreSk) (n r k : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) :
    (coreVals Co n r k ρ y).length = (Co.md n r k ρ).length := CORE.length_valsOf _ _ _ _
theorem coreVals_zero (Co : CoreSk) (n r k : ℕ) (ρ : List Bool) :
    coreVals Co n r k ρ (0 : Finset (Fin n) → ℤ) = List.replicate (Co.md n r k ρ).length 0 := by
  simp [coreVals, CORE.valsOf, CORE.regV_zero]
theorem getD_coreVals (Co : CoreSk) (n r k : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) {i : ℕ}
    (hi : i < (Co.md n r k ρ).length) :
    (coreVals Co n r k ρ y).getD i 0 =
      CORE.regV (qid r k) ((Co.md n r k ρ).getD i 1) (Co.g n r k ρ i) y :=
  CORE.getD_valsOf _ _ _ _ hi
theorem mkCopy_eq (Co : CoreSk) (n r k : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) :
    mkCopy Co n r k ρ (coreVals Co n r k ρ y) =
      (ρ, (List.range (Co.md n r k ρ).length).map fun i =>
        padW ((Co.md n r k ρ).getD i 1)
          (CORE.regV (qid r k) ((Co.md n r k ρ).getD i 1) (Co.g n r k ρ i) y)) := by
  rw [mkCopy, zipWith_padW_eq _ _ (length_coreVals ..)]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [getD_coreVals _ _ _ _ _ _ (List.mem_range.1 hi)]
theorem length_mkCopy (Co : CoreSk) (n r k : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) :
    (mkCopy Co n r k ρ (coreVals Co n r k ρ y)).2.length = (Co.md n r k ρ).length := by
  rw [mkCopy_eq]; simp
theorem ofBits_getD_mkCopy (Co : CoreSk) (n r k : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ)
    {i : ℕ} (hi : i < (Co.md n r k ρ).length) :
    ofBits ((mkCopy Co n r k ρ (coreVals Co n r k ρ y)).2.getD i []) =
      CORE.regV (qid r k) ((Co.md n r k ρ).getD i 1) (Co.g n r k ρ i) y := by
  rw [mkCopy_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, ofBits_padW]
theorem map_ofBits_mkCopy (Co : CoreSk) (n r k : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) :
    (mkCopy Co n r k ρ (coreVals Co n r k ρ y)).2.map ofBits = coreVals Co n r k ρ y := by
  rw [mkCopy, zipWith_padW_eq _ _ (length_coreVals ..), List.map_map]
  apply List.ext_getElem
  · simp [length_coreVals]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply, ofBits_padW,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
noncomputable def skT (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool) (y : Finset (Fin n) → ℤ) :
    List Copy × List Bool :=
  (mkCopies Co n r k m bits (fun ρ => coreVals Co n r k ρ y),
    List.replicate (phiP C c n r k m) false)
theorem skB_eq (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool) (y : Finset (Fin n) → ℤ) :
    skB Co C c n r k m bits y = encSt (skT Co C c n r k m bits y) := rfl
def blocks (B T : ℕ) (bits : List Bool) : List (List Bool) := (List.range T).map fun t => blk B t bits
theorem mkCopies_eq (Co : CoreSk) (n r k m : ℕ) (bits : List Bool) (vals : List Bool → List ℕ) :
    mkCopies Co n r k m bits vals =
      (blocks (Co.N n r k) (nCopies m) bits).map fun ρ => mkCopy Co n r k ρ (vals ρ) := by
  simp [mkCopies, blocks, List.map_map, Function.comp_def]
theorem encPair_eq {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (a : α) (b : β) :
    encPair e₁ e₂ (a, b) = frame (e₁ a) ++ e₂ b := rfl
theorem encParams_eq (n r k m : ℕ) :
    encParams n r k m = frame n.bits ++ frame r.bits ++ frame k.bits ++ frame m.bits := rfl
theorem encInitT_eq (n r k m : ℕ) (l : List ℕ) :
    encInitT (n, r, k, m, l) = encInit n r k m l := by
  simp only [encInitT, encPair_eq, encInit, encParams_eq, List.append_assoc]
  rfl
theorem encDecT_eq (n r k m : ℕ) (st : List Copy × List Bool) :
    encDecT (n, r, k, m, st) = encDec n r k m (encSt st) := by
  simp only [encDecT, encPair_eq, encDec, encParams_eq, List.append_assoc]
  rfl
theorem encSubT_eq (n r k m : ℕ) (st st' : List Copy × List Bool) :
    encSubT (n, r, k, m, st, st') = encSub n r k m (encSt st) (encSt st') := by
  simp only [encSubT, encPair_eq, encSub, encParams_eq, List.append_assoc]
  rfl
theorem map_coinList {N : ℕ} (ω : Fin N → Fin 2) :
    (coinList ω).map (fun x => decide (x = 1)) = PR.bitsOf ω := by
  simp [coinList, PR.bitsOf, List.map_ofFn, Function.comp_def]
theorem initT_eq (Co : CoreSk) (C c n r k m : ℕ) {N : ℕ} (ω : Fin N → Fin 2) :
    initT Co C c (n, r, k, m, coinList ω) = skT Co C c n r k m (PR.bitsOf ω) 0 := by
  simp only [initT, skT, map_coinList]
  congr 1
  simp only [mkCopies]
  refine List.map_congr_left fun t _ => ?_
  rw [coreVals_zero]
theorem subCopy_mk (Co : CoreSk) (n r k : ℕ) (ρ : List Bool)
    (hpos : ∀ q ∈ Co.md n r k ρ, 0 < q) (y y' : Finset (Fin n) → ℤ) :
    subCopy Co n r k (mkCopy Co n r k ρ (coreVals Co n r k ρ y))
        (mkCopy Co n r k ρ (coreVals Co n r k ρ y')) =
      mkCopy Co n r k ρ (coreVals Co n r k ρ (y - y')) := by
  have h1 : (mkCopy Co n r k ρ (coreVals Co n r k ρ y)).1 = ρ := rfl
  rw [subCopy, h1, length_mkCopy, mkCopy_eq Co n r k ρ (y - y')]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 hi
  rw [ofBits_getD_mkCopy _ _ _ _ _ _ hi', ofBits_getD_mkCopy _ _ _ _ _ _ hi']
  have hq : 0 < (Co.md n r k ρ).getD i 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact hpos _ (List.getElem_mem hi')
  rw [CORE.regV_sub _ _ hq]
theorem subT_eq (Co : CoreSk) (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (C c n r k m : ℕ) (bits : List Bool) (y y' : Finset (Fin n) → ℤ) :
    subT Co (n, r, k, m, skT Co C c n r k m bits y, skT Co C c n r k m bits y') =
      skT Co C c n r k m bits (y - y') := by
  simp only [subT, skT, mkCopies_eq]
  congr 1
  rw [List.zipWith_map, List.zipWith_self]
  refine List.map_congr_left fun ρ _ => ?_
  exact subCopy_mk Co n r k ρ (hpos n r k ρ) y y'
theorem decT_eq (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool) (y : Finset (Fin n) → ℤ) :
    decT Co (n, r, k, m, skT Co C c n r k m bits y) =
      maj ((blocks (Co.N n r k) (nCopies m) bits).map fun ρ =>
        Co.dec n r k ρ (coreVals Co n r k ρ y)) := by
  simp only [decT, skT, mkCopies_eq, List.map_map]
  congr 1
  refine List.map_congr_left fun ρ _ => ?_
  simp only [Function.comp_apply]
  rw [map_ofBits_mkCopy]
  rfl
end HypRecov.TOP

end
section
namespace HypRecov.TOP
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList frames encFramed
  unframe_frame_append dropFrame_frame_append frames_encList)
theorem parseSt_encSt (st : List Copy × List Bool) : parseSt (encSt st) = st := by
  obtain ⟨cs, pad⟩ := st
  have e : encSt (cs, pad) = frame (encList encCopy cs) ++ pad := rfl
  rw [e, parseSt, unframe_frame_append, dropFrame_frame_append, frames_encList, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id cs]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨ρ, ws⟩ := x
  have e2 : encCopy (ρ, ws) = frame ρ ++ encList Turing.MultiTapeTM.encBits ws := rfl
  simp only [Function.comp_apply, e2, parseCopy, unframe_frame_append, dropFrame_frame_append,
    frames_encList]
  exact congrArg _ (List.map_id ws)
theorem dropFrame_iter_flatMap (ws : List (List Bool)) (u : List Bool) :
    dropFrame^[ws.length] (ws.flatMap frame ++ u) = u := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      dropFrame_frame_append, ih]
theorem setElemsF_eq : ∀ (l : List ℕ) (f : ℕ), l.length < f → ∀ u : List Bool,
    setElemsF f (l.flatMap (fun x => true :: frame x.bits) ++ false :: u) = l
  | [], f, hf, u => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    rfl
  | x :: l, f, hf, u => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    simp only [List.flatMap_cons, List.cons_append, List.append_assoc, setElemsF,
      unframe_frame_append, dropFrame_frame_append, LS.ofBits_bits]
    rw [setElemsF_eq l f (by simp at hf; omega) u]
theorem canon_eq_filter {n : ℕ} (B : Finset (Fin n)) :
    ((List.finRange n).filter (fun v => decide (v ∈ B))).map Fin.val = ALG.canon B := by
  rw [ALG.canon, ← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  refine List.filter_congr fun v _ => ?_
  simp [Function.comp_apply]
theorem encSet_eq {n : ℕ} (B : Finset (Fin n)) :
    encSet B = (ALG.canon B).flatMap (fun x => true :: frame x.bits) ++ [false] := by
  rw [encSet, ← canon_eq_filter, List.flatMap_map]
  rfl
theorem updPrefix_eq {n : ℕ} (r k m : ℕ) (s : List Bool) (B : Finset (Fin n)) (Δ : ℤ) :
    LS.updPrefix r k m s B Δ =
      [n.bits, r.bits, k.bits, m.bits, s].flatMap frame ++ (encSet B ++ [decide (Δ < 0)]) := by
  simp only [LS.updPrefix, LS.updPre0, encParams, LS.encNat_eq_frame, LS.encBits_eq_frame,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
theorem dropFrame4_updPrefix {n : ℕ} (r k m : ℕ) (s : List Bool) (B : Finset (Fin n)) (Δ : ℤ) :
    dropFrame^[4] (LS.updPrefix r k m s B Δ) = frame s ++ (encSet B ++ [decide (Δ < 0)]) := by
  rw [updPrefix_eq]
  have := dropFrame_iter_flatMap [n.bits, r.bits, k.bits, m.bits] (frame s ++ (encSet B ++ [decide (Δ < 0)]))
  simpa [List.append_assoc] using this
theorem dropFrame5_updPrefix {n : ℕ} (r k m : ℕ) (s : List Bool) (B : Finset (Fin n)) (Δ : ℤ) :
    dropFrame^[5] (LS.updPrefix r k m s B Δ) = encSet B ++ [decide (Δ < 0)] := by
  rw [updPrefix_eq]
  exact dropFrame_iter_flatMap [n.bits, r.bits, k.bits, m.bits, s] _
theorem length_updPrefix {n : ℕ} (r k m : ℕ) (s : List Bool) (B : Finset (Fin n)) (Δ : ℤ) :
    (LS.updPrefix r k m s B Δ).length =
      (encParams n r k m).length + (2 * s.length + 1) + (encSet B).length + 1 := by
  simp [LS.updPrefix, LS.updPre0, LS.encBits_eq_frame]
  omega
theorem length_le_flatMap (l : List ℕ) :
    l.length ≤ (l.flatMap fun x => true :: frame x.bits).length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
theorem setElems_updPrefix {n : ℕ} (r k m : ℕ) (s : List Bool) (B : Finset (Fin n)) (Δ : ℤ) :
    setElemsF (LS.updPrefix r k m s B Δ).length (dropFrame^[5] (LS.updPrefix r k m s B Δ)) =
      ALG.canon B := by
  have hlt : (ALG.canon B).length < (LS.updPrefix r k m s B Δ).length := by
    rw [length_updPrefix, encSet_eq]
    have h1 := length_le_flatMap (ALG.canon B)
    simp only [List.length_append, List.length_singleton]
    omega
  have key := setElemsF_eq (ALG.canon B) _ hlt [decide (Δ < 0)]
  generalize (LS.updPrefix r k m s B Δ).length = L at key ⊢
  rw [dropFrame5_updPrefix, encSet_eq, List.append_assoc, List.singleton_append]
  exact key
theorem phiRaw_updPrefix {n : ℕ} (C c r k m : ℕ) (s : List Bool) (B : Finset (Fin n)) (Δ : ℤ) :
    phiRaw C c (LS.updPrefix r k m s B Δ) = phiP C c n r k m := by
  obtain ⟨h0, h1, h2, -, -, -⟩ := LS.updPrefix_fields r k m s B Δ
  have hl : (LS.updPrefix r k m s B Δ).length - (dropFrame^[4] (LS.updPrefix r k m s B Δ)).length =
      (encParams n r k m).length := by
    rw [dropFrame4_updPrefix, length_updPrefix]
    simp only [List.length_append, Turing.MultiTapeTM.length_frame, List.length_singleton]
    omega
  simp only [phiRaw, phiP]
  rw [h0, h1, h2, hl]
theorem length_encSt (st : List Copy × List Bool) :
    st.2.length ≤ (encSt st).length := by
  obtain ⟨cs, pad⟩ := st
  have e : encSt (cs, pad) = frame (encList encCopy cs) ++ pad := rfl
  rw [e]; simp
theorem guard_updPrefix (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool)
    (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (Δ : ℤ) :
    phiRaw C c (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ) ≤
      (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ).length := by
  rw [phiRaw_updPrefix, length_updPrefix, skB_eq]
  have h := length_encSt (skT Co C c n r k m bits y)
  have h2 : (skT Co C c n r k m bits y).2.length = phiP C c n r k m := by simp [skT]
  omega
theorem parse_updPrefix (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool)
    (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (Δ : ℤ) :
    parseSt (LS.field 4 (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ)) =
      skT Co C c n r k m bits y := by
  rw [(LS.updPrefix_fields r k m _ B Δ).2.2.2.2.1, skB_eq, parseSt_encSt]
def allMd (Co : CoreSk) (n r k m : ℕ) (bits : List Bool) : List ℕ :=
  (blocks (Co.N n r k) (nCopies m) bits).flatMap fun ρ => Co.md n r k ρ
theorem updModsG_eq (Co : CoreSk) (C c n r k m : ℕ) (bits : List Bool)
    (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (Δ : ℤ) :
    updModsG Co C c (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ) = allMd Co n r k m bits := by
  rw [updModsG, if_pos (guard_updPrefix ..), updMods, parse_updPrefix]
  obtain ⟨h0, h1, h2, -, -, -⟩ := LS.updPrefix_fields r k m (skB Co C c n r k m bits y) B Δ
  rw [h0, h1, h2, skT, mkCopies_eq, allMd, List.flatMap_map]
  refine List.flatMap_congr fun ρ _ => ?_
  rw [length_mkCopy]
  exact List.take_length
theorem upd_arith (q v g : ℕ) (hq : 0 < q) (Δ : ℤ) :
    (v + (Δ % (q : ℤ)).toNat * g) % q = (((v : ℤ) + Δ * (g : ℤ)) % (q : ℤ)).toNat := by
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hnn : 0 ≤ Δ % (q : ℤ) := Int.emod_nonneg _ hq'
  have h1 : (((v + (Δ % (q : ℤ)).toNat * g) % q : ℕ) : ℤ) = ((v : ℤ) + Δ * (g : ℤ)) % (q : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg hnn]
    rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
  rw [← h1, Int.toNat_natCast]
theorem updCopy_mk (Co : CoreSk) (n r k : ℕ) (ρ : List Bool) (hpos : ∀ q ∈ Co.md n r k ρ, 0 < q)
    (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (hB : B.card = qid r k) (Δ : ℤ) :
    updCopy Co n r k (ALG.canon B) (mkCopy Co n r k ρ (coreVals Co n r k ρ y))
        ((Co.md n r k ρ).map fun q : ℕ => (Δ % (q : ℤ)).toNat) =
      mkCopy Co n r k ρ (coreVals Co n r k ρ (y + Pi.single B Δ)) := by
  have h1 : (mkCopy Co n r k ρ (coreVals Co n r k ρ y)).1 = ρ := rfl
  rw [updCopy, h1, length_mkCopy]
  conv_rhs => rw [mkCopy_eq]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 hi
  rw [ofBits_getD_mkCopy _ _ _ _ _ _ hi']
  have hmd : (Co.md n r k ρ).getD i 1 = (Co.md n r k ρ)[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  have hq : 0 < (Co.md n r k ρ).getD i 1 := by
    rw [hmd]; exact hpos _ (List.getElem_mem hi')
  have hrs : ((Co.md n r k ρ).map fun q : ℕ => (Δ % (q : ℤ)).toNat).getD i 0 =
      (Δ % (((Co.md n r k ρ).getD i 1 : ℕ) : ℤ)).toNat := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', hmd]
    rfl
  rw [hrs, CORE.regV_single _ _ hq _ _ _ hB, upd_arith _ _ _ hq]
theorem updCopies_mk (Co : CoreSk) (n r k : ℕ) (hpos : ∀ ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (hB : B.card = qid r k) (Δ : ℤ) :
    ∀ ρs : List (List Bool),
      updCopies Co n r k (ALG.canon B) (ρs.map fun ρ => mkCopy Co n r k ρ (coreVals Co n r k ρ y))
          ((ρs.flatMap fun ρ => Co.md n r k ρ).map fun q : ℕ => (Δ % (q : ℤ)).toNat) =
        ρs.map fun ρ => mkCopy Co n r k ρ (coreVals Co n r k ρ (y + Pi.single B Δ))
  | [] => rfl
  | ρ :: ρs => by
    have hl : ((Co.md n r k (mkCopy Co n r k ρ (coreVals Co n r k ρ y)).1).take
        (mkCopy Co n r k ρ (coreVals Co n r k ρ y)).2.length).length = (Co.md n r k ρ).length := by
      rw [length_mkCopy]; simp; rfl
    simp only [List.map_cons, List.flatMap_cons, List.map_append, updCopies, hl]
    rw [List.take_left' (by simp), List.drop_left' (by simp), updCopy_mk Co n r k ρ (hpos ρ) y B hB,
      updCopies_mk Co n r k hpos y B hB Δ ρs]
theorem updHG_eq (Co : CoreSk) (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (C c n r k m : ℕ) (bits : List Bool) (y : Finset (Fin n) → ℤ) (B : Finset (Fin n))
    (hB : B.card = qid r k) (Δ : ℤ) :
    updHG Co C c (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ,
        (updModsG Co C c (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ)).map
          fun q : ℕ => (Δ % (q : ℤ)).toNat) =
      skB Co C c n r k m bits (y + Pi.single B Δ) := by
  rw [updModsG_eq, updHG, if_pos (guard_updPrefix ..), updHRaw]
  dsimp only
  rw [parse_updPrefix, setElems_updPrefix]
  obtain ⟨h0, h1, h2, -, -, -⟩ := LS.updPrefix_fields r k m (skB Co C c n r k m bits y) B Δ
  rw [h0, h1, h2, skB_eq, skT, skT, mkCopies_eq, mkCopies_eq, allMd]
  dsimp only
  rw [updCopies_mk Co n r k (hpos n r k) y B hB Δ]
theorem updModsG_pos (Co : CoreSk) (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (C c n r k m : ℕ) (bits : List Bool) (y : Finset (Fin n) → ℤ) (B : Finset (Fin n)) (Δ : ℤ) :
    ∀ q ∈ updModsG Co C c (LS.updPrefix r k m (skB Co C c n r k m bits y) B Δ), 0 < q := by
  rw [updModsG_eq]
  intro q hq
  obtain ⟨ρ, -, hq⟩ := List.mem_flatMap.1 hq
  exact hpos n r k ρ q hq
end HypRecov.TOP

end
section
namespace HypRecov.TOP
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList frames encFramed)
def Valid (n r k : ℕ) : Prop := 2 ≤ r ∧ r ≤ n ∧ 2 ≤ k
theorem Valid.w_pos {n r k : ℕ} (h : Valid n r k) : 1 ≤ n * r * k := by
  obtain ⟨h1, h2, h3⟩ := h
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
theorem Valid.le_w {n r k : ℕ} (h : Valid n r k) : n ≤ n * r * k ∧ r ≤ n * r * k ∧ k ≤ n * r * k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have : n ≤ n * r := Nat.le_mul_of_pos_right n (by omega)
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  · have : r ≤ n * r := Nat.le_mul_of_pos_left r (by omega)
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  · exact Nat.le_mul_of_pos_left k (Nat.mul_pos (by omega) (by omega))
theorem one_le_sz (w m : ℕ) : 1 ≤ sz w m := by unfold sz; omega
def PLg (f : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ K e : ℕ, ∀ n r k m, Valid n r k → f n r k m ≤ K * sz (n * r * k) m ^ e
def PLb (f : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ K e : ℕ, ∀ n r k m, Valid n r k → f n r k m ≤ K * (n * r * k) * sz (n * r * k) m ^ e
theorem pow_le_pow_add {S : ℕ} (hS : 1 ≤ S) (a b : ℕ) : S ^ a ≤ S ^ (a + b) :=
  Nat.pow_le_pow_right hS (Nat.le_add_right a b)
theorem PLg.mono {f g : ℕ → ℕ → ℕ → ℕ → ℕ} (hg : PLg g)
    (h : ∀ n r k m, Valid n r k → f n r k m ≤ g n r k m) : PLg f :=
  let ⟨K, e, hK⟩ := hg
  ⟨K, e, fun n r k m hv => (h n r k m hv).trans (hK n r k m hv)⟩
theorem PLb.mono {f g : ℕ → ℕ → ℕ → ℕ → ℕ} (hg : PLb g)
    (h : ∀ n r k m, Valid n r k → f n r k m ≤ g n r k m) : PLb f :=
  let ⟨K, e, hK⟩ := hg
  ⟨K, e, fun n r k m hv => (h n r k m hv).trans (hK n r k m hv)⟩
theorem PLg.const (c : ℕ) : PLg (fun _ _ _ _ => c) := ⟨c, 0, fun _ _ _ _ _ => by simp⟩
theorem PLg.ofSz : PLg (fun n r k m => sz (n * r * k) m) := ⟨1, 1, fun _ _ _ _ _ => by simp⟩
theorem PLg.add {f g : ℕ → ℕ → ℕ → ℕ → ℕ} (hf : PLg f) (hg : PLg g) :
    PLg (fun n r k m => f n r k m + g n r k m) := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ + K₂, e₁ + e₂, fun n r k m hv => ?_⟩
  have hS := one_le_sz (n * r * k) m
  have a1 := pow_le_pow_add hS e₁ e₂
  have a2 : sz (n * r * k) m ^ e₂ ≤ sz (n * r * k) m ^ (e₁ + e₂) := by
    rw [Nat.add_comm]; exact pow_le_pow_add hS e₂ e₁
  calc f n r k m + g n r k m ≤ K₁ * sz (n * r * k) m ^ e₁ + K₂ * sz (n * r * k) m ^ e₂ :=
        Nat.add_le_add (h₁ n r k m hv) (h₂ n r k m hv)
    _ ≤ K₁ * sz (n * r * k) m ^ (e₁ + e₂) + K₂ * sz (n * r * k) m ^ (e₁ + e₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
    _ = (K₁ + K₂) * sz (n * r * k) m ^ (e₁ + e₂) := by ring
theorem PLg.mul {f g : ℕ → ℕ → ℕ → ℕ → ℕ} (hf : PLg f) (hg : PLg g) :
    PLg (fun n r k m => f n r k m * g n r k m) := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ * K₂, e₁ + e₂, fun n r k m hv => ?_⟩
  calc f n r k m * g n r k m ≤ (K₁ * sz (n * r * k) m ^ e₁) * (K₂ * sz (n * r * k) m ^ e₂) :=
        Nat.mul_le_mul (h₁ n r k m hv) (h₂ n r k m hv)
    _ = K₁ * K₂ * sz (n * r * k) m ^ (e₁ + e₂) := by ring
theorem PLg.pow {f : ℕ → ℕ → ℕ → ℕ → ℕ} (hf : PLg f) (c : ℕ) :
    PLg (fun n r k m => f n r k m ^ c) := by
  induction c with
  | zero => exact (PLg.const 1).mono (fun _ _ _ _ _ => by simp)
  | succ c ih => exact (ih.mul hf).mono (fun _ _ _ _ _ => by rw [pow_succ])
theorem PLb.of_PLg {f : ℕ → ℕ → ℕ → ℕ → ℕ} (hf : PLg f) : PLb f := by
  obtain ⟨K, e, h⟩ := hf
  refine ⟨K, e, fun n r k m hv => (h n r k m hv).trans ?_⟩
  have := hv.w_pos
  calc K * sz (n * r * k) m ^ e = K * 1 * sz (n * r * k) m ^ e := by ring
    _ ≤ K * (n * r * k) * sz (n * r * k) m ^ e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
theorem PLb.w : PLb (fun n r k _ => n * r * k) := ⟨1, 0, fun _ _ _ _ _ => by simp⟩
theorem PLb.add {f g : ℕ → ℕ → ℕ → ℕ → ℕ} (hf : PLb f) (hg : PLb g) :
    PLb (fun n r k m => f n r k m + g n r k m) := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ + K₂, e₁ + e₂, fun n r k m hv => ?_⟩
  have hS := one_le_sz (n * r * k) m
  have a1 := pow_le_pow_add hS e₁ e₂
  have a2 : sz (n * r * k) m ^ e₂ ≤ sz (n * r * k) m ^ (e₁ + e₂) := by
    rw [Nat.add_comm]; exact pow_le_pow_add hS e₂ e₁
  calc f n r k m + g n r k m ≤ K₁ * (n * r * k) * sz (n * r * k) m ^ e₁ +
        K₂ * (n * r * k) * sz (n * r * k) m ^ e₂ := Nat.add_le_add (h₁ n r k m hv) (h₂ n r k m hv)
    _ ≤ K₁ * (n * r * k) * sz (n * r * k) m ^ (e₁ + e₂) +
        K₂ * (n * r * k) * sz (n * r * k) m ^ (e₁ + e₂) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ a1) (Nat.mul_le_mul_left _ a2)
    _ = (K₁ + K₂) * (n * r * k) * sz (n * r * k) m ^ (e₁ + e₂) := by ring
theorem PLb.mul_PLg {f g : ℕ → ℕ → ℕ → ℕ → ℕ} (hf : PLb f) (hg : PLg g) :
    PLb (fun n r k m => f n r k m * g n r k m) := by
  obtain ⟨K₁, e₁, h₁⟩ := hf
  obtain ⟨K₂, e₂, h₂⟩ := hg
  refine ⟨K₁ * K₂, e₁ + e₂, fun n r k m hv => ?_⟩
  calc f n r k m * g n r k m ≤ (K₁ * (n * r * k) * sz (n * r * k) m ^ e₁) *
        (K₂ * sz (n * r * k) m ^ e₂) := Nat.mul_le_mul (h₁ n r k m hv) (h₂ n r k m hv)
    _ = K₁ * K₂ * (n * r * k) * sz (n * r * k) m ^ (e₁ + e₂) := by ring
theorem PLb.const_mul {f : ℕ → ℕ → ℕ → ℕ → ℕ} (hf : PLb f) (c : ℕ) :
    PLb (fun n r k m => c * f n r k m) :=
  ((hf.mul_PLg (PLg.const c))).mono (fun _ _ _ _ _ => by rw [Nat.mul_comm])
theorem length_encParams (n r k m : ℕ) :
    (encParams n r k m).length = 2 * (Nat.size n + Nat.size r + Nat.size k + Nat.size m) + 4 := by
  simp only [encParams_eq, List.length_append, Turing.MultiTapeTM.length_frame,
    Nat.size_eq_bits_len]
  ring
theorem PLg.encParams : PLg (fun n r k m => (encParams n r k m).length) := by
  refine (PLg.const 10).mul PLg.ofSz |>.mono (fun n r k m hv => ?_)
  rw [length_encParams]
  obtain ⟨h1, h2, h3⟩ := hv.le_w
  have := Nat.size_le_size h1
  have := Nat.size_le_size h2
  have := Nat.size_le_size h3
  simp only [TOP.sz]
  omega
theorem clog_le_size (m : ℕ) : Nat.clog 2 m ≤ Nat.size m :=
  Nat.clog_le_of_le_pow (Nat.lt_size_self m).le
theorem PLg.nCopies : PLg (fun _ _ _ m => nCopies m) := by
  refine (PLg.const 10).mul PLg.ofSz |>.mono (fun n r k m _ => ?_)
  have := clog_le_size m
  simp only [TOP.nCopies, TOP.sz]
  omega
theorem PLb.phiP (C c : ℕ) : PLb (fun n r k m => phiP C c n r k m) := by
  have h8 : PLb (fun n r k _ => (n + 1) * (r + 1) * (k + 1)) := by
    refine (PLb.w.const_mul 8).mono (fun n r k m hv => ?_)
    obtain ⟨h1, h2, h3⟩ := hv
    have a : n + 1 ≤ 2 * n := by omega
    have b : r + 1 ≤ 2 * r := by omega
    have c : k + 1 ≤ 2 * k := by omega
    calc (n + 1) * (r + 1) * (k + 1) ≤ (2 * n) * (2 * r) * (2 * k) :=
          Nat.mul_le_mul (Nat.mul_le_mul a b) c
      _ = 8 * (n * r * k) := by ring
  refine ((h8.const_mul C).mul_PLg (PLg.encParams.pow c)).mono (fun n r k m _ => ?_)
  simp only [TOP.phiP]
  rw [Nat.mul_assoc]
theorem PLb.core (C₀ c₀ : ℕ) :
    PLb (fun n r k _ => C₀ * (n * r * k) * (Nat.size (n * r * k) + 1) ^ c₀) := by
  refine (((PLb.w.const_mul C₀)).mul_PLg (PLg.ofSz.pow c₀)).mono (fun n r k m _ => ?_)
  have : Nat.size (n * r * k) + 1 ≤ sz (n * r * k) m := by simp only [TOP.sz]; omega
  calc C₀ * (n * r * k) * (Nat.size (n * r * k) + 1) ^ c₀
      ≤ C₀ * (n * r * k) * sz (n * r * k) m ^ c₀ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this c₀)
    _ = _ := rfl
theorem length_encList' {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun x => 2 * (e x).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Turing.MultiTapeTM.encList_cons, List.length_append, Turing.MultiTapeTM.length_frame, ih]
    simp
theorem sum_le_length_mul {α : Type} (l : List α) (f : α → ℕ) (M : ℕ) (h : ∀ x ∈ l, f x ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (List.mem_cons_self ..)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.add_mul]; omega
theorem map_range_getD (md : List ℕ) (G : ℕ → ℕ) :
    (List.range md.length).map (fun i => G (md.getD i 1)) = md.map G := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h2), Option.getD_some]
theorem sum_two_size (md : List ℕ) :
    (md.map fun q => 2 * Nat.size q + 1).sum ≤ 2 * (md.map fun q => Nat.size q + 1).sum := by
  induction md with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega
theorem length_encCopy_mk (Co : CoreSk) (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (n r k : ℕ) (ρ : List Bool) (y : Finset (Fin n) → ℤ) :
    (encCopy (mkCopy Co n r k ρ (coreVals Co n r k ρ y))).length ≤
      2 * (ρ.length + ((Co.md n r k ρ).map fun q => Nat.size q + 1).sum) + 1 := by
  have e : encCopy (mkCopy Co n r k ρ (coreVals Co n r k ρ y)) =
      frame ρ ++ encList Turing.MultiTapeTM.encBits (mkCopy Co n r k ρ (coreVals Co n r k ρ y)).2 :=
    rfl
  rw [e, List.length_append, Turing.MultiTapeTM.length_frame, length_encList', mkCopy_eq,
    List.map_map]
  have h2 : ((List.range (Co.md n r k ρ).length).map ((fun x => 2 * (Turing.MultiTapeTM.encBits x).length + 1) ∘
      fun i => padW ((Co.md n r k ρ).getD i 1)
        (CORE.regV (qid r k) ((Co.md n r k ρ).getD i 1) (Co.g n r k ρ i) y))) =
      (List.range (Co.md n r k ρ).length).map
        (fun i => (fun q => 2 * Nat.size q + 1) ((Co.md n r k ρ).getD i 1)) := by
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    have hq : 0 < (Co.md n r k ρ).getD i 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact hpos _ _ _ _ _ (List.getElem_mem hi')
    have : NeZero ((Co.md n r k ρ).getD i 1) := ⟨hq.ne'⟩
    simp only [Function.comp_apply]
    rw [show (Turing.MultiTapeTM.encBits (padW ((Co.md n r k ρ).getD i 1)
      (CORE.regV (qid r k) ((Co.md n r k ρ).getD i 1) (Co.g n r k ρ i) y))).length =
      (padW ((Co.md n r k ρ).getD i 1)
      (CORE.regV (qid r k) ((Co.md n r k ρ).getD i 1) (Co.g n r k ρ i) y)).length from rfl,
      length_padW (by unfold CORE.regV; exact ZMod.val_lt _)]
  rw [h2, map_range_getD (Co.md n r k ρ) (fun q => 2 * Nat.size q + 1)]
  have := sum_two_size (Co.md n r k ρ)
  omega
theorem length_encSt_eq (cs : List Copy) (pad : List Bool) :
    (encSt (cs, pad)).length = 2 * (encList encCopy cs).length + 1 + pad.length := by
  have e : encSt (cs, pad) = frame (encList encCopy cs) ++ pad := rfl
  rw [e, List.length_append, Turing.MultiTapeTM.length_frame]
theorem length_blocks (B T : ℕ) (bits : List Bool) : (blocks B T bits).length = T := by
  simp [blocks]
theorem length_blk_le (B t : ℕ) (bits : List Bool) : (blk B t bits).length ≤ B := by
  simp only [blk]; exact List.length_take_le _ _
theorem length_skB_le (Co : CoreSk) (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (C c n r k m : ℕ) (bits : List Bool) (y : Finset (Fin n) → ℤ) (Wm : ℕ)
    (hW : ∀ ρ, Co.N n r k + ((Co.md n r k ρ).map fun q => Nat.size q + 1).sum ≤ Wm) :
    (skB Co C c n r k m bits y).length ≤ 2 * (nCopies m * (4 * Wm + 3)) + 1 + phiP C c n r k m := by
  rw [skB, length_encSt_eq, List.length_replicate, mkCopies_eq, length_encList', List.map_map]
  have h := sum_le_length_mul (blocks (Co.N n r k) (nCopies m) bits)
    ((fun x => 2 * (encCopy x).length + 1) ∘ fun ρ => mkCopy Co n r k ρ (coreVals Co n r k ρ y))
    (4 * Wm + 3) (fun ρ hρ => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hρ
      have := length_encCopy_mk Co hpos n r k (blk (Co.N n r k) t bits) y
      have := length_blk_le (Co.N n r k) t bits
      have := hW (blk (Co.N n r k) t bits)
      simp only [Function.comp_apply]
      omega)
  rw [length_blocks] at h
  omega
theorem length_encSet_le {n : ℕ} (B : Finset (Fin n)) :
    (encSet B).length ≤ n * (2 * Nat.size n + 2) + 1 := by
  rw [encSet_eq, List.length_append, List.length_singleton, List.length_flatMap]
  have hmem : ∀ x ∈ ALG.canon B, x < n := by
    intro x hx
    simp only [ALG.canon, List.mem_filter, List.mem_range] at hx
    exact hx.1
  have hlen : (ALG.canon B).length ≤ n := by
    simp only [ALG.canon]
    exact (List.length_filter_le _ _).trans (by simp)
  have := sum_le_length_mul (ALG.canon B) (fun x => (true :: frame x.bits).length)
    (2 * Nat.size n + 2) (fun x hx => by
      simp only [List.length_cons, Turing.MultiTapeTM.length_frame, Nat.size_eq_bits_len]
      have := Nat.size_le_size (hmem x hx).le
      omega)
  have := Nat.mul_le_mul_right (2 * Nat.size n + 2) hlen
  omega
theorem length_encCoinsF_le (l : List ℕ) (hl : ∀ x ∈ l, x < 2) :
    (encCoinsF l).length ≤ 4 * l.length + 1 := by
  rw [encCoinsF, List.length_append, List.length_singleton, List.length_flatMap]
  have := sum_le_length_mul l (fun x => (true :: frame x.bits).length) 4 (fun x hx => by
    simp only [List.length_cons, Turing.MultiTapeTM.length_frame, Nat.size_eq_bits_len]
    have := Nat.size_le_size (Nat.lt_succ_iff.1 (hl x hx))
    have h1 : Nat.size 1 = 1 := by decide
    omega)
  omega
theorem coinList_lt {N : ℕ} (ω : Fin N → Fin 2) : ∀ x ∈ coinList ω, x < 2 := by
  intro x hx
  simp only [coinList, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact (ω i).isLt
theorem length_coinList {N M : ℕ} (ω : Fin N → Fin M) : (coinList ω).length = N := by
  simp [coinList]
end HypRecov.TOP

end
section
namespace HypRecov.TOP
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList frames encFramed ComputableInO)
def CertInit (Co : CoreSk) (C c : ℕ) : Prop :=
  ∃ d, ComputableInO (initT Co C c) encInitT encSt
    (fun a => (phiT C c a + (encInitT a).length + 1) ^ d)
    (fun a => phiT C c a + (encInitT a).length + 1)
def CertSub (Co : CoreSk) (C c : ℕ) : Prop :=
  ∃ d, ComputableInO (subT Co) encSubT encSt
    (fun a => (phiT C c a + (encSubT a).length + 1) ^ d)
    (fun a => phiT C c a + (encSubT a).length + 1)
def CertDec (Co : CoreSk) (C c : ℕ) : Prop :=
  ∃ d, ComputableInO (decT Co) encDecT Turing.MultiTapeTM.encBits
    (fun a => (phiT C c a + (encDecT a).length + 1) ^ d)
    (fun a => phiT C c a + (encDecT a).length + 1)
def Certs (Co : CoreSk) (C c : ℕ) : Prop :=
  CertInit Co C c ∧ CertSub Co C c ∧ CertDec Co C c ∧ CertMods Co C c ∧ CertH Co C c
theorem machine_of_inO {α β : Type} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {T S : α → ℕ} (h : ComputableInO f encIn encOut T S) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (K : ℕ), ∀ a,
      SpikyCVP.RunsWithin M (encIn a) (encOut (f a)) (K * ((encIn a).length + T a + S a + 1)) ∧
        HypRecov.SpaceWithin M (encIn a) (K * ((encIn a).length + S a + 1)) := by
  obtain ⟨c', hc, hl⟩ := h
  obtain ⟨M, k, hM⟩ := LS.bridge_of_computableInTimeAndSpace hc
  refine ⟨M, (k + 1) * (c' + 1) + 2 * c' + 4, fun a => ⟨?_, ?_⟩⟩
  · refine LS.runsWithin_mono (hM a).1 ?_
    have hout := hl a
    generalize (encOut (f a)).length = o at hout ⊢
    generalize (encIn a).length = x
    generalize T a = t at hout ⊢
    generalize S a = s at hout ⊢
    have h1 : c' * (t + 1) + 1 ≤ (c' + 1) * (x + t + s + 1) := by nlinarith
    have h2 : (k + 1) * (c' * (t + 1) + 1) ≤ (k + 1) * ((c' + 1) * (x + t + s + 1)) :=
      Nat.mul_le_mul_left _ h1
    have h3 : o ≤ c' * (x + t + s + 1) := hout.trans (Nat.mul_le_mul_left _ (by omega))
    nlinarith
  · refine LS.spaceWithin_mono (hM a).2 ?_
    have hout := hl a
    generalize (encOut (f a)).length = o at hout ⊢
    generalize (encIn a).length = x
    generalize S a = s at hout ⊢
    have h1 : c' * (s + 1) ≤ c' * (x + s + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (2 * c' + 1) * (x + s + 1) ≤ ((k + 1) * (c' + 1) + 2 * c' + 4) * (x + s + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (2 * c' + 1) * (x + s + 1) = 2 * (c' * (x + s + 1)) + (x + s + 1) := by ring
    omega
theorem time_arith (K x y Q d : ℕ) (hx : x ≤ Q) (hy : y ≤ Q) :
    K * (x + (y + x + 1) ^ d + (y + x + 1) + 1) ≤ K * 2 ^ (d + 3) * ((Q + 1) * (1 + 0)) ^ (d + 1) := by
  have hQ1 : 1 ≤ 2 * Q + 2 := by omega
  have hP : 2 * Q + 2 ≤ (2 * Q + 2) ^ (d + 1) := by
    calc 2 * Q + 2 = (2 * Q + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hQ1 (by omega)
  have h1 : (y + x + 1) ^ d ≤ (2 * Q + 2) ^ (d + 1) :=
    (Nat.pow_le_pow_left (by omega) d).trans (Nat.pow_le_pow_right hQ1 (by omega))
  have h2 : 1 ≤ (2 * Q + 2) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have h3 : x + (y + x + 1) ^ d + (y + x + 1) + 1 ≤ 4 * (2 * Q + 2) ^ (d + 1) := by omega
  have e : (2 * Q + 2) ^ (d + 1) = 2 ^ (d + 1) * (Q + 1) ^ (d + 1) := by
    rw [← mul_pow]; ring_nf
  calc K * (x + (y + x + 1) ^ d + (y + x + 1) + 1) ≤ K * (4 * (2 * Q + 2) ^ (d + 1)) :=
        Nat.mul_le_mul_left _ h3
    _ = K * 2 ^ (d + 3) * ((Q + 1) * (1 + 0)) ^ (d + 1) := by rw [e]; ring
theorem PLb_time {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : PLb Q) (K d : ℕ) :
    ∃ C c : ℕ, ∀ n r k (η : ℝ), Valid n r k → 0 < η → η < 1 / 4 → ∀ ℓ : ℕ,
      K * ((Q n r k ⌈1 / η⌉₊ + 1) * (1 + ℓ)) ^ d ≤ timeBudget C c (n * r * k) η ℓ := by
  obtain ⟨K', e', hK'⟩ := hQ.add (PLb.of_PLg (PLg.const 1))
  refine ⟨K * K' ^ d * 5 ^ ((e' + 1) * d), 2 * ((e' + 1) * d), fun n r k η hv hη hη4 ℓ => ?_⟩
  apply time_ok hv.w_pos hη hη4
  set w := n * r * k
  set S := sz w ⌈1 / η⌉₊
  have hw := hv.w_pos
  have hS := one_le_sz w ⌈1 / η⌉₊
  have h1 := hK' n r k ⌈1 / η⌉₊ hv
  have hwS : w * S ^ e' * (1 + ℓ) ≤ (w * S * (1 + ℓ)) ^ (e' + 1) := by
    rw [mul_pow, mul_pow, pow_succ w]
    have a : w ^ e' ≥ 1 := Nat.one_le_pow _ _ (by omega)
    have b : S ^ e' ≤ S ^ (e' + 1) := Nat.pow_le_pow_right hS (by omega)
    have c' : 1 + ℓ ≤ (1 + ℓ) ^ (e' + 1) := by
      calc 1 + ℓ = (1 + ℓ) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    calc w * S ^ e' * (1 + ℓ) = 1 * w * S ^ e' * (1 + ℓ) := by ring
      _ ≤ w ^ e' * w * S ^ (e' + 1) * (1 + ℓ) ^ (e' + 1) := by gcongr
  calc K * ((Q n r k ⌈1 / η⌉₊ + 1) * (1 + ℓ)) ^ d ≤ K * ((K' * w * S ^ e') * (1 + ℓ)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h1) d)
    _ = K * K' ^ d * (w * S ^ e' * (1 + ℓ)) ^ d := by
        rw [show K' * w * S ^ e' * (1 + ℓ) = K' * (w * S ^ e' * (1 + ℓ)) by ring, mul_pow,
          ← Nat.mul_assoc]
    _ ≤ K * K' ^ d * ((w * S * (1 + ℓ)) ^ (e' + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwS d)
    _ = K * K' ^ d * (w * S * (1 + ℓ)) ^ ((e' + 1) * d) := by rw [← pow_mul]
theorem PLb_space {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : PLb Q) (K : ℕ) :
    ∃ C c : ℕ, ∀ n r k (η : ℝ), Valid n r k → 0 < η → η < 1 / 4 →
      K * (Q n r k ⌈1 / η⌉₊ + 1) ≤ spaceBudget C c (n * r * k) η := by
  obtain ⟨K', e', hK'⟩ := (hQ.add (PLb.of_PLg (PLg.const 1))).const_mul K
  exact ⟨K' * 2 ^ e', e', fun n r k η hv hη hη4 =>
    space_ok hv.w_pos hη hη4 K' e' _ (hK' n r k ⌈1 / η⌉₊ hv)⟩
end HypRecov.TOP

end
section
open PunctSketch
namespace HypRecov.TOP
open HypRecov.PR
theorem count_add_count_le {β : Type} [BEq β] [LawfulBEq β] (l : List β) {x X : β} (h : x ≠ X) :
    l.count x + l.count X ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    by_cases hx : a = x
    · subst hx; simp [h]; omega
    · by_cases hX : a = X
      · subst hX; simp [hx]; omega
      · simp [hx, hX]; omega
theorem maj_eq (l : List (List Bool)) (X : List Bool) (h : l.length < 2 * l.count X) :
    maj l = X := by
  unfold maj
  match hf : l.find? (fun x => decide (l.length < 2 * l.count x)) with
  | some x =>
    have hx := List.find?_some hf
    simp only [decide_eq_true_eq] at hx
    by_contra hne
    simp only [Option.getD_some] at hne
    have := count_add_count_le l hne
    omega
  | none =>
    exfalso
    have hX : X ∈ l := List.count_pos_iff.1 (by omega)
    exact (List.find?_eq_none.1 hf X hX) (by simpa using h)
theorem count_map_range {β : Type} [BEq β] [LawfulBEq β] [DecidableEq β] (G : ℕ → β) (X : β) (T : ℕ) :
    ((List.range T).map G).count X =
      (Finset.univ.filter (fun t : Fin T => G t.val = X)).card := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if G i = X then 1 else 0)]
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.sum_range_succ]
    simp [List.count_singleton]
theorem bitsOf_coinBlock (T B : ℕ) (ω : Fin (T * B) → Fin 2) (t : Fin T) :
    bitsOf (coinBlock T B ω t) = blk B t.val (bitsOf ω) := by
  apply List.ext_getElem
  · have ht := t.isLt
    simp only [bitsOf, List.length_ofFn, blk, List.length_take, List.length_drop]
    have : t.val * B + B ≤ T * B := by nlinarith
    omega
  · intro i h1 h2
    simp only [bitsOf, List.length_ofFn] at h1
    simp only [bitsOf, blk, List.getElem_ofFn, List.getElem_take, List.getElem_drop, coinBlock]
    rfl
theorem blocks_eq (T B : ℕ) (ω : Fin (T * B) → Fin 2) :
    blocks B T (bitsOf ω) = (List.range T).map fun t =>
      if h : t < T then bitsOf (coinBlock T B ω ⟨t, h⟩) else [] := by
  unfold blocks
  refine List.map_congr_left fun t ht => ?_
  have ht' := List.mem_range.1 ht
  rw [dif_pos ht', bitsOf_coinBlock]
theorem decT_prob (Co : CoreSk) (C c n r k : ℕ) (y : Finset (Fin n) → ℤ) (X : List Bool)
    (hcore : coinProb (fun ω : Fin (Co.N n r k) → Fin 2 =>
      Co.dec n r k (bitsOf ω) (coreVals Co n r k (bitsOf ω) y) ≠ X) ≤ 1 / 8)
    (η : ℝ) (hη : 0 < η) :
    coinProb (fun ω : Fin (nCopies ⌈1 / η⌉₊ * Co.N n r k) → Fin 2 =>
      decT Co (n, r, k, ⌈1 / η⌉₊, skT Co C c n r k ⌈1 / η⌉₊ (bitsOf ω) y) ≠ X) ≤ η := by
  classical
  set T := nCopies ⌈1 / η⌉₊ with hT
  set B := Co.N n r k with hB
  let A : (Fin B → Fin 2) → Prop := fun ω₀ =>
    Co.dec n r k (bitsOf ω₀) (coreVals Co n r k (bitsOf ω₀) y) ≠ X
  have hmaj := coinProb_majority_le_clog A hcore η hη
  have hsub : ∀ ω : Fin (T * B) → Fin 2,
      decT Co (n, r, k, ⌈1 / η⌉₊, skT Co C c n r k ⌈1 / η⌉₊ (bitsOf ω) y) ≠ X →
        T ≤ 2 * (Finset.univ.filter (fun t => A (coinBlock T B ω t))).card := by
    intro ω hne
    rw [decT_eq, blocks_eq, List.map_map] at hne
    set G : ℕ → List Bool := (fun ρ => Co.dec n r k ρ (coreVals Co n r k ρ y)) ∘
      (fun t => if h : t < T then bitsOf (coinBlock T B ω ⟨t, h⟩) else []) with hG
    have hcnt : ¬ T < 2 * ((List.range T).map G).count X := by
      intro hlt
      have hlen : ((List.range T).map G).length = T := by simp
      exact hne (maj_eq _ X (by rw [hlen]; exact hlt))
    rw [count_map_range] at hcnt
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin T))) (fun t : Fin T => G t.val = X)
    have hcongr : (Finset.univ.filter (fun t : Fin T => ¬ G t.val = X)) =
        Finset.univ.filter (fun t => A (coinBlock T B ω t)) := by
      refine Finset.filter_congr fun t _ => ?_
      simp only [hG, Function.comp_apply, dif_pos t.isLt, A]
    rw [hcongr, Finset.card_univ, Fintype.card_fin] at hsplit
    omega
  calc coinProb (fun ω : Fin (T * B) → Fin 2 =>
        decT Co (n, r, k, ⌈1 / η⌉₊, skT Co C c n r k ⌈1 / η⌉₊ (bitsOf ω) y) ≠ X)
      ≤ coinProb (fun ω : Fin (T * B) → Fin 2 =>
          T ≤ 2 * (Finset.univ.filter (fun t => A (coinBlock T B ω t))).card) :=
        coinProb_mono hsub
    _ = coinProb (fun ω' : Fin T → (Fin B → Fin 2) =>
          T ≤ 2 * (Finset.univ.filter (fun t => A (ω' t))).card) :=
        coinProb_comp_equiv (coinBlockEquiv (Fin 2) T B)
          (fun ω' : Fin T → (Fin B → Fin 2) => T ≤ 2 * (Finset.univ.filter (fun t => A (ω' t))).card)
    _ ≤ η := hmaj
end HypRecov.TOP

end
section
open PunctSketch
namespace HypRecov.TOP
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList frames encFramed ComputableInO)
def Wm (C₀ c₀ n r k : ℕ) : ℕ := C₀ * (n * r * k) * (Nat.size (n * r * k) + 1) ^ c₀
def Wst (C₀ c₀ Cp cp n r k m : ℕ) : ℕ :=
  2 * (nCopies m * (4 * Wm C₀ c₀ n r k + 3)) + 1 + phiP Cp cp n r k m
def Qb (C₀ c₀ Cp cp n r k m : ℕ) : ℕ :=
  (encParams n r k m).length + 4 * Wst C₀ c₀ Cp cp n r k m + 4 * (nCopies m * Wm C₀ c₀ n r k) +
    n * (2 * Nat.size n + 2) + 8 + phiP Cp cp n r k m
theorem PLb_Qb (C₀ c₀ Cp cp : ℕ) : PLb (Qb C₀ c₀ Cp cp) := by
  have hW : PLb (fun n r k _ => Wm C₀ c₀ n r k) := PLb.core C₀ c₀
  have hT : PLb (fun n r k m => (4 * Wm C₀ c₀ n r k + 3) * nCopies m) :=
    ((hW.const_mul 4).add (PLb.of_PLg (PLg.const 3))).mul_PLg PLg.nCopies
  have hT' : PLb (fun n r k m => Wm C₀ c₀ n r k * nCopies m) := hW.mul_PLg PLg.nCopies
  have hst : PLb (fun n r k m => Wst C₀ c₀ Cp cp n r k m) :=
    ((hT.const_mul 2).add (PLb.of_PLg (PLg.const 1))).add (PLb.phiP Cp cp) |>.mono
      (fun n r k m _ => by simp only [Wst]; rw [Nat.mul_comm (nCopies m)])
  have hn : PLb (fun n r k m => (n * r * k) * (2 * sz (n * r * k) m + 2)) :=
    PLb.w.mul_PLg (((PLg.const 2).mul PLg.ofSz).add (PLg.const 2))
  refine ((((((PLb.of_PLg PLg.encParams).add (hst.const_mul 4)).add (hT'.const_mul 4)).add hn).add
    (PLb.of_PLg (PLg.const 8))).add (PLb.phiP Cp cp)).mono (fun n r k m hv => ?_)
  simp only [Qb]
  have h1 : n * (2 * Nat.size n + 2) ≤ (n * r * k) * (2 * sz (n * r * k) m + 2) := by
    obtain ⟨a, -, -⟩ := hv.le_w
    have : Nat.size n ≤ sz (n * r * k) m := by
      have := Nat.size_le_size a; simp only [sz]; omega
    exact Nat.mul_le_mul a (by omega)
  rw [Nat.mul_comm (nCopies m) (Wm C₀ c₀ n r k)]
  omega
theorem length_encInit_le (n r k m : ℕ) {N : ℕ} (ω : Fin N → Fin 2) :
    (encInit n r k m (coinList ω)).length ≤ (encParams n r k m).length + 4 * N + 1 := by
  have e : encInit n r k m (coinList ω) = encParams n r k m ++ encCoinsF (coinList ω) := rfl
  rw [e, List.length_append]
  have := length_encCoinsF_le (coinList ω) (coinList_lt ω)
  rw [length_coinList] at this
  omega
theorem space_arith (K x y Q : ℕ) (hx : x ≤ Q) (hy : y ≤ Q) :
    K * (x + (y + x + 1) + 1) ≤ 3 * K * (Q + 1) := by
  have := Nat.mul_le_mul_left K (show x + (y + x + 1) + 1 ≤ 3 * (Q + 1) by omega)
  linarith
theorem upd_time_arith (Cu du L ℓ Q : ℕ) (hL : L ≤ Q) :
    Cu * (L + (2 * ℓ + 1) + 1) ^ du ≤ Cu * 2 ^ du * ((Q + 1) * (1 + ℓ)) ^ du := by
  have h1 : L + (2 * ℓ + 1) + 1 ≤ 2 * ((Q + 1) * (1 + ℓ)) := by nlinarith
  calc Cu * (L + (2 * ℓ + 1) + 1) ^ du ≤ Cu * (2 * ((Q + 1) * (1 + ℓ))) ^ du :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 du)
    _ = Cu * 2 ^ du * ((Q + 1) * (1 + ℓ)) ^ du := by rw [mul_pow]; ring
theorem theorem_1_1_of_certs (Co : CoreSk)
    (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (hsize : ∃ C₀ c₀ : ℕ, ∀ (n r k : ℕ) (ρ : List Bool), 2 ≤ r → r ≤ n → 2 ≤ k →
      Co.N n r k + ((Co.md n r k ρ).map fun q => Nat.size q + 1).sum ≤
        C₀ * (n * r * k) * (Nat.size (n * r * k) + 1) ^ c₀)
    (hprob : ∀ n r k : ℕ, 2 ≤ r → r ≤ n → 2 ≤ k → ∀ E : Finset (Finset (Fin n)),
      (∀ e ∈ E, e.card = r) → ∀ σ : List (Finset (Fin n) × ℤ), IsValidStream E (qid r k) σ →
        coinProb (fun ω : Fin (Co.N n r k) → Fin 2 =>
          Co.dec n r k (PR.bitsOf ω) (coreVals Co n r k (PR.bitsOf ω) (net σ)) ≠
            FIN.canonOut E k) ≤ 1 / 8)
    (hcerts : ∃ C c : ℕ, Certs Co C c) :
    ∃ (A : LinearSketch) (C c : ℕ), ∀ (n r k : ℕ) (η : ℝ), 2 ≤ r → r ≤ n → 2 ≤ k → 0 < η →
      η < 1 / 4 →
      SketchGuarantee A C c n r k (n * r * k) η (qid r k) (fun E out => IsCorrect E k out) := by
  obtain ⟨Cp, cp, ⟨di, hI⟩, ⟨ds, hS⟩, ⟨dd, hD⟩, hMo, hH⟩ := hcerts
  obtain ⟨C₀, c₀, hsz⟩ := hsize
  obtain ⟨Mi, Ki, hMi⟩ := machine_of_inO hI
  obtain ⟨Ms, Ks, hMs⟩ := machine_of_inO hS
  obtain ⟨Md, Kd, hMd⟩ := machine_of_inO hD
  obtain ⟨Mu, Cu, du, hMu⟩ := LS.streamUpdate (updModsG Co Cp cp) (LS_updModsG Co Cp cp hMo)
    (updHG Co Cp cp) (LS_updHG Co Cp cp hH)
  have hQ := PLb_Qb C₀ c₀ Cp cp
  obtain ⟨Ct1, ct1, hT1⟩ := PLb_time hQ (Ki * 2 ^ (di + 3)) (di + 1)
  obtain ⟨Ct2, ct2, hT2⟩ := PLb_time hQ (Ks * 2 ^ (ds + 3)) (ds + 1)
  obtain ⟨Ct3, ct3, hT3⟩ := PLb_time hQ (Kd * 2 ^ (dd + 3)) (dd + 1)
  obtain ⟨Ct4, ct4, hT4⟩ := PLb_time hQ (Cu * 2 ^ du) du
  obtain ⟨Cs1, cs1, hS1⟩ := PLb_space hQ (3 * Ki)
  obtain ⟨Cs2, cs2, hS2⟩ := PLb_space hQ (3 * Ks)
  obtain ⟨Cs3, cs3, hS3⟩ := PLb_space hQ (3 * Kd)
  obtain ⟨Cs4, cs4, hS4⟩ := PLb_space hQ Cu
  obtain ⟨Cs5, cs5, hS5⟩ := PLb_space hQ 1
  set CC := Ct1 + Ct2 + Ct3 + Ct4 + Cs1 + Cs2 + Cs3 + Cs4 + Cs5 with hCC
  set cc := ct1 + ct2 + ct3 + ct4 + cs1 + cs2 + cs3 + cs4 + cs5 with hcc
  refine ⟨⟨Mi, Mu, Ms, Md, fun n r k m => nCopies m * Co.N n r k, fun _ _ _ _ => 2⟩, CC, cc, ?_⟩
  intro n r k η hr hrn hk hη hη4
  have hv : Valid n r k := ⟨hr, hrn, hk⟩
  have hw := hv.w_pos
  have hT1 := hT1 n r k η hv hη hη4 0
  have hT2 := hT2 n r k η hv hη hη4 0
  have hT3 := hT3 n r k η hv hη hη4 0
  have hT4 := hT4 n r k η hv hη hη4
  have hS1 := hS1 n r k η hv hη hη4
  have hS2 := hS2 n r k η hv hη hη4
  have hS3 := hS3 n r k η hv hη hη4
  have hS4 := hS4 n r k η hv hη hη4
  have hS5 := hS5 n r k η hv hη hη4
  set m := ⌈1 / η⌉₊ with hm
  set w := n * r * k with hwdef
  have TB : ∀ ℓ Cx cx, Cx ≤ CC → cx ≤ cc → timeBudget Cx cx w η ℓ ≤ timeBudget CC cc w η ℓ :=
    fun ℓ Cx cx h1 h2 => timeBudget_mono hw hη hη4 ℓ h1 h2
  have SB : ∀ Cx cx, Cx ≤ CC → cx ≤ cc → spaceBudget Cx cx w η ≤ spaceBudget CC cc w η :=
    fun Cx cx h1 h2 => spaceBudget_mono hw hη hη4 h1 h2
  set Q := Qb C₀ c₀ Cp cp n r k m with hQdef
  have hWm : ∀ ρ, Co.N n r k + ((Co.md n r k ρ).map fun q => Nat.size q + 1).sum ≤ Wm C₀ c₀ n r k :=
    fun ρ => hsz n r k ρ hr hrn hk
  have hst : ∀ bits y, (skB Co Cp cp n r k m bits y).length ≤ Wst C₀ c₀ Cp cp n r k m :=
    fun bits y => length_skB_le Co hpos Cp cp n r k m bits y _ hWm
  have hNW : Co.N n r k ≤ Wm C₀ c₀ n r k := (Nat.le_add_right _ _).trans (hWm [])
  have hphi : phiP Cp cp n r k m ≤ Q := by simp only [hQdef, Qb]; omega
  have hWQ : Wst C₀ c₀ Cp cp n r k m ≤ Q := by simp only [hQdef, Qb]; omega
  have hdecrun : ∀ (bits : List Bool) (y : Finset (Fin n) → ℤ),
      SpikyCVP.RunsWithin Md (encDec n r k m (skB Co Cp cp n r k m bits y))
          (decT Co (n, r, k, m, skT Co Cp cp n r k m bits y)) (timeBudget CC cc w η 0) ∧
        SpaceWithin Md (encDec n r k m (skB Co Cp cp n r k m bits y)) (spaceBudget CC cc w η) := by
    intro bits y
    have h := hMd (n, r, k, m, skT Co Cp cp n r k m bits y)
    rw [encDecT_eq, ← skB_eq] at h
    have hin : (encDec n r k m (skB Co Cp cp n r k m bits y)).length ≤ Q := by
      have := hst bits y
      simp only [encDec, List.length_append, HypRecov.encBits, List.length_flatMap]
      have e : (HypRecov.encBits (skB Co Cp cp n r k m bits y)).length =
          2 * (skB Co Cp cp n r k m bits y).length + 1 := Turing.MultiTapeTM.length_frame _
      simp only [HypRecov.encBits, List.length_append, List.length_flatMap] at e
      simp only [hQdef, Qb]
      omega
    refine ⟨LS.runsWithin_mono h.1 ?_, LS.spaceWithin_mono h.2 ?_⟩
    · refine le_trans ?_ (hT3.trans (TB _ _ _ (by omega) (by omega)))
      exact time_arith Kd _ _ Q dd hin hphi
    · refine le_trans ?_ (hS3.trans (SB _ _ (by omega) (by omega)))
      exact space_arith Kd _ _ Q hin hphi
  refine ⟨by norm_num, fun ω y => skB Co Cp cp n r k m (PR.bitsOf ω) y, fun ω => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  ·
    intro y
    dsimp only
    refine le_trans ?_ (hS5.trans (SB _ _ (by omega) (by omega)))
    have := hst (PR.bitsOf ω) y
    omega
  ·
    have h := (hMi (n, r, k, m, coinList ω)).1
    rw [encInitT_eq] at h
    have e : encSt (initT Co Cp cp (n, r, k, m, coinList ω)) =
        skB Co Cp cp n r k m (PR.bitsOf ω) 0 := by rw [initT_eq]; rfl
    rw [e] at h
    refine LS.runsWithin_mono h ?_
    have hin : (encInit n r k m (coinList ω)).length ≤ Q := by
      have := length_encInit_le n r k m (N := nCopies m * Co.N n r k) ω
      have : nCopies m * Co.N n r k ≤ nCopies m * Wm C₀ c₀ n r k := Nat.mul_le_mul_left _ hNW
      simp only [hQdef, Qb]
      omega
    refine le_trans ?_ (hT1.trans (TB _ _ _ (by omega) (by omega)))
    exact time_arith Ki _ _ Q di hin hphi
  ·
    have h := (hMi (n, r, k, m, coinList ω)).2
    rw [encInitT_eq] at h
    refine LS.spaceWithin_mono h ?_
    have hin : (encInit n r k m (coinList ω)).length ≤ Q := by
      have := length_encInit_le n r k m (N := nCopies m * Co.N n r k) ω
      have : nCopies m * Co.N n r k ≤ nCopies m * Wm C₀ c₀ n r k := Nat.mul_le_mul_left _ hNW
      simp only [hQdef, Qb]
      omega
    refine le_trans ?_ (hS1.trans (SB _ _ (by omega) (by omega)))
    exact space_arith Ki _ _ Q hin hphi
  ·
    intro y B Δ hB
    dsimp only
    simp only [← hm]
    obtain ⟨hrun, hspace⟩ := hMu r k m (skB Co Cp cp n r k m (PR.bitsOf ω) y) B Δ
      (updModsG_pos Co hpos Cp cp n r k m _ y B Δ)
    rw [updHG_eq Co hpos Cp cp n r k m _ y B hB Δ] at hrun
    have hpre : (LS.updPrefix r k m (skB Co Cp cp n r k m (PR.bitsOf ω) y) B Δ).length ≤ Q := by
      rw [length_updPrefix]
      have := hst (PR.bitsOf ω) y
      have := length_encSet_le B
      simp only [hQdef, Qb]
      omega
    have hx : (encUpd r k m (skB Co Cp cp n r k m (PR.bitsOf ω) y) B Δ).length =
        (LS.updPrefix r k m (skB Co Cp cp n r k m (PR.bitsOf ω) y) B Δ).length +
          (2 * Nat.size Δ.natAbs + 1) := by
      rw [LS.encUpd_eq, List.length_append, Turing.MultiTapeTM.length_frame, Nat.size_eq_bits_len]
    refine ⟨LS.runsWithin_mono hrun ?_, LS.spaceWithin_mono hspace ?_⟩
    · refine le_trans ?_ ((hT4 (Nat.size Δ.natAbs)).trans
        (TB _ _ _ (by omega) (by omega)))
      rw [hx]
      exact upd_time_arith Cu du _ _ Q hpre
    · have := hS4.trans (SB _ _ (by omega) (by omega))
      have := Nat.mul_le_mul_left Cu (show (LS.updPrefix r k m (skB Co Cp cp n r k m
        (PR.bitsOf ω) y) B Δ).length + 1 ≤ Q + 1 by omega)
      omega
  ·
    intro y y'
    have h := hMs (n, r, k, m, skT Co Cp cp n r k m (PR.bitsOf ω) y,
      skT Co Cp cp n r k m (PR.bitsOf ω) y')
    rw [encSubT_eq, subT_eq Co hpos, ← skB_eq, ← skB_eq, ← skB_eq] at h
    have hin : (encSub n r k m (skB Co Cp cp n r k m (PR.bitsOf ω) y)
        (skB Co Cp cp n r k m (PR.bitsOf ω) y')).length ≤ Q := by
      have := hst (PR.bitsOf ω) y
      have := hst (PR.bitsOf ω) y'
      have e1 : ∀ s : List Bool, (HypRecov.encBits s).length = 2 * s.length + 1 :=
        fun s => Turing.MultiTapeTM.length_frame s
      simp only [encSub, List.length_append, e1]
      simp only [hQdef, Qb]
      omega
    refine ⟨LS.runsWithin_mono h.1 ?_, LS.spaceWithin_mono h.2 ?_⟩
    · refine le_trans ?_ (hT2.trans (TB _ _ _ (by omega) (by omega)))
      exact time_arith Ks _ _ Q ds hin hphi
    · have := hS2.trans (SB _ _ (by omega) (by omega))
      show Ks * (_ + (phiP Cp cp n r k m + _ + 1) + 1) ≤ _
      have := space_arith Ks _ _ Q hin hphi
      omega
  ·
    intro y
    exact ⟨_, hdecrun (PR.bitsOf ω) y⟩
  ·
    intro E hE σ hσ
    refine le_trans (PR.coinProb_mono fun ω hω => ?_)
      (decT_prob Co Cp cp n r k (net σ) (FIN.canonOut E k) (hprob n r k hr hrn hk E hE σ hσ) η hη)
    intro heq
    apply hω
    refine ⟨FIN.canonOut E k, ?_, FIN.canonOut_correct E k⟩
    have := (hdecrun (PR.bitsOf ω) (net σ)).1
    rw [heq] at this
    exact this
end HypRecov.TOP

end


