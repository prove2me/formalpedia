-- Prove2me | Definitions.hex_03.hex_43.Def_HRC_IMPL13
-- name    : HRC_IMPL13
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:13:03.095571+00:00
-- url     : https://prove2.me/theorems/03436c71-dbee-5204-a45c-f91a46d2c0ba
-- title:
--   Hypergraph recovery library, part IMPL13 (IMPL)
-- statement:
--   Part `HRC_IMPL13` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.FC.FinB1`: IMPL-FC / FinB1 — certificate of the residual registers `finRegsN`
--
--   - `Solutions.IMPL.FC.FinB2`: IMPL-FC / FinB2 — `finRegsN` certificate (nested maps over `range n`, `range L`, `range B`, `range D1`)
--
--   - `Solutions.IMPL.FC.FinB3`: IMPL-FC / FinB3 — certificate of the component labels `labelsOfL n F`
--
--   - `Solutions.IMPL.FC.FinB4`: IMPL-FC / FinB4 — certificate of the first-order final components `finCompN`
--
--   - `Solutions.IMPL.FC.CoinsS`: IMPL-FC / CoinsS — size classes (`Lg`, `Pl`, `Pp`, for ALL `n r k`) of the layout parameters
--
--   - `Solutions.IMPL.FC.FinB5`: IMPL-FC / FinB5 — Φ-shape bound of the final-forest measure `szF`
--
--   - `Solutions.IMPL.TOPC.Basic`: IMPL-TOPC / Basic — LS helpers for the TOP machine functions
--
--   - `Solutions.IMPL.FC.Coins1`: IMPL-FC / Coins1 — generic coin readers (compositional `PL` forms)
--
--   - `Solutions.IMPL.FC.Coins2`: IMPL-FC / Coins2 — seed cutting, colourings, K2 sample seeds (compositional `PL` forms)
--
--   - `Solutions.IMPL.FC.Coins`: IMPL-FC / Coins — Φ-shape certificates of the coin readers and layout parameters (FIN, K2)
--
--   - `Solutions.IMPL.FC.CoreN`: IMPL-FC / CoreN — `CORE.coreN` in Φ-shape (from the cache and oracle coin counts)
--
--   - `Solutions.IMPL.FC.CoreMd`: IMPL-FC / CoreMd — `CORE.coreMd` in Φ-shape
--
--   - `Solutions.IMPL.FC.K3`: IMPL-FC / K3 — the `k ≥ 3` decoder of a core run in first-order form (`decK3F`) and its certificate
--
--   - `Solutions.IMPL.FC.K3Cert`: IMPL-FC / K3Cert — Φ-shape certificate of the first-order `k ≥ 3` decoder `decK3F`
--
--   - `Solutions.IMPL.FC.K3Main`: IMPL-FC / K3Main — certificate of `decK3F` and of `CORE.decCore` (given the `k = 2` branch)
--
--   - `Solutions.IMPL.FC.K2Hyp`: IMPL-FC / K2Hyp — interface of the `k = 2` branch
--
--   - `Solutions.IMPL.FC.FinB6`: IMPL-FC / FinB6 — `FinDecCert` and `FinK2Cert` (hypothesis-free)
--
--   - `Solutions.IMPL.FC.CoreG1`: IMPL-FC / CoreG1 — the fragment value of one AGM register (first-order, residues)
--
--   - `Solutions.IMPL.FC.CoreG2`: IMPL-FC / CoreG2 — `SC` helpers on the fragment input `(n, r, k, ρ, i, A)` and the FIN fragment functional
--
--   - `Solutions.IMPL.FC.CoreG3`: IMPL-FC / CoreG3 — the k = 2 fragment functionals `CORE.k2G`
--
--   - `Solutions.IMPL.FC.CoreG`: IMPL-FC / CoreG — `CORE.coreG` in Φ-shape
--
--   - `Solutions.IMPL.FC.CoreGG`: IMPL-FC / CoreGG — the GUARDED fragment functionals `TOP.coreGG` (target `TOPC.HypG TOP.coreSkG`)
--
--   - `Solutions.IMPL.VO.Top`: IMPL-VO / Top — the oracle certificates in IMPL-FC's hypothesis forms (`Tq = coreTq n k`)
--
--   - `Solutions.IMPL.SYN.GCertA`: IMPL/SYN/GCertA — GF-instance component certificates of `gFullT` (all but the inner decoder)
--
--   It builds on the parts `HRC_IMPL10`, `HRC_IMPL11`, `HRC_IMPL12`, `HRC_IMPL9`, `HRC_TOP3`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_b8.hex_01.Def_HRC_IMPL10
import Definitions.hex_3e.hex_44.Def_HRC_IMPL11
import Definitions.hex_13.hex_29.Def_HRC_IMPL12
import Definitions.hex_25.hex_5a.Def_HRC_IMPL9
import Definitions.hex_c3.hex_02.Def_HRC_TOP3

section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption length_encPair encNat_apply)
open Turing.MultiTapeTM renaming encNat → tNat
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.AGM HypRecov.AGM HypRecov.GF
abbrev FCI := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (List (List Bool)) × List ℕ × List (List ℕ)
abbrev encFCI : FCI ↪ List Bool :=
  encPair tNat (encPair tNat (encPair tNat (encPair tNat (encPair tNat (encPair tNat
    (encPair encSeeds (encPair (encList tNat) (encList (encList tNat)))))))))
def rngM (m : ℕ) : ℕ := (m + 1) * (m.bits.length + 1)
def eB3 (s : ℕ) : ℕ := 5 * s + 7
def regB (n L B D1 s : ℕ) : ℕ :=
  (n + 1) * (2 * ((L + 1) * (2 * ((B + 1) * (2 * ((D1 + 1) * (2 * eB3 s + 1)) + 1)) + 1)) + 1)
def szR (y : FCI) : ℕ :=
  wG y.2.2.1 + y.2.1 + rngM y.2.1 + rngM y.2.2.2.1 + rngM y.2.2.2.2.1 + rngM y.2.2.2.2.2.1 +
    regB y.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 (tNat y.1).length
theorem ls_t3Sub : LS (fun q : ℕ × T3 × T3 => t3Sub q.1 q.2.1 q.2.2)
    (encPair tNat (encPair encT3 encT3)) encT3 := by
  have hp : LS (fun q : ℕ × T3 × T3 => pm q.1) (encPair tNat (encPair encT3 encT3)) tNat :=
    ls_pm.comp LS.fst
  have hx : LS (fun q : ℕ × T3 × T3 => q.2.1) (encPair tNat (encPair encT3 encT3)) encT3 :=
    LS.fst.comp LS.snd
  have hy : LS (fun q : ℕ × T3 × T3 => q.2.2) (encPair tNat (encPair encT3 encT3)) encT3 :=
    LS.snd.comp LS.snd
  exact (LS.mod' (LS.add' (LS.fst.comp hx) (LS.sub' hp (LS.mod' (LS.fst.comp hy) hp))) hp).prod
    ((LS.mod' (LS.add' (LS.fst.comp (LS.snd.comp hx))
      (LS.sub' hp (LS.mod' (LS.fst.comp (LS.snd.comp hy)) hp))) hp).prod
    (LS.mod' (LS.add' (LS.snd.comp (LS.snd.comp hx))
      (LS.sub' hp (LS.mod' (LS.snd.comp (LS.snd.comp hy)) hp))) hp))
theorem length_encNat_pm (p : ℕ) : (tNat (pm p)).length ≤ (tNat p).length + 1 := by
  unfold pm
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [encNat_apply]
  · rw [max_eq_left hp]; omega
theorem length_t3Sub_le (p : ℕ) (x y : T3) : (encT3 (t3Sub p x y)).length ≤ eB3 (tNat p).length := by
  have h := length_encT3_le (p := pm p) (x := t3Sub p x y)
    (le_of_lt (Nat.mod_lt _ (pm_pos p))) (le_of_lt (Nat.mod_lt _ (pm_pos p)))
    (le_of_lt (Nat.mod_lt _ (pm_pos p)))
  have := length_encNat_pm p
  unfold eB3; omega
abbrev Q := FCI × ℕ × ℕ × ℕ × ℕ
abbrev encQ : Q ↪ List Bool := encPair encFCI (encPair tNat (encPair tNat (encPair tNat tNat)))
def szQ (q : Q) : ℕ := szR q.1
theorem rng_le_szR_n (y : FCI) : rngM y.2.1 ≤ szR y := by unfold szR; omega
theorem entry_pl : PL szQ (fun q : Q => finEntry q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1
    q.1.2.2.2.2.2.1 q.1.2.2.2.2.2.2.1 q.1.2.2.2.2.2.2.2.1 q.1.2.2.2.2.2.2.2.2 q.2.1 q.2.2.1 q.2.2.2.1
    q.2.2.2.2) encQ encT3 := by
  have hy : PL szQ (fun q : Q => q.1) encQ encFCI := PL.fst' PL.id
  have hp : PL szQ (fun q : Q => q.1.1) encQ tNat := PL.fst' hy
  have hn : PL szQ (fun q : Q => q.1.2.1) encQ tNat := PL.fst' (PL.snd' hy)
  have hl : PL szQ (fun q : Q => q.1.2.2.1) encQ tNat := PL.fst' (PL.snd' (PL.snd' hy))
  have hL : PL szQ (fun q : Q => q.1.2.2.2.1) encQ tNat := PL.fst' (PL.snd' (PL.snd' (PL.snd' hy)))
  have hB : PL szQ (fun q : Q => q.1.2.2.2.2.1) encQ tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hy))))
  have hD1 : PL szQ (fun q : Q => q.1.2.2.2.2.2.1) encQ tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hy)))))
  have hs : PL szQ (fun q : Q => q.1.2.2.2.2.2.2.1) encQ encSeeds :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hy))))))
  have hv : PL szQ (fun q : Q => q.1.2.2.2.2.2.2.2.1) encQ (encList tNat) :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hy)))))))
  have hD : PL szQ (fun q : Q => q.1.2.2.2.2.2.2.2.2) encQ (encList (encList tNat)) :=
    PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hy)))))))
  have ha : PL szQ (fun q : Q => q.2.1) encQ tNat := PL.fst' (PL.snd' PL.id)
  have hφ : PL szQ (fun q : Q => q.2.2.1) encQ tNat := PL.fst' (PL.snd' (PL.snd' PL.id))
  have hρ : PL szQ (fun q : Q => q.2.2.2.1) encQ tNat := PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))
  have hj : PL szQ (fun q : Q => q.2.2.2.2) encQ tNat := PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id)))
  have hU : PL szQ (fun q : Q => List.range q.1.2.1) encQ (encList tNat) :=
    ALG.PL.range' hn fun q => by have := rng_le_szR_n q.1; unfold rngM at this; exact this
  have hsd : PL szQ (fun q : Q => seedAt q.1.2.2.2.2.2.2.1 q.2.2.1 q.2.2.2.1) encQ eB := seedAt_w hs hφ hρ
  have hm : PL szQ (fun q : Q => ((q.1.1, q.1.2.2.1, q.1.2.1, List.range q.1.2.1,
      seedAt q.1.2.2.2.2.2.2.1 q.2.2.1 q.2.2.2.1, q.2.1, q.2.2.2.2) : MI)) encQ encMI :=
    hp.prod (hl.prod (hn.prod (hU.prod (hsd.prod (ha.prod hj)))))
  have hw : PL (fun r : Q × ℕ × ℕ => szQ r.1) (fun r => FIN.cntD r.1.1.2.2.2.2.2.2.2.2 r.2.1 r.2.2)
      (encPair encQ (encPair tNat tNat)) tNat := by
    have hDr : PL (fun r : Q × ℕ × ℕ => szQ r.1) (fun r => r.1.1.2.2.2.2.2.2.2.2)
        (encPair encQ (encPair tNat tNat)) (encList (encList tNat)) :=
      hD.comp_le (PL.fst' PL.id) fun _ => le_rfl
    have ht : PL (fun s : (Q × ℕ × ℕ) × List ℕ => szQ s.1.1)
        (fun s => s.2.contains s.1.2.1 && s.2.contains s.1.2.2)
        (encPair (encPair encQ (encPair tNat tNat)) (encList tNat)) encBool :=
      ALG.PL.and' (ALG.PL.contains' (PL.snd' PL.id) (PL.fst' (PL.snd' (PL.fst' PL.id))))
        (ALG.PL.contains' (PL.snd' PL.id) (PL.snd' (PL.snd' (PL.fst' PL.id))))
    exact ALG.PL.countW hDr ht
  have hmeas := measIncN_w (Z := Q) (encZ := encQ) (w := fun q u v => FIN.cntD q.1.2.2.2.2.2.2.2.2 u v)
    szQ hm hw (fun q => by unfold ΦM szQ szR; dsimp only; omega)
  have hidx : PL szQ (fun q : Q => CORE.fIdx q.1.2.2.2.1 q.1.2.2.2.2.1 q.1.2.2.2.2.2.1 q.2.1 q.2.2.1
      q.2.2.2.1 q.2.2.2.2 0) encQ tNat := by
    unfold CORE.fIdx
    exact ALG.PL.natAdd' (ALG.PL.natMul' (ALG.PL.natAdd' (ALG.PL.natMul' (ALG.PL.natAdd'
      (ALG.PL.natMul' (ALG.PL.natAdd' (ALG.PL.natMul' ha hL) hφ) hB) hρ) hD1) hj) (PL.const 3))
      (PL.const 0)
  have hg0 : PL szQ (fun q : Q => q.1.2.2.2.2.2.2.2.1.getD (CORE.fIdx q.1.2.2.2.1 q.1.2.2.2.2.1
      q.1.2.2.2.2.2.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 0) 0) encQ tNat :=
    PL.ls (f := fun r : List ℕ × ℕ => r.1.getD r.2 0) (K2.getD_ls 0) (hv.prod hidx)
  have hg1 : PL szQ (fun q : Q => q.1.2.2.2.2.2.2.2.1.getD (CORE.fIdx q.1.2.2.2.1 q.1.2.2.2.2.1
      q.1.2.2.2.2.2.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 0 + 1) 0) encQ tNat :=
    PL.ls (f := fun r : List ℕ × ℕ => r.1.getD r.2 0) (K2.getD_ls 0)
      (hv.prod (ALG.PL.natAdd' hidx (PL.const 1)))
  have hg2 : PL szQ (fun q : Q => q.1.2.2.2.2.2.2.2.1.getD (CORE.fIdx q.1.2.2.2.1 q.1.2.2.2.2.1
      q.1.2.2.2.2.2.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 0 + 2) 0) encQ tNat :=
    PL.ls (f := fun r : List ℕ × ℕ => r.1.getD r.2 0) (K2.getD_ls 0)
      (hv.prod (ALG.PL.natAdd' hidx (PL.const 2)))
  have htri := hg0.prod (hg1.prod hg2)
  have h := PL.ls (f := fun q : ℕ × T3 × T3 => t3Sub q.1 q.2.1 q.2.2) ls_t3Sub (hp.prod (htri.prod hmeas))
  exact h
theorem len_mapRange {B : Type} (encB : B ↪ List Bool) (m b : ℕ) (f : ℕ → B)
    (hb : ∀ i, (encB (f i)).length ≤ b) :
    (encList encB ((List.range m).map f)).length ≤ (m + 1) * (2 * b + 1) := by
  have h := Turing.MultiTapeTM.length_encList_le encB ((List.range m).map f) (b := b) (fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hb i)
  rw [List.length_map, List.length_range] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.le_succ m))
theorem PL.mapRange {Y B : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {encB : B ↪ List Bool}
    {m : Y → ℕ} {f : Y → ℕ → B} (b : Y → ℕ)
    (hm : PL sz m encY tNat) (hr : ∀ y, (m y + 1) * ((m y).bits.length + 1) ≤ sz y)
    (hf : PL (fun q : Y × ℕ => sz q.1) (fun q => f q.1 q.2) (encPair encY tNat) encB)
    (hb : ∀ y i, (encB (f y i)).length ≤ b y) (hsz : ∀ y, (m y + 1) * (2 * b y + 1) ≤ sz y) :
    PL sz (fun y => (List.range (m y)).map (f y)) encY (encList encB) :=
  ALG.PL.mapW (ALG.PL.range' hm hr) hf ⟨1, fun y => by
    have h1 := len_mapRange encB (m y) (b y) (f y) (hb y)
    have h2 := hsz y
    omega⟩
theorem le_lvl (X b : ℕ) : b ≤ (X + 1) * (2 * b + 1) := by nlinarith
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption length_encPair encNat_apply)
open Turing.MultiTapeTM renaming encNat → tNat
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.AGM HypRecov.AGM HypRecov.GF
def fE (y : FCI) (a φ ρ j : ℕ) : T3 := finEntry y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
    y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2 a φ ρ j
def lv3 (y : FCI) (a φ ρ : ℕ) : List T3 := (List.range y.2.2.2.2.2.1).map (fE y a φ ρ)
def lv2 (y : FCI) (a φ : ℕ) : List (List T3) := (List.range y.2.2.2.2.1).map fun ρ => lv3 y a φ ρ
def lv1 (y : FCI) (a : ℕ) : RegsN := (List.range y.2.2.2.1).map fun φ => lv2 y a φ
theorem finRegsN_eq (y : FCI) : finRegsN y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
    y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2 = (List.range y.2.1).map (lv1 y) := rfl
def bb3 (D1 s : ℕ) : ℕ := (D1 + 1) * (2 * eB3 s + 1)
def bb2 (B D1 s : ℕ) : ℕ := (B + 1) * (2 * bb3 D1 s + 1)
def bb1 (L B D1 s : ℕ) : ℕ := (L + 1) * (2 * bb2 B D1 s + 1)
theorem regB_eq (n L B D1 s : ℕ) : regB n L B D1 s = (n + 1) * (2 * bb1 L B D1 s + 1) := rfl
theorem bb_chain (y : FCI) :
    bb3 y.2.2.2.2.2.1 (tNat y.1).length ≤ szR y ∧
    bb2 y.2.2.2.2.1 y.2.2.2.2.2.1 (tNat y.1).length ≤ szR y ∧
    bb1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 (tNat y.1).length ≤ szR y ∧
    regB y.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 (tNat y.1).length ≤ szR y := by
  have h0 : regB y.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 (tNat y.1).length ≤ szR y := by
    unfold szR; omega
  have h1 := le_lvl y.2.1 (bb1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 (tNat y.1).length)
  have h2 := le_lvl y.2.2.2.1 (bb2 y.2.2.2.2.1 y.2.2.2.2.2.1 (tNat y.1).length)
  have h3 := le_lvl y.2.2.2.2.1 (bb3 y.2.2.2.2.2.1 (tNat y.1).length)
  rw [regB_eq] at h0
  unfold bb1 at h1 h0 ⊢
  unfold bb2 at h2 h1 h0 ⊢
  refine ⟨by omega, by omega, by omega, by rw [regB_eq]; unfold bb1 bb2; omega⟩
abbrev RY1 := FCI × ℕ
abbrev RY2 := RY1 × ℕ
abbrev RY3 := RY2 × ℕ
abbrev eY1 : RY1 ↪ List Bool := encPair encFCI tNat
abbrev eY2 : RY2 ↪ List Bool := encPair eY1 tNat
abbrev eY3 : RY3 ↪ List Bool := encPair eY2 tNat
theorem lv3_pl : PL (fun r : RY3 => szR r.1.1.1) (fun r => lv3 r.1.1.1 r.1.1.2 r.1.2 r.2) eY3
    (encList encT3) := by
  have hg : PL (fun q : RY3 × ℕ => szR q.1.1.1.1) (fun q : RY3 × ℕ => ((q.1.1.1.1, q.1.1.1.2, q.1.1.2, q.1.2, q.2) : Q))
      (encPair eY3 tNat) encQ :=
    (PL.fst' (PL.fst' (PL.fst' (PL.fst' PL.id)))).prod ((PL.snd' (PL.fst' (PL.fst' (PL.fst' PL.id)))).prod
      ((PL.snd' (PL.fst' (PL.fst' PL.id))).prod ((PL.snd' (PL.fst' PL.id)).prod (PL.snd' PL.id))))
  have he : PL szQ (fun q : Q => fE q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) encQ encT3 := entry_pl
  have hf : PL (fun q : RY3 × ℕ => szR q.1.1.1.1) (fun q : RY3 × ℕ => fE q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair eY3 tNat) encT3 :=
    PL.comp_le (sz' := szQ) (f := fun q : Q => fE q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (g := fun q : RY3 × ℕ => ((q.1.1.1.1, q.1.1.1.2, q.1.1.2, q.1.2, q.2) : Q)) he hg (fun _ => le_refl _)
  have hm : PL (fun r : RY3 => szR r.1.1.1) (fun r : RY3 => r.1.1.1.2.2.2.2.2.1) eY3 tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.fst' (PL.fst' (PL.fst' PL.id))))))))
  have h := PL.mapRange (m := fun r : RY3 => r.1.1.1.2.2.2.2.2.1)
    (f := fun (r : RY3) (j : ℕ) => fE r.1.1.1 r.1.1.2 r.1.2 r.2 j)
    (b := fun r : RY3 => eB3 (tNat r.1.1.1.1).length) hm
    (fun r => by have : rngM r.1.1.1.2.2.2.2.2.1 ≤ szR r.1.1.1 := by unfold szR; omega
                 unfold rngM at this; exact this)
    hf (fun r j => by unfold fE; exact length_t3Sub_le _ _ _)
    (fun r => (bb_chain r.1.1.1).1)
  exact h
theorem lv2_pl : PL (fun r : RY2 => szR r.1.1) (fun r => lv2 r.1.1 r.1.2 r.2) eY2
    (encList (encList encT3)) := by
  have hm : PL (fun r : RY2 => szR r.1.1) (fun r : RY2 => r.1.1.2.2.2.2.1) eY2 tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.fst' (PL.fst' PL.id))))))
  have h := PL.mapRange (m := fun r : RY2 => r.1.1.2.2.2.2.1)
    (f := fun (r : RY2) (ρ : ℕ) => lv3 r.1.1 r.1.2 r.2 ρ) (b := fun r : RY2 => bb3 r.1.1.2.2.2.2.2.1 (tNat r.1.1.1).length) hm
    (fun r => by have : rngM r.1.1.2.2.2.2.1 ≤ szR r.1.1 := by unfold szR; omega
                 unfold rngM at this; exact this)
    lv3_pl (fun r ρ => len_mapRange _ _ _ _ fun j => by unfold fE; exact length_t3Sub_le _ _ _)
    (fun r => (bb_chain r.1.1).2.1)
  exact h
theorem lv1_pl : PL (fun r : RY1 => szR r.1) (fun r => lv1 r.1 r.2) eY1 encRegs := by
  have hm : PL (fun r : RY1 => szR r.1) (fun r : RY1 => r.1.2.2.2.1) eY1 tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.fst' PL.id))))
  have h := PL.mapRange (m := fun r : RY1 => r.1.2.2.2.1)
    (f := fun (r : RY1) (φ : ℕ) => lv2 r.1 r.2 φ) (b := fun r : RY1 => bb2 r.1.2.2.2.2.1 r.1.2.2.2.2.2.1 (tNat r.1.1).length) hm
    (fun r => by have : rngM r.1.2.2.2.1 ≤ szR r.1 := by unfold szR; omega
                 unfold rngM at this; exact this)
    lv2_pl (fun r φ => len_mapRange _ _ _ _ fun ρ => len_mapRange _ _ _ _ fun j => by unfold fE; exact length_t3Sub_le _ _ _)
    (fun r => (bb_chain r.1).2.2.1)
  exact h
theorem finRegsN_pl : PL szR (fun y : FCI => finRegsN y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
    y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2) encFCI (encList encRegs) := by
  have hm : PL szR (fun y : FCI => y.2.1) encFCI tNat := PL.fst' (PL.snd' PL.id)
  have h := PL.mapRange (m := fun y : FCI => y.2.1) (f := fun (y : FCI) (a : ℕ) => lv1 y a)
    (b := fun y : FCI => bb1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 (tNat y.1).length) hm
    (fun y => by have : rngM y.2.1 ≤ szR y := by unfold szR; omega
                 unfold rngM at this; exact this)
    lv1_pl (fun y a => len_mapRange _ _ _ _ fun φ => len_mapRange _ _ _ _ fun ρ =>
      len_mapRange _ _ _ _ fun j => by unfold fE; exact length_t3Sub_le _ _ _)
    (fun y => by have := (bb_chain y).2.2.2; rw [regB_eq] at this; exact this)
  exact h.congr fun y => (finRegsN_eq y).symm
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption length_encPair encNat_apply)
open Turing.MultiTapeTM renaming encNat → tNat
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.AGM HypRecov.AGM
abbrev LY := ℕ × List (ℕ × ℕ)
abbrev eLY : LY ↪ List Bool := encPair tNat (encList encE)
def szL (q : LY) : ℕ := 3 * rngM q.1 + 1
theorem PL.mapRange' {Y B : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {encB : B ↪ List Bool}
    {m : Y → ℕ} {f : Y → ℕ → B} (b : Y → ℕ)
    (hm : PL sz m encY tNat) (hr : ∀ y, (m y + 1) * ((m y).bits.length + 1) ≤ sz y)
    (hf : PL (fun q : Y × ℕ => sz q.1) (fun q => f q.1 q.2) (encPair encY tNat) encB)
    (hb : ∀ y i, i < m y → (encB (f y i)).length ≤ b y) (hsz : ∀ y, (m y + 1) * (2 * b y + 1) ≤ sz y) :
    PL sz (fun y => (List.range (m y)).map (f y)) encY (encList encB) :=
  ALG.PL.mapW (ALG.PL.range' hm hr) hf ⟨1, fun y => by
    have h1 := Turing.MultiTapeTM.length_encList_le encB ((List.range (m y)).map (f y)) (b := b y)
      (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact hb y i (List.mem_range.1 hi))
    rw [List.length_map, List.length_range] at h1
    have h2 := hsz y
    have h3 : m y * (2 * b y + 1) ≤ (m y + 1) * (2 * b y + 1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega⟩
def findIn (n : ℕ) (R : List ℕ) (v : ℕ) : ℕ := ((List.range n).find? (fun u => R.contains u)).getD v
theorem find?_eq_findSome {α : Type} (p : α → Bool) (l : List α) :
    l.find? p = l.findSome? (fun a => if p a then some a else none) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]
abbrev FW := ℕ × List ℕ × ℕ
abbrev eFW : FW ↪ List Bool := encPair tNat (encPair (encList tNat) tNat)
theorem findIn_pl : PL (fun w : FW => rngM w.1) (fun w => findIn w.1 w.2.1 w.2.2) eFW tNat := by
  have hn : PL (fun w : FW => rngM w.1) (fun w : FW => w.1) eFW tNat := PL.fst' PL.id
  have hv : PL (fun w : FW => rngM w.1) (fun w : FW => w.2.2) eFW tNat := PL.snd' (PL.snd' PL.id)
  have hr : PL (fun w : FW => rngM w.1) (fun w : FW => List.range w.1) eFW (encList tNat) :=
    ALG.PL.range' hn (fun w => le_refl _)
  have ht : PL (fun q : FW × ℕ => rngM q.1.1) (fun q => if q.1.2.1.contains q.2 then some q.2 else none)
      (encPair eFW tNat) (encOption tNat) :=
    PL.ite (ALG.PL.contains' (PL.fst' (PL.snd' (PL.fst' PL.id))) (PL.snd' PL.id))
      (ALG.PL.some' (PL.snd' PL.id)) (PL.const none)
  have hfs := ALG.PL.findSomeW (list := fun w : FW => List.range w.1)
    (f := fun w u => if w.2.1.contains u then some u else none) hr ht
  have h := PL.ite (ALG.PL.isSome' hfs) (ALG.PL.getD' 0 hfs) hv
  refine h.congr fun w => ?_
  unfold findIn
  rw [find?_eq_findSome]
  rcases (List.range w.1).findSome? (fun u => if w.2.1.contains u then some u else none) with _ | x <;> rfl
theorem adjF_eq (F : List (ℕ × ℕ)) (x y : ℕ) : adjF F x y = (!decide (x = y) && F.any (fun e =>
    (decide (e.1 = x) && decide (e.2 = y)) || (decide (e.1 = y) && decide (e.2 = x)))) := by
  simp only [adjF, FIN.fAdjB, bne, beq_eq_decide]
abbrev TA := (LY × ℕ) × ℕ × ℕ
theorem adjF_pl : ALG.AdjC (fun q : LY × ℕ => szL q.1) (encPair eLY tNat) (fun q x y => adjF q.1.2 x y) := by
  have hx : PL (fun q : TA => szL q.1.1) (fun q : TA => q.2.1) (encPair (encPair eLY tNat) (encPair tNat tNat))
    tNat := PL.fst' (PL.snd' PL.id)
  have hy : PL (fun q : TA => szL q.1.1) (fun q : TA => q.2.2) (encPair (encPair eLY tNat) (encPair tNat tNat))
    tNat := PL.snd' (PL.snd' PL.id)
  have hF : PL (fun q : TA => szL q.1.1) (fun q : TA => q.1.1.2) (encPair (encPair eLY tNat) (encPair tNat tNat))
    (encList encE) := PL.snd' (PL.fst' (PL.fst' PL.id))
  have ht : PL (fun s : TA × (ℕ × ℕ) => szL s.1.1.1) (fun s => (decide (s.2.1 = s.1.2.1) && decide (s.2.2 = s.1.2.2)) ||
      (decide (s.2.1 = s.1.2.2) && decide (s.2.2 = s.1.2.1)))
      (encPair (encPair (encPair eLY tNat) (encPair tNat tNat)) encE) encBool := by
    have e1 : PL (fun s : TA × (ℕ × ℕ) => szL s.1.1.1) (fun s => s.2.1)
      (encPair (encPair (encPair eLY tNat) (encPair tNat tNat)) encE) tNat := PL.fst' (PL.snd' PL.id)
    have e2 : PL (fun s : TA × (ℕ × ℕ) => szL s.1.1.1) (fun s => s.2.2)
      (encPair (encPair (encPair eLY tNat) (encPair tNat tNat)) encE) tNat := PL.snd' (PL.snd' PL.id)
    have x1 : PL (fun s : TA × (ℕ × ℕ) => szL s.1.1.1) (fun s => s.1.2.1)
      (encPair (encPair (encPair eLY tNat) (encPair tNat tNat)) encE) tNat := PL.fst' (PL.snd' (PL.fst' PL.id))
    have y1 : PL (fun s : TA × (ℕ × ℕ) => szL s.1.1.1) (fun s => s.1.2.2)
      (encPair (encPair (encPair eLY tNat) (encPair tNat tNat)) encE) tNat := PL.snd' (PL.snd' (PL.fst' PL.id))
    exact ALG.PL.or' (ALG.PL.and' (ALG.PL.natEq' e1 x1) (ALG.PL.natEq' e2 y1))
      (ALG.PL.and' (ALG.PL.natEq' e1 y1) (ALG.PL.natEq' e2 x1))
  have h := ALG.PL.and' (ALG.PL.not' (ALG.PL.natEq' hx hy)) (ALG.PL.anyW (t := fun (q : TA) (e : ℕ × ℕ) => (decide (e.1 = q.2.1) && decide (e.2 = q.2.2)) ||
      (decide (e.1 = q.2.2) && decide (e.2 = q.2.1))) hF ht)
  exact h.congr fun q => (adjF_eq _ _ _).symm
theorem findIn_le (n : ℕ) (R : List ℕ) (v : ℕ) (hv : v < n) : findIn n R v ≤ n := by
  unfold findIn
  rcases h : (List.range n).find? (fun u => R.contains u) with _ | u
  · simp only [Option.getD_none]; omega
  · have := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]; omega
theorem labelsOfL_pl : PL szL (fun q : LY => labelsOfL q.1 q.2) eLY (encList tNat) := by
  have hn1 : PL (fun q : LY × ℕ => szL q.1) (fun q : LY × ℕ => q.1.1) (encPair eLY tNat) tNat :=
    PL.fst' (PL.fst' PL.id)
  have hv1 : PL (fun q : LY × ℕ => szL q.1) (fun q : LY × ℕ => q.2) (encPair eLY tNat) tNat := PL.snd' PL.id
  have hreach := ALG.PL.reachW (nF := fun q : LY × ℕ => q.1.1) (adj := fun q x y => adjF q.1.2 x y)
    (av := fun _ _ => false) (z := fun q : LY × ℕ => q.2) hn1 hv1 adjF_pl (PL.const false)
    (fun q => by unfold szL rngM; omega)
  have hg : PL (fun q : LY × ℕ => szL q.1)
      (fun q : LY × ℕ => ((q.1.1, ALG.reachL q.1.1 (adjF q.1.2) (fun _ => false) q.2, q.2) : FW))
      (encPair eLY tNat) eFW := hn1.prod (hreach.prod hv1)
  have hf : PL (fun q : LY × ℕ => szL q.1)
      (fun q : LY × ℕ => findIn q.1.1 (ALG.reachL q.1.1 (adjF q.1.2) (fun _ => false) q.2) q.2)
      (encPair eLY tNat) tNat :=
    PL.comp_le (sz' := fun w : FW => rngM w.1) (f := fun w : FW => findIn w.1 w.2.1 w.2.2)
      (g := fun q : LY × ℕ => ((q.1.1, ALG.reachL q.1.1 (adjF q.1.2) (fun _ => false) q.2, q.2) : FW))
      findIn_pl hg (fun q => by unfold szL; dsimp only; omega)
  have hm : PL szL (fun q : LY => q.1) eLY tNat := PL.fst' PL.id
  have h := PL.mapRange' (m := fun q : LY => q.1)
    (f := fun (q : LY) (v : ℕ) => findIn q.1 (ALG.reachL q.1 (adjF q.2) (fun _ => false) v) v)
    (b := fun q : LY => (tNat q.1).length) hm (fun q => by unfold szL rngM; omega) hf
    (fun q i hi => by
      rw [encNat_apply, encNat_apply]
      exact FLOW.length_bits_le_of_le' (findIn_le _ _ _ hi))
    (fun q => by
      unfold szL rngM
      rw [encNat_apply]
      have : (q.1 + 1) * (2 * q.1.bits.length + 1) ≤ 2 * ((q.1 + 1) * (q.1.bits.length + 1)) := by
        nlinarith
      omega)
  exact h
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption length_encPair encNat_apply)
open Turing.MultiTapeTM renaming encNat → tNat
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.AGM HypRecov.AGM
def szF (y : FCI) : ℕ :=
  szR y + ΦFD (y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, List.range y.2.1, [], []) + 3 * rngM y.2.1 + 1
theorem ΦFD_eq (p n l L B : ℕ) (U : List ℕ) (s : List (List (List Bool))) (r : List RegsN) :
    ΦFD (p, n, l, L, B, U, s, r) = ΦFD (p, n, l, L, B, U, [], []) := rfl
def fdIn (y : FCI) : FD :=
  (y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, List.range y.2.1, y.2.2.2.2.2.2.1,
    finRegsN y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.1
      y.2.2.2.2.2.2.2.2)
theorem fdIn_pl : PL szF fdIn encFCI encFD := by
  have hp : PL szF (fun y : FCI => y.1) encFCI tNat := PL.fst' PL.id
  have hn : PL szF (fun y : FCI => y.2.1) encFCI tNat := PL.fst' (PL.snd' PL.id)
  have hl : PL szF (fun y : FCI => y.2.2.1) encFCI tNat := PL.fst' (PL.snd' (PL.snd' PL.id))
  have hL : PL szF (fun y : FCI => y.2.2.2.1) encFCI tNat := PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))
  have hB : PL szF (fun y : FCI => y.2.2.2.2.1) encFCI tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))
  have hs : PL szF (fun y : FCI => y.2.2.2.2.2.2.1) encFCI encSeeds :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))))
  have hU : PL szF (fun y : FCI => List.range y.2.1) encFCI (encList tNat) :=
    ALG.PL.range' hn (fun y => by
      have : rngM y.2.1 ≤ szF y := by unfold szF; omega
      unfold rngM at this; exact this)
  have hR : PL szF (fun y : FCI => finRegsN y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
      y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2) encFCI (encList encRegs) :=
    PL.comp_le (sz' := szR) (g := fun y : FCI => y) finRegsN_pl PL.id (fun y => by unfold szF; omega)
  exact hp.prod (hn.prod (hl.prod (hL.prod (hB.prod (hU.prod (hs.prod hR))))))
theorem szL_le (y : FCI) (F : List (ℕ × ℕ)) : szL (y.2.1, F) ≤ szF y := by
  show 3 * rngM y.2.1 + 1 ≤ szF y
  unfold szF; omega
theorem finCompN_pl : PL szF (fun y : FCI => finCompN y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
    y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2) encFCI (encList tNat) := by
  have hF : PL szF (fun y : FCI => forestDecodeN (fdIn y).1 (fdIn y).2.1 (fdIn y).2.2.1 (fdIn y).2.2.2.1
      (fdIn y).2.2.2.2.1 (fdIn y).2.2.2.2.2.1 (fdIn y).2.2.2.2.2.2.1 (fdIn y).2.2.2.2.2.2.2) encFCI
      (encList encE) :=
    PL.comp_le (sz' := ΦFD) (f := fun x : FD => forestDecodeN x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
      x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2) (g := fdIn) forestDecodeN_pl fdIn_pl (fun y => by
        unfold fdIn; rw [ΦFD_eq]; unfold szF; omega)
  have hn : PL szF (fun y : FCI => y.2.1) encFCI tNat := PL.fst' (PL.snd' PL.id)
  have h : PL szF (fun y : FCI => labelsOfL y.2.1 (forestDecodeN (fdIn y).1 (fdIn y).2.1 (fdIn y).2.2.1
      (fdIn y).2.2.2.1 (fdIn y).2.2.2.2.1 (fdIn y).2.2.2.2.2.1 (fdIn y).2.2.2.2.2.2.1 (fdIn y).2.2.2.2.2.2.2))
      encFCI (encList tNat) :=
    PL.comp_le (sz' := szL) (f := fun q : LY => labelsOfL q.1 q.2)
      (g := fun y : FCI => ((y.2.1, forestDecodeN (fdIn y).1 (fdIn y).2.1 (fdIn y).2.2.1
        (fdIn y).2.2.2.1 (fdIn y).2.2.2.2.1 (fdIn y).2.2.2.2.2.1 (fdIn y).2.2.2.2.2.2.1 (fdIn y).2.2.2.2.2.2.2) : LY))
      labelsOfL_pl (hn.prod hF) (fun y => szL_le y _)
  exact h
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open HypRecov.IMPL HypRecov.GF HypRecov.AGM HypRecov.CORE
theorem Lg.toPp {f : ℕ → ℕ → ℕ → ℕ} (h : Lg f) : Pp f := Pp.of_Pl (Pl.of_Lg h)
theorem Lg.rng {f : ℕ → ℕ → ℕ → ℕ} (h : Lg f) : Lg (fun n r k => (f n r k + 1) * (Nat.size (f n r k) + 1)) :=
  ((h.add (Lg.const 1)).mul (h.add (Lg.const 1))).mono fun n r k =>
    Nat.mul_le_mul le_rfl (by have := size_le_self (f n r k); omega)
theorem Pl.rng {f : ℕ → ℕ → ℕ → ℕ} (h : Pl f) : Pl (fun n r k => (f n r k + 1) * (Nat.size (f n r k) + 1)) :=
  (h.add (Pl.const 1)).mul_Lg (((Pp.of_Pl h).size).add (Lg.const 1))
theorem pow2_log_le (x : ℕ) : 2 ^ Nat.log 2 x ≤ x + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 hx); omega
theorem finP_le (P0 n F : ℕ) : FIN.finP P0 n F ≤ 2 ^ 42 * (P0 + FIN.finX0 n F + 1) ^ 2 := by
  unfold FIN.finP FIN.finE
  have h := pow2_log_le (P0 + FIN.finX0 n F)
  rw [pow_add, pow_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (by rw [← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left h 2)
theorem two_pow_size_le (r : ℕ) : 2 ^ Nat.size r ≤ 2 * r + 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hs : 0 < Nat.size r := Nat.size_pos.2 hr
    have := Nat.lt_size.1 (show Nat.size r - 1 < Nat.size r by omega)
    have e : 2 ^ Nat.size r = 2 * 2 ^ (Nat.size r - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
theorem agmL_Lg : Lg (fun n _ _ => agmL n) :=
  (Pp.n.log.add (Lg.const 1)).mono fun _ _ _ => le_rfl
theorem agmL_le (n : ℕ) : agmL n ≤ n + 1 := by
  unfold agmL; have := Nat.log_le_self 2 n; omega
theorem E1_Lg : Lg (fun n _ _ => Nat.log 2 (4 * (n * n)) + 1) :=
  (((Pp.const 4).mul (Pp.n.mul Pp.n)).log.add (Lg.const 1)).mono fun _ _ _ => le_rfl
theorem d_Lg : Lg (fun n _ _ => d (agmLevel n)) :=
  ((E1_Lg.mul (Lg.const 3)).add (Lg.const 3)).mono fun n _ _ => by
    have := d_gfLevel_le (Nat.log 2 (4 * (n * n)) + 1)
    unfold agmLevel; omega
theorem wG_Lg : Lg (fun n _ _ => wG (agmLevel n)) :=
  (((Lg.const 3).mul d_Lg).add (Lg.const 1)).mono fun _ _ _ => le_rfl
theorem finB_Lg : Lg (fun n _ _ => finB n) :=
  (((Lg.const 8).mul agmL_Lg).add (Lg.const 28)).mono fun _ _ _ => le_rfl
theorem finD1_Lg : Lg (fun n _ _ => finD1 n) := (d_Lg.add (Lg.const 1)).mono fun _ _ _ => le_rfl
theorem finP0_Pp : Pp (fun n r _ => finP0 n r) :=
  (((((((Pp.const 256).mul (Pp.n.add (Pp.const 1))).mul (Pp.n.pow 3)).mul finB_Lg.toPp).mul
    finD1_Lg.toPp).add (Pp.n.mul Pp.n)).add Pp.r |>.add (Pp.const 1)).mono fun n r _ => by
    unfold finP0
    have := agmL_le n
    have h1 := Nat.mul_le_mul_left 256 this
    have h2 := Nat.mul_le_mul_right (n ^ 3) h1
    have h3 := Nat.mul_le_mul_right (finB n) h2
    have h4 := Nat.mul_le_mul_right (finD1 n) h3
    simp only [Nat.mul_assoc] at h4 ⊢
    omega
theorem finX0_Pp {F : ℕ → ℕ → ℕ → ℕ} (hF : Pp F) : Pp (fun n r k => FIN.finX0 n (F n r k)) :=
  (((Pp.n.mul Pp.n).mul (hF.add (Pp.const 1))).mul ((Pp.n.add hF).add (Pp.const 1))).mono
    fun _ _ _ => le_rfl
theorem finE_Lg {P0 F : ℕ → ℕ → ℕ → ℕ} (hP : Pp P0) (hF : Pp F) :
    Lg (fun n r k => FIN.finE (P0 n r k) n (F n r k)) :=
  (((Lg.const 2).mul (hP.add (finX0_Pp hF)).log).add (Lg.const 42)).mono fun _ _ _ => le_rfl
theorem finP_Pp {P0 F : ℕ → ℕ → ℕ → ℕ} (hP : Pp P0) (hF : Pp F) :
    Pp (fun n r k => FIN.finP (P0 n r k) n (F n r k)) :=
  ((Pp.const (2 ^ 42)).mul (((hP.add (finX0_Pp hF)).add (Pp.const 1)).pow 2)).mono
    fun n r k => finP_le _ _ _
theorem Fk_Pp : Pp (fun n _ k => k * (n - 1)) := (Pp.k.mul Pp.n).mono fun n _ k =>
  Nat.mul_le_mul_left _ (Nat.sub_le n 1)
theorem finE_fin_Lg : Lg (fun n r k => FIN.finE (finP0 n r) n (k * (n - 1))) :=
  finE_Lg finP0_Pp Fk_Pp
theorem finPP_Pp : Pp (fun n r k => finPP n r k) := finP_Pp finP0_Pp Fk_Pp
theorem lenP_Lg {P : ℕ → ℕ → ℕ → ℕ} (hP : Pp P) : Lg (fun n r k => PR.lenP (P n r k)) :=
  (((Pp.const 4).mul hP).log.add (Lg.const 1)).mono fun _ _ _ => le_rfl
theorem primeBits_Lg {P : ℕ → ℕ → ℕ → ℕ} (hP : Pp P) : Lg (fun n r k => PR.primeBits (P n r k)) :=
  (((Pp.const 3).mul hP).log.add (Lg.const 1)).mono fun _ _ _ => le_rfl
theorem primeTrials_Lg {P : ℕ → ℕ → ℕ → ℕ} (hP : Pp P) :
    Lg (fun n r k => PR.primeTrials (P n r k) FIN.finS) :=
  (((Lg.const 6).mul (lenP_Lg hP)).mul (Lg.const 7)).mono fun _ _ _ => le_rfl
theorem finT_Lg : Lg (fun n r k => finT n r k) := primeTrials_Lg finPP_Pp
theorem finBits_Lg : Lg (fun n r k => finBits n r k) := primeBits_Lg finPP_Pp
theorem finSL_Lg : Lg (fun n r k => finSL n r k) :=
  ((d_Lg.add d_Lg).add (lenP_Lg finPP_Pp)).mono fun _ _ _ => le_rfl
theorem finNS_Lg : Lg (fun n r k => finNS n r k) :=
  (agmL_Lg.mul (finB_Lg.mul finSL_Lg)).mono fun _ _ _ => le_rfl
theorem finN_Lg : Lg (fun n r k => finN n r k) :=
  ((finT_Lg.mul finBits_Lg).add finNS_Lg).mono fun _ _ _ => le_rfl
theorem finNR_Pl : Pl (fun n _ _ => finNR n) :=
  ((((Pl.n.mul_Lg agmL_Lg).mul_Lg finB_Lg).mul_Lg finD1_Lg).mul_Lg (Lg.const 3)).mono
    fun _ _ _ => le_rfl
theorem k2c_Lg : Lg (fun _ r _ => k2c r) :=
  Pp.r.size.mono fun _ r _ => by unfold k2c; rw [clog_two_eq_size]; simp
theorem k2h_le (r : ℕ) : K2.k2h r ≤ 2 * r + 1 := by
  unfold K2.k2h; rw [clog_two_eq_size]; simpa using two_pow_size_le r
theorem k2h_Pl : Pl (fun _ r _ => K2.k2h r) :=
  ((Pl.const 2).mul_Lg (Lg.const 1) |>.add (Pl.r.mul_Lg (Lg.const 2)) |>.add (Pl.const 1)).mono
    fun _ r _ => by have := k2h_le r; simp; omega
theorem logZ_Lg : Lg (fun n _ _ => Nat.log 2 (K2.k2Z n) + 1) :=
  ((Pp.n.add (Pp.const 128)).log.add (Lg.const 1)).mono fun _ _ _ => le_rfl
theorem k2L_Pl : Pl (fun n r _ => K2.k2L n r) :=
  (((Lg.const 72).mul_Pl k2h_Pl).mul_Lg logZ_Lg).mono fun _ _ _ => le_rfl
theorem k2M_Pp : Pp (fun n r _ => K2.k2M n r) :=
  ((((Pp.of_Pl k2L_Pl).mul (Pp.of_Pl k2h_Pl)).mul agmL_Lg.toPp).mul Pp.n).mono fun _ _ _ => le_rfl
theorem k2B_Lg : Lg (fun n r _ => K2.k2B n r) :=
  ((Lg.const 4).mul (k2M_Pp.log.add (Lg.const 9))).mono fun _ _ _ => le_rfl
theorem k2P0_Pp : Pp (fun n r _ => K2.k2P0 n r) :=
  ((((((Pp.const 512).mul k2M_Pp).mul k2B_Lg.toPp).mul (d_Lg.add (Lg.const 1)).toPp).mul
    (Pp.n.mul Pp.n)).add (Pp.n.mul Pp.n) |>.add Pp.r).mono fun _ _ _ => le_rfl
theorem k2E_Lg : Lg (fun n r _ => FIN.finE (K2.k2P0 n r) n 0) := finE_Lg k2P0_Pp (Pp.const 0)
theorem k2P_Pp : Pp (fun n r _ => K2.k2P n r) := finP_Pp k2P0_Pp (Pp.const 0)
theorem k2S_Lg {P : ℕ → ℕ → ℕ → ℕ} (hP : Pp P) : Lg (fun n r k => K2.k2S n (P n r k)) :=
  ((d_Lg.add d_Lg).add (((Pp.const 4).mul hP).log.add (Lg.const 1))).mono fun _ _ _ => le_rfl
theorem k2m_Lg {B P : ℕ → ℕ → ℕ → ℕ} (hB : Lg B) (hP : Pp P) :
    Lg (fun n r k => K2.k2m n (B n r k) (P n r k)) :=
  (agmL_Lg.mul (hB.mul (k2S_Lg hP))).mono fun _ _ _ => le_rfl
theorem k2MF_Pp : Pp (fun n _ _ => K2.k2MF n) := (agmL_Lg.toPp.mul Pp.n).mono fun _ _ _ => le_rfl
theorem k2BF_Lg : Lg (fun n _ _ => K2.k2BF n) :=
  ((Lg.const 4).mul (k2MF_Pp.log.add (Lg.const 9))).mono fun _ _ _ => le_rfl
theorem k2P0F_Pp : Pp (fun n r _ => K2.k2P0F n r) :=
  ((((((Pp.const 512).mul k2MF_Pp).mul k2BF_Lg.toPp).mul (d_Lg.add (Lg.const 1)).toPp).mul
    (Pp.n.mul Pp.n)).add (Pp.n.mul Pp.n) |>.add Pp.r |>.add (Pp.const 1)).mono fun _ _ _ => le_rfl
theorem Fn_Pp : Pp (fun n _ _ => n - 1) := Pp.n.mono fun n _ _ => Nat.sub_le n 1
theorem k2EF_Lg : Lg (fun n r _ => FIN.finE (K2.k2P0F n r) n (n - 1)) := finE_Lg k2P0F_Pp Fn_Pp
theorem k2PF_Pp : Pp (fun n r _ => K2.k2PF n r) := finP_Pp k2P0F_Pp Fn_Pp
theorem k2Ln_Pl : Pl (fun n r _ => K2.k2L n r * n) := by
  have h : Pl (fun n r _ => K2.k2h r * n) :=
    ((Pl.unit.mul_Lg (Lg.const 2)).mono fun n r k => by
      have := k2h_le r
      have h1 : K2.k2h r * n ≤ (2 * r + 1) * n := Nat.mul_le_mul_right _ this
      have h2 : (2 * r + 1) * n ≤ 2 * Mn n r k := by
        unfold Mn
        have : (2 * r + 1) * n ≤ 2 * ((n + 1) * (r + 1)) := by nlinarith
        have h3 : (n + 1) * (r + 1) ≤ (n + 1) * (r + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      try simp only [pow_one] at *
      omega)
  exact (((Lg.const 72).mul_Pl h).mul_Lg logZ_Lg).mono fun n r _ => by
    unfold K2.k2L AS.asL; apply le_of_eq; ring
theorem nCol_Pl : Pl (fun n r _ => nCol n r) :=
  (k2Ln_Pl.mul_Lg k2c_Lg).mono fun _ _ _ => by unfold nCol; apply le_of_eq; ring
theorem nRK_Pl : Pl (fun n r _ => nRK n r) :=
  ((((k2Ln_Pl.mul_Lg agmL_Lg).mul_Lg k2B_Lg).mul_Lg finD1_Lg).mul_Lg (Lg.const 3)).mono
    fun _ _ _ => le_rfl
theorem nRF_Pl : Pl (fun n _ _ => nRF n) :=
  ((((Pl.n.mul_Lg agmL_Lg).mul_Lg k2BF_Lg).mul_Lg finD1_Lg).mul_Lg (Lg.const 3)).mono
    fun _ _ _ => le_rfl
theorem nPK_Lg : Lg (fun n r _ => nPK n r) :=
  ((primeTrials_Lg k2P_Pp).mul (primeBits_Lg k2P_Pp)).mono fun _ _ _ => le_rfl
theorem nPF_Lg : Lg (fun n r _ => nPF n r) :=
  ((primeTrials_Lg k2PF_Pp).mul (primeBits_Lg k2PF_Pp)).mono fun _ _ _ => le_rfl
theorem nSF_Lg : Lg (fun n r _ => nSF n r) := k2m_Lg k2BF_Lg k2PF_Pp
theorem k2N_Pp : Pp (fun n r _ => k2N n r) :=
  ((Pp.of_Pl nCol_Pl).add (nPK_Lg.toPp.add ((((Pp.of_Pl k2L_Pl).mul ((Pp.of_Pl k2h_Pl).mul
    (k2m_Lg k2B_Lg k2P_Pp).toPp))).add (nPF_Lg.toPp.add nSF_Lg.toPp)))).mono fun _ _ _ => le_rfl
theorem Ψ_Pl : Pl (fun n r k => Ψ n r k) :=
  ((((((Pl.unit.add (Pl.of_Lg E1_Lg)).add (Pl.of_Lg wG_Lg)).add (Pl.of_Lg finE_fin_Lg)).add
    (Pl.of_Lg k2E_Lg)).add (Pl.of_Lg k2EF_Lg)).add (Pl.of_Lg k2c_Lg)).mono fun _ _ _ => le_rfl
theorem Mn_le_Ψ (n r k : ℕ) : Mn n r k ≤ Ψ n r k := by unfold Ψ Mn; omega
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption length_encPair encNat_apply)
open Turing.MultiTapeTM renaming encNat → tNat
open HypRecov.IMPL HypRecov.IMPL.AGM HypRecov.GF HypRecov.AGM
def gB (P n l L B D1 : ℕ) : ℕ := szF (P, n, l, L, B, D1, [], [], [])
theorem szF_mono (y : FCI) (P : ℕ) (h : y.1 ≤ P) :
    szF y ≤ gB P y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 := by
  have hs : (tNat y.1).length ≤ (tNat P).length := by
    rw [encNat_apply, encNat_apply]; exact FLOW.length_bits_le_of_le' h
  unfold gB szF szR regB eB3 ΦFD
  dsimp only
  gcongr
theorem mxSt_initSt_range (n : ℕ) : mxSt (initSt (List.range n)).1 ≤ n := by
  rw [mxSt_le_iff]
  intro q hq
  simp only [initSt, List.mem_map, List.mem_range] at hq
  obtain ⟨u, hu, rfl⟩ := hq
  exact ⟨hu.le, hu.le⟩
def T (P n l L B D1 : ℕ) : ℕ :=
  2 * wG l + n + 4 * ((n + 1) * (Nat.size n + 1)) + 2 * ((L + 1) * (Nat.size L + 1)) +
    2 * ((B + 1) * (Nat.size B + 1)) + (D1 + 1) * (Nat.size D1 + 1) +
    (n + 1) * (2 * ((L + 1) * (2 * ((B + 1) * (2 * ((D1 + 1) * (2 * (5 * Nat.size P + 7) + 1)) + 1)) + 1)) + 1) +
    (d l + 2) * (Nat.size (d l + 1) + Nat.size P + 2) + (n + 1) * (4 * Nat.size n + 3) +
    L * n * (6 * Nat.size n + 3) + 1
theorem gB_le_T (P n l L B D1 : ℕ) : gB P n l L B D1 ≤ T P n l L B D1 := by
  have hmx : Nat.size (mxSt (initSt (List.range n)).1) ≤ Nat.size n := size_mono (mxSt_initSt_range n)
  have h1 : (n + 1) * (Nat.size (mxSt (initSt (List.range n)).1) + 3 * Nat.size n + 3) ≤
      (n + 1) * (4 * Nat.size n + 3) := Nat.mul_le_mul_left _ (by omega)
  unfold gB szF szR regB eB3 ΦFD rngM T
  dsimp only
  simp only [encNat_apply, bits_length_eq_size, List.length_range] at *
  omega
theorem size_Lg {f : ℕ → ℕ → ℕ → ℕ} (h : Lg f) : Lg (fun n r k => Nat.size (f n r k)) :=
  h.mono fun n r k => size_le_self _
theorem T_Pl {P B : ℕ → ℕ → ℕ → ℕ} (hP : Pp P) (hB : Lg B) :
    Pl (fun n r k => T (P n r k) n (AGM.agmLevel n) (AGM.agmL n) (B n r k) (CORE.finD1 n)) := by
  have hs : Lg (fun n r k => Nat.size (P n r k)) := hP.size
  have hL : Lg (fun n _ _ => AGM.agmL n) := agmL_Lg
  have hD : Lg (fun n _ _ => CORE.finD1 n) := finD1_Lg
  have hw : Lg (fun n _ _ => wG (AGM.agmLevel n)) := wG_Lg
  have hd : Lg (fun n _ _ => d (AGM.agmLevel n)) := d_Lg
  have hn1 : Pl (fun n _ _ => n + 1) := Pl.n.add (Pl.const 1)
  have hsn : Lg (fun n _ _ => Nat.size n) := Pp.n.size
  have e0 := ((Lg.const 5).mul hs).add (Lg.const 7)
  have e1 := ((Lg.const 2).mul e0).add (Lg.const 1)
  have e2 := (hD.add (Lg.const 1)).mul e1
  have e3 := ((Lg.const 2).mul e2).add (Lg.const 1)
  have e4 := (hB.add (Lg.const 1)).mul e3
  have e5 := ((Lg.const 2).mul e4).add (Lg.const 1)
  have e6 := (hL.add (Lg.const 1)).mul e5
  have e7 := ((Lg.const 2).mul e6).add (Lg.const 1)
  have a1 := Pl.of_Lg ((Lg.const 2).mul hw)
  have a3 := (Lg.const 4).mul_Pl (Pl.rng Pl.n)
  have a4 := Pl.of_Lg ((Lg.const 2).mul hL.rng)
  have a5 := Pl.of_Lg ((Lg.const 2).mul hB.rng)
  have a6 := Pl.of_Lg hD.rng
  have a7 := hn1.mul_Lg e7
  have a8 := Pl.of_Lg ((hd.add (Lg.const 2)).mul (((size_Lg (hd.add (Lg.const 1))).add hs).add (Lg.const 2)))
  have a9 := hn1.mul_Lg (((Lg.const 4).mul hsn).add (Lg.const 3))
  have a10 := (hL.mul_Pl Pl.n).mul_Lg (((Lg.const 6).mul hsn).add (Lg.const 3))
  have h := (((((((((a1.add Pl.n).add a3).add a4).add a5).add a6).add a7).add a8).add a9).add a10).add
    (Pl.const 1)
  exact h.mono fun n r k => by unfold T; exact le_refl _
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary frames
  encFramed ComputableInO ComputableTidilyInDegree length_frame unframe_frame
  length_le_length_encList length_le_encList_of_mem encList_cons encList_nil)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
variable {α β γ : Type}
abbrev eB : List Bool ↪ List Bool := encList encBool
theorem length_eB (a : List Bool) : (eB a).length = 3 * a.length := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    simp only [eB, encList_cons, List.length_append, length_frame, List.length_cons] at ih ⊢
    have : (encBool b).length = 1 := by cases b <;> rfl
    omega
theorem ls_bitsHeadD (d : Bool) : LS (fun l : List Bool => l.headD d) tBits encBool :=
  LS.of_poly (ComputableTidilyInDegree.headD (enc₁ := encBool) (enc := tBits) d).inO_one.computableInO
    LinB.self.poly LinB.self
theorem ls_bitsTail : LS (fun l : List Bool => l.tail) tBits tBits :=
  LS.of_poly (ComputableTidilyInDegree.tail (enc₁ := encBool) (enc := tBits)).inO_one.computableInO
    LinB.self.poly LinB.self
theorem foldl_snoc' (l acc : List Bool) : l.foldl (fun acc b => acc ++ [b]) acc = acc ++ l := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih]; simp
theorem ls_bitsToList : LS (fun l : List Bool => l) tBits eB := by
  have h := LS.foldl (encA := encBool) (encL := tBits) (encB := eB)
    (list := fun l : List Bool => l) (init := fun _ => []) (step := fun acc b => acc ++ [b])
    LS.id (LS.const []) (LS.snoc.comp (LS.fst.prod LS.snd)) ⟨3, fun l i _ => by
      rw [foldl_snoc', List.nil_append, length_eB, List.length_take]
      have : min i l.length ≤ l.length := min_le_right _ _
      show _ ≤ 3 * (l.length + 1)
      omega⟩
  exact h.congr fun l => by rw [foldl_snoc', List.nil_append]
theorem ls_listToBits : LS (fun l : List Bool => l) eB tBits := by
  have hs : LS (fun p : List Bool × Bool => p.1 ++ [p.2]) (encPair tBits encBool) tBits :=
    HypRecov.LS.LS.append LS.fst (LS.singleton.comp LS.snd)
  have h := LS.foldl (encA := encBool) (encL := eB) (encB := tBits)
    (list := fun l : List Bool => l) (init := fun _ => []) (step := fun acc b => acc ++ [b])
    LS.id (LS.const []) hs ⟨1, fun l i _ => by
      rw [foldl_snoc', List.nil_append]
      simp only [Turing.MultiTapeTM.encBits_apply, List.length_take]
      have : min i l.length ≤ l.length := min_le_right _ _
      have := length_eB l
      omega⟩
  exact h.congr fun l => by rw [foldl_snoc', List.nil_append]
theorem min_len_eq_take (l : List α) (c : ℕ) : l.take c = l.take (min c l.length) := by
  rcases le_total c l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.take_of_length_le h, List.take_length]
theorem min_len_eq_drop (l : List α) (c : ℕ) : l.drop c = l.drop (min c l.length) := by
  rcases le_total c l.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.drop_of_length_le h, List.drop_length]
theorem ls_minLenU {enc : α ↪ List Bool} :
    LS (fun p : List α × ℕ => min p.2 p.1.length) (encPair (encList enc) tNat) encUnary := by
  have hm : LS (fun p : List α × ℕ => min p.2 p.1.length) (encPair (encList enc) tNat) tNat :=
    (LS.ite (LS.le' LS.snd (FLOW.LS.length.comp LS.fst)) LS.snd (FLOW.LS.length.comp LS.fst)).congr
      fun p => by
        by_cases h : p.2 ≤ p.1.length
        · simp [h]
        · simp [h, min_eq_right (by omega : p.1.length ≤ p.2)]
  have hU : CS (fun n : ℕ => n) (fun n : ℕ => n) tNat encUnary := PL.natToUnary
  refine CS.toLS (CS.comp hU (CS.of_LS hm) ⟨1, fun p => ?_⟩)
  have h1 : min p.2 p.1.length ≤ p.1.length := min_le_right _ _
  have h2 := length_le_length_encList enc p.1
  have h3 := Turing.MultiTapeTM.length_encPair (enc₁ := encList enc) (enc₂ := tNat) p
  dsimp only
  omega
theorem ls_takeN {enc : α ↪ List Bool} :
    LS (fun p : List α × ℕ => p.1.take p.2) (encPair (encList enc) tNat) (encList enc) :=
  (LS.take.comp (LS.fst.prod ls_minLenU)).congr fun p => (min_len_eq_take p.1 p.2).symm
theorem ls_dropN {enc : α ↪ List Bool} :
    LS (fun p : List α × ℕ => p.1.drop p.2) (encPair (encList enc) tNat) (encList enc) :=
  (LS.drop.comp (LS.fst.prod ls_minLenU)).congr fun p => (min_len_eq_drop p.1 p.2).symm
theorem ls_bitsTakeN : LS (fun p : List Bool × ℕ => p.1.take p.2) (encPair tBits tNat) tBits :=
  ls_listToBits.comp (ls_takeN.comp ((ls_bitsToList.comp LS.fst).prod LS.snd))
theorem ls_bitsDropN : LS (fun p : List Bool × ℕ => p.1.drop p.2) (encPair tBits tNat) tBits :=
  ls_listToBits.comp (ls_dropN.comp ((ls_bitsToList.comp LS.fst).prod LS.snd))
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair PolyBounded)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG
theorem PL.compTP {α β γ : Type} {sz : α → ℕ} {encIn : α ↪ List Bool} {encMid : β ↪ List Bool}
    {encOut : γ ↪ List Bool} {τ : β → ℕ} {f : β → γ} {g : α → β}
    (hf : PR.TP τ f encMid encOut) (hg : PL sz g encIn encMid)
    (hτ : PolyBounded (fun a => sz a + (encIn a).length) (fun a => τ (g a))) :
    PL sz (fun a => f (g a)) encIn encOut := by
  have hl := hg.length_le
  obtain ⟨d₁, hg'⟩ := hg
  obtain ⟨d₂, hf'⟩ := hf
  have hm : PolyBounded (fun a => sz a + (encIn a).length)
      (fun a => τ (g a) + (encMid (g a)).length + 1) := (hτ.add hl.poly).add (PolyBounded.const 1)
  exact PL.of_poly (hf'.comp hg') ((pb_succ_pow d₁).add (hm.pow d₂))
    (linB_succ'.add (hl.add (LinB.const 1)))
theorem nob_replicate : ∀ b : ℕ, PR.natOfBits (List.replicate b false) = 0
  | 0 => rfl
  | b + 1 => by simp [List.replicate_succ, PR.natOfBits, nob_replicate b]
theorem nob_ofFn_getD : ∀ (b : ℕ) (m : List Bool),
    PR.natOfBits (List.ofFn fun j : Fin b => m.getD j false) = PR.natOfBits (m.take b)
  | 0, m => by simp [PR.natOfBits]
  | b + 1, [] => by
    rw [List.ofFn_succ]
    simp [PR.natOfBits, nob_replicate]
  | b + 1, a :: m => by
    rw [List.ofFn_succ]
    have := nob_ofFn_getD b m
    simp only [List.take_succ_cons, PR.natOfBits, Fin.val_zero, List.getD_cons_zero, Fin.val_succ,
      List.getD_cons_succ] at this ⊢
    rw [this]
theorem coin_aux (x : Bool) : decide (((if x = true then 1 else 0 : Fin 2) : ℕ) = 1) = x := by
  cases x <;> rfl
theorem bitsOf_coin (b i : ℕ) (l : List Bool) :
    PR.bitsOf (fun j : Fin b => (if l.getD (i * b + j.val) false then 1 else 0 : Fin 2)) =
      List.ofFn fun j : Fin b => (l.drop (i * b)).getD j false := by
  unfold PR.bitsOf
  congr 1; funext j
  have : (l.drop (i * b)).getD j false = l.getD (i * b + j.val) false := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [this]; dsimp only
  exact coin_aux _
theorem pickPrime_blk (P b T : ℕ) (l : List Bool) :
    PR.pickPrime P b T (fun i j => if l.getD (i.val * b + j.val) false then 1 else 0) =
      PR.pickPrimeL P ((List.range T).map fun i => CORE.blk b i l) := by
  rw [IMPL.PR.pickPrime_eq]
  unfold IMPL.PR.pickPrimeL
  congr 2
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
  rw [bitsOf_coin]
  unfold PR.cand CORE.blk
  rw [nob_ofFn_getD]
section
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem takeW {l : Y → List Bool} {m : Y → ℕ} (hl : PL sz l encY tBits) (hm : PL sz m encY tNat) :
    PL sz (fun y => (l y).take (m y)) encY tBits := PL.ls₂ TOPC.ls_bitsTakeN hl hm
theorem dropW {l : Y → List Bool} {m : Y → ℕ} (hl : PL sz l encY tBits) (hm : PL sz m encY tNat) :
    PL sz (fun y => (l y).drop (m y)) encY tBits := PL.ls₂ TOPC.ls_bitsDropN hl hm
theorem blkW {l : Y → List Bool} {B t : Y → ℕ} (hl : PL sz l encY tBits) (hB : PL sz B encY tNat)
    (ht : PL sz t encY tNat) : PL sz (fun y => CORE.blk (B y) (t y) (l y)) encY tBits :=
  (takeW (dropW hl (PL.natMul' ht hB)) hB).congr fun _ => rfl
theorem blk_ls : LS (fun q : (ℕ × List Bool) × ℕ => CORE.blk q.1.1 q.2 q.1.2)
    (encPair (encPair tNat tBits) tNat) tBits := by
  have h := blkW (sz := fun _ : (ℕ × List Bool) × ℕ => 0) (PL.snd' (PL.fst' PL.id))
    (PL.fst' (PL.fst' PL.id)) (PL.snd' PL.id)
  exact FLOW.CS.toLS h
theorem length_blk_le (B t : ℕ) (l : List Bool) : (CORE.blk B t l).length ≤ B := by
  unfold CORE.blk; simp
theorem rangeW {m : Y → ℕ} (hm : PL sz m encY tNat) (h : ∀ y, (m y + 1) * (Nat.size (m y) + 1) ≤ sz y) :
    PL sz (fun y => List.range (m y)) encY (encList tNat) :=
  ALG.PL.range' hm fun y => by rw [bits_length_eq_size]; exact h y
theorem chunksW {l : Y → List Bool} {b T : Y → ℕ} (hl : PL sz l encY tBits) (hb : PL sz b encY tNat)
    (hT : PL sz T encY tNat) (hrng : ∀ y, (T y + 1) * (Nat.size (T y) + 1) ≤ sz y)
    (hout : ∀ y, T y * (2 * b y + 1) ≤ sz y) :
    PL sz (fun y => (List.range (T y)).map fun i => CORE.blk (b y) i (l y)) encY (encList tBits) := by
  have h := PL.mapWith (szf := fun _ : (ℕ × List Bool) × ℕ => 0)
    (f := fun q : (ℕ × List Bool) × ℕ => CORE.blk q.1.1 q.2 q.1.2) (PL.of_LS blk_ls) (hb.prod hl)
    (rangeW hT hrng) ⟨0, fun _ _ _ => Nat.zero_le _⟩ ⟨1, fun y => by
      have := FLOW.length_encList_le_unif tBits
        ((List.range (T y)).map fun a => CORE.blk (b y, l y).1 a (b y, l y).2) (b y) (fun c hc => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
          exact length_blk_le _ _ _)
      simp only [List.length_map, List.length_range] at this
      have := hout y
      dsimp only
      omega⟩
  exact h
theorem primeW {l : Y → List Bool} {P b T : Y → ℕ} (hl : PL sz l encY tBits) (hP : PL sz P encY tNat)
    (hb : PL sz b encY tNat) (hT : PL sz T encY tNat)
    (hrng : ∀ y, (T y + 1) * (Nat.size (T y) + 1) ≤ sz y) (hout : ∀ y, T y * (2 * b y + 1) ≤ sz y)
    (hpos : ∀ y, 0 < P y) (A a : ℕ) (hpoly : ∀ y, P y ≤ A * (sz y + 1) ^ a) :
    PL sz (fun y => PR.pickPrime (P y) (b y) (T y)
      (fun i j => if (l y).getD (i.val * b y + j.val) false then 1 else 0)) encY tNat := by
  have hch := chunksW hl hb hT hrng hout
  have h := PL.compTP (g := fun y => (P y, (List.range (T y)).map fun i => CORE.blk (b y) i (l y)))
    IMPL.PR.pickPrimeL_tp (hP.prod hch) (PolyBounded.of_forall_le (5 * A) (a + 1) fun y => by
      have h1 := IMPL.PR.τPick_le (P y) ((List.range (T y)).map fun i => CORE.blk (b y) i (l y)) (hpos y)
      simp only [List.length_map, List.length_range] at h1
      have h2 := hpoly y
      have hT' : T y ≤ sz y := by
        have := hrng y
        have : T y ≤ (T y + 1) * (Nat.size (T y) + 1) := by nlinarith
        omega
      set S := sz y + (encY y).length
      have hS : sz y + 1 ≤ S + 1 := by simp only [S]; omega
      have h3 : P y ≤ A * (S + 1) ^ a := h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _))
      have h4 : T y ≤ S + 1 := by omega
      calc IMPL.PR.τPick (P y, (List.range (T y)).map fun i => CORE.blk (b y) i (l y))
          ≤ P y + T y * (4 * P y) := h1
        _ ≤ A * (S + 1) ^ a + (S + 1) * (4 * (A * (S + 1) ^ a)) :=
            Nat.add_le_add h3 (Nat.mul_le_mul h4 (Nat.mul_le_mul_left _ h3))
        _ ≤ 5 * A * (S + 1) ^ (a + 1) := by
            have : (S + 1) ^ a ≤ (S + 1) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have e : (S + 1) * (4 * (A * (S + 1) ^ a)) = 4 * A * (S + 1) ^ (a + 1) := by ring
            rw [e]
            nlinarith)
  exact h.congr fun y => (pickPrime_blk _ _ _ _).symm
end
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG
abbrev eBL : List Bool ↪ List Bool := encList encBool
theorem length_eBL (a : List Bool) : (eBL a).length = 3 * a.length := TOPC.length_eB a
theorem seed1_ls : LS (fun q : ((ℕ × ℕ × List Bool) × ℕ) × ℕ =>
      (q.1.1.2.2.drop ((q.1.2 * q.1.1.1 + q.2) * q.1.1.2.1)).take q.1.1.2.1)
    (encPair (encPair (encPair tNat (encPair tNat tBits)) tNat) tNat) eBL := by
  have h := takeW (sz := fun _ : ((ℕ × ℕ × List Bool) × ℕ) × ℕ => 0)
    (dropW (PL.snd' (PL.snd' (PL.fst' (PL.fst' PL.id))))
      (PL.natMul' (PL.natAdd' (PL.natMul' (PL.snd' (PL.fst' PL.id)) (PL.fst' (PL.fst' (PL.fst' PL.id))))
        (PL.snd' PL.id)) (PL.fst' (PL.snd' (PL.fst' (PL.fst' PL.id))))))
    (PL.fst' (PL.snd' (PL.fst' (PL.fst' PL.id))))
  exact TOPC.ls_bitsToList.comp (FLOW.CS.toLS h)
def szCut (q : (ℕ × ℕ × List Bool) × ℕ) : ℕ :=
  (q.1.1 + 1) * (Nat.size q.1.1 + 1) + q.1.1 * (6 * q.1.2.1 + 1)
theorem cutRow_pl : PL szCut (fun q : (ℕ × ℕ × List Bool) × ℕ =>
      (List.range q.1.1).map fun ρ => (q.1.2.2.drop ((q.2 * q.1.1 + ρ) * q.1.2.1)).take q.1.2.1)
    (encPair (encPair tNat (encPair tNat tBits)) tNat) (encList eBL) := by
  have h := PL.mapWith (sz := szCut) (szf := fun _ : ((ℕ × ℕ × List Bool) × ℕ) × ℕ => 0)
    (f := fun q : ((ℕ × ℕ × List Bool) × ℕ) × ℕ =>
      (q.1.1.2.2.drop ((q.1.2 * q.1.1.1 + q.2) * q.1.1.2.1)).take q.1.1.2.1)
    (par := fun q : (ℕ × ℕ × List Bool) × ℕ => q)
    (list := fun q : (ℕ × ℕ × List Bool) × ℕ => List.range q.1.1)
    (PL.of_LS seed1_ls) PL.id (rangeW (PL.fst' (PL.fst' PL.id)) fun q => by unfold szCut; omega)
    ⟨0, fun _ _ _ => Nat.zero_le _⟩ ⟨1, fun q => by
      have := FLOW.length_encList_le_unif eBL ((List.range q.1.1).map fun a =>
        (q.1.2.2.drop ((q.2 * q.1.1 + a) * q.1.2.1)).take q.1.2.1) (3 * q.1.2.1) (fun c hc => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
          rw [length_eBL]; simp)
      simp only [List.length_map, List.length_range] at this
      unfold szCut
      dsimp only
      nlinarith⟩
  exact h
section
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem cutW {L B S : Y → ℕ} {bits : Y → List Bool} (hL : PL sz L encY tNat)
    (hB : PL sz B encY tNat) (hS : PL sz S encY tNat) (hbits : PL sz bits encY tBits)
    (hrL : ∀ y, (L y + 1) * (Nat.size (L y) + 1) ≤ sz y)
    (hin : ∀ y, (B y + 1) * (Nat.size (B y) + 1) + B y * (6 * S y + 1) ≤ sz y)
    (hout : ∀ y, L y * (2 * (B y * (6 * S y + 1)) + 1) ≤ sz y) :
    PL sz (fun y => AGM.cutSeeds (L y) (B y) (S y) (bits y)) encY (encList (encList eBL)) := by
  have h := PL.mapWith (szf := szCut)
    (f := fun q : (ℕ × ℕ × List Bool) × ℕ =>
      (List.range q.1.1).map fun ρ => (q.1.2.2.drop ((q.2 * q.1.1 + ρ) * q.1.2.1)).take q.1.2.1)
    (par := fun y => (B y, S y, bits y)) (list := fun y => List.range (L y))
    cutRow_pl (hB.prod (hS.prod hbits)) (rangeW hL hrL)
    ⟨1, fun y _ _ => by have := hin y; unfold szCut; dsimp only; omega⟩ ⟨1, fun y => by
      have := FLOW.length_encList_le_unif (encList eBL) ((List.range (L y)).map fun a =>
        (List.range (B y)).map fun ρ => ((bits y).drop ((a * B y + ρ) * S y)).take (S y))
        (B y * (6 * S y + 1)) (fun c hc => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
          have := FLOW.length_encList_le_unif eBL ((List.range (B y)).map fun ρ =>
            ((bits y).drop ((a * B y + ρ) * S y)).take (S y)) (3 * S y) (fun c hc => by
              obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
              rw [length_eBL]; simp)
          simp only [List.length_map, List.length_range] at this
          nlinarith)
      simp only [List.length_map, List.length_range] at this
      have := hout y
      dsimp only
      omega⟩
  exact h.congr fun y => rfl
theorem col1_ls : LS (fun q : ((ℕ × ℕ × List Bool) × ℕ) × ℕ =>
      PR.natOfBits (CORE.blk q.1.1.2.1 q.2 (CORE.blk (q.1.1.1 * q.1.1.2.1) q.1.2 q.1.1.2.2)))
    (encPair (encPair (encPair tNat (encPair tNat tBits)) tNat) tNat) tNat := by
  have h := blkW (sz := fun _ : ((ℕ × ℕ × List Bool) × ℕ) × ℕ => 0)
    (blkW (PL.snd' (PL.snd' (PL.fst' (PL.fst' PL.id))))
      (PL.natMul' (PL.fst' (PL.fst' (PL.fst' PL.id))) (PL.fst' (PL.snd' (PL.fst' (PL.fst' PL.id)))))
      (PL.snd' (PL.fst' PL.id)))
    (PL.fst' (PL.snd' (PL.fst' (PL.fst' PL.id)))) (PL.snd' PL.id)
  exact IMPL.PR.natOfBits_ls.comp (FLOW.CS.toLS h)
def szCol (q : (ℕ × ℕ × List Bool) × ℕ) : ℕ :=
  (q.1.1 + 1) * (Nat.size q.1.1 + 1) + q.1.1 * (2 * q.1.2.1 + 1)
theorem length_nob_blk (c a : ℕ) (l : List Bool) :
    (tNat (PR.natOfBits (CORE.blk c a l))).length ≤ c := by
  rw [Turing.MultiTapeTM.encNat_apply]
  exact (IMPL.PR.bits_len_le_of_lt (IMPL.PR.natOfBits_lt _)).trans (length_blk_le _ _ _)
theorem colRow_pl : PL szCol (fun q : (ℕ × ℕ × List Bool) × ℕ =>
      (List.range q.1.1).map fun a => PR.natOfBits (CORE.blk q.1.2.1 a (CORE.blk (q.1.1 * q.1.2.1) q.2 q.1.2.2)))
    (encPair (encPair tNat (encPair tNat tBits)) tNat) (encList tNat) := by
  have h := PL.mapWith (sz := szCol) (szf := fun _ : ((ℕ × ℕ × List Bool) × ℕ) × ℕ => 0)
    (f := fun q : ((ℕ × ℕ × List Bool) × ℕ) × ℕ =>
      PR.natOfBits (CORE.blk q.1.1.2.1 q.2 (CORE.blk (q.1.1.1 * q.1.1.2.1) q.1.2 q.1.1.2.2)))
    (par := fun q : (ℕ × ℕ × List Bool) × ℕ => q)
    (list := fun q : (ℕ × ℕ × List Bool) × ℕ => List.range q.1.1)
    (PL.of_LS col1_ls) PL.id (rangeW (PL.fst' (PL.fst' PL.id)) fun q => by unfold szCol; omega)
    ⟨0, fun _ _ _ => Nat.zero_le _⟩ ⟨1, fun q => by
      have := FLOW.length_encList_le_unif tNat ((List.range q.1.1).map fun a =>
        PR.natOfBits (CORE.blk q.1.2.1 a (CORE.blk (q.1.1 * q.1.2.1) q.2 q.1.2.2))) q.1.2.1
        (fun c hc => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
          exact length_nob_blk _ _ _)
      simp only [List.length_map, List.length_range] at this
      unfold szCol
      dsimp only
      nlinarith⟩
  exact h
theorem colW {L n c : Y → ℕ} {l : Y → List Bool} (hL : PL sz L encY tNat) (hn : PL sz n encY tNat)
    (hc : PL sz c encY tNat) (hl : PL sz l encY tBits)
    (hrL : ∀ y, (L y + 1) * (Nat.size (L y) + 1) ≤ sz y)
    (hin : ∀ y, (n y + 1) * (Nat.size (n y) + 1) + n y * (2 * c y + 1) ≤ sz y)
    (hout : ∀ y, L y * (2 * (n y * (2 * c y + 1)) + 1) ≤ sz y) :
    PL sz (fun y => (List.range (L y)).map fun i => (List.range (n y)).map fun a =>
      PR.natOfBits (CORE.blk (c y) a (CORE.blk (n y * c y) i (l y)))) encY (encList (encList tNat)) := by
  have h := PL.mapWith (szf := szCol)
    (f := fun q : (ℕ × ℕ × List Bool) × ℕ => (List.range q.1.1).map fun a =>
      PR.natOfBits (CORE.blk q.1.2.1 a (CORE.blk (q.1.1 * q.1.2.1) q.2 q.1.2.2)))
    (par := fun y => (n y, c y, l y)) (list := fun y => List.range (L y))
    colRow_pl (hn.prod (hc.prod hl)) (rangeW hL hrL)
    ⟨1, fun y _ _ => by have := hin y; unfold szCol; dsimp only; omega⟩ ⟨1, fun y => by
      have := FLOW.length_encList_le_unif (encList tNat) ((List.range (L y)).map fun i =>
        (List.range (n y)).map fun a => PR.natOfBits (CORE.blk (c y) a (CORE.blk (n y * c y) i (l y))))
        (n y * (2 * c y + 1)) (fun d hd => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
          have := FLOW.length_encList_le_unif tNat ((List.range (n y)).map fun a =>
            PR.natOfBits (CORE.blk (c y) a (CORE.blk (n y * c y) i (l y)))) (c y) (fun d hd => by
              obtain ⟨a, -, rfl⟩ := List.mem_map.1 hd
              exact length_nob_blk _ _ _)
          simp only [List.length_map, List.length_range] at this
          nlinarith)
      simp only [List.length_map, List.length_range] at this
      have := hout y
      dsimp only
      omega⟩
  exact h.congr fun y => rfl
theorem seedE_ls : LS (fun q : ((ℕ × ℕ × List Bool) × ℕ) × ℕ =>
      CORE.blk q.1.1.2.1 q.2 (CORE.blk (q.1.1.1 * q.1.1.2.1) q.1.2 q.1.1.2.2))
    (encPair (encPair (encPair tNat (encPair tNat tBits)) tNat) tNat) eBL := by
  have h := blkW (sz := fun _ : ((ℕ × ℕ × List Bool) × ℕ) × ℕ => 0)
    (blkW (PL.snd' (PL.snd' (PL.fst' (PL.fst' PL.id))))
      (PL.natMul' (PL.fst' (PL.fst' (PL.fst' PL.id))) (PL.fst' (PL.snd' (PL.fst' (PL.fst' PL.id)))))
      (PL.snd' (PL.fst' PL.id)))
    (PL.fst' (PL.snd' (PL.fst' (PL.fst' PL.id)))) (PL.snd' PL.id)
  exact TOPC.ls_bitsToList.comp (FLOW.CS.toLS h)
theorem seedRow_pl : PL szCut (fun q : (ℕ × ℕ × List Bool) × ℕ =>
      (List.range q.1.1).map fun c => CORE.blk q.1.2.1 c (CORE.blk (q.1.1 * q.1.2.1) q.2 q.1.2.2))
    (encPair (encPair tNat (encPair tNat tBits)) tNat) (encList eBL) := by
  have h := PL.mapWith (sz := szCut) (szf := fun _ : ((ℕ × ℕ × List Bool) × ℕ) × ℕ => 0)
    (f := fun q : ((ℕ × ℕ × List Bool) × ℕ) × ℕ =>
      CORE.blk q.1.1.2.1 q.2 (CORE.blk (q.1.1.1 * q.1.1.2.1) q.1.2 q.1.1.2.2))
    (par := fun q : (ℕ × ℕ × List Bool) × ℕ => q)
    (list := fun q : (ℕ × ℕ × List Bool) × ℕ => List.range q.1.1)
    (PL.of_LS seedE_ls) PL.id (rangeW (PL.fst' (PL.fst' PL.id)) fun q => by unfold szCut; omega)
    ⟨0, fun _ _ _ => Nat.zero_le _⟩ ⟨1, fun q => by
      have := FLOW.length_encList_le_unif eBL ((List.range q.1.1).map fun a =>
        CORE.blk q.1.2.1 a (CORE.blk (q.1.1 * q.1.2.1) q.2 q.1.2.2)) (3 * q.1.2.1) (fun c hc => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
          rw [length_eBL]; have := length_blk_le q.1.2.1 a (CORE.blk (q.1.1 * q.1.2.1) q.2 q.1.2.2)
          omega)
      simp only [List.length_map, List.length_range] at this
      unfold szCut
      dsimp only
      nlinarith⟩
  exact h
theorem seedLW {L h m : Y → ℕ} {l : Y → List Bool} (hL : PL sz L encY tNat) (hh : PL sz h encY tNat)
    (hm : PL sz m encY tNat) (hl : PL sz l encY tBits)
    (hrL : ∀ y, (L y + 1) * (Nat.size (L y) + 1) ≤ sz y)
    (hin : ∀ y, (h y + 1) * (Nat.size (h y) + 1) + h y * (6 * m y + 1) ≤ sz y)
    (hout : ∀ y, L y * (2 * (h y * (6 * m y + 1)) + 1) ≤ sz y) :
    PL sz (fun y => (List.range (L y)).map fun i => (List.range (h y)).map fun c =>
      CORE.blk (m y) c (CORE.blk (h y * m y) i (l y))) encY (encList (encList eBL)) := by
  have hh' := PL.mapWith (szf := szCut)
    (f := fun q : (ℕ × ℕ × List Bool) × ℕ =>
      (List.range q.1.1).map fun c => CORE.blk q.1.2.1 c (CORE.blk (q.1.1 * q.1.2.1) q.2 q.1.2.2))
    (par := fun y => (h y, m y, l y)) (list := fun y => List.range (L y))
    seedRow_pl (hh.prod (hm.prod hl)) (rangeW hL hrL)
    ⟨1, fun y _ _ => by have := hin y; unfold szCut; dsimp only; omega⟩ ⟨1, fun y => by
      have := FLOW.length_encList_le_unif (encList eBL) ((List.range (L y)).map fun i =>
        (List.range (h y)).map fun c => CORE.blk (m y) c (CORE.blk (h y * m y) i (l y)))
        (h y * (6 * m y + 1)) (fun d hd => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
          have := FLOW.length_encList_le_unif eBL ((List.range (h y)).map fun c =>
            CORE.blk (m y) c (CORE.blk (h y * m y) i (l y))) (3 * m y) (fun d hd => by
              obtain ⟨a, -, rfl⟩ := List.mem_map.1 hd
              rw [length_eBL]; have := length_blk_le (m y) a (CORE.blk (h y * m y) i (l y)); omega)
          simp only [List.length_map, List.length_range] at this
          nlinarith)
      simp only [List.length_map, List.length_range] at this
      have := hout y
      dsimp only
      omega⟩
  exact hh'.congr fun y => rfl
theorem seedAt_eq (L h m : ℕ) (l : List Bool) (i c : ℕ) :
    (((List.range L).map fun i => (List.range h).map fun c => CORE.blk m c (CORE.blk (h * m) i l)).getD
      i []).getD c [] = if i < L ∧ c < h then CORE.blk m c (CORE.blk (h * m) i l) else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
  by_cases hi : i < L <;> by_cases hc : c < h <;> simp [hi, hc]
theorem seedAtW {L h m i c : Y → ℕ} {l : Y → List Bool} (hL : PL sz L encY tNat)
    (hh : PL sz h encY tNat) (hm : PL sz m encY tNat) (hi : PL sz i encY tNat)
    (hc : PL sz c encY tNat) (hl : PL sz l encY tBits) :
    PL sz (fun y => (((List.range (L y)).map fun i => (List.range (h y)).map fun c =>
      CORE.blk (m y) c (CORE.blk (h y * m y) i (l y))).getD (i y) []).getD (c y) []) encY tBits := by
  have h1 := PL.ite (PL.and' (PL.natLt' hi hL) (PL.natLt' hc hh))
    (blkW (blkW hl (PL.natMul' hh hm) hi) hm hc) (PL.const [])
  refine h1.congr fun y => ?_
  rw [seedAt_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
end
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.TOPC HypRecov.CORE
theorem certN_of {f : ℕ → ℕ → ℕ → ℕ}
    (h : ∀ sz : ℕ × ℕ × ℕ → ℕ, (∀ y, Ψ y.1 y.2.1 y.2.2 ≤ sz y) →
      PL sz (fun y => f y.1 y.2.1 y.2.2) encNI tNat) : CertN f := by
  obtain ⟨C, c, hC⟩ := Ψ_Pl.toΦS
  exact ⟨C, c, h _ fun y => hC _ _ _⟩
theorem certR_of {β : Type} {enc : β ↪ List Bool} {f : ℕ → ℕ → ℕ → List Bool → β}
    (B : ℕ → ℕ → ℕ → ℕ) (hB : Pl B)
    (h : ∀ sz : ℕ × ℕ × ℕ × List Bool → ℕ, (∀ y, Ψ y.1 y.2.1 y.2.2.1 ≤ sz y) →
      (∀ y, B y.1 y.2.1 y.2.2.1 ≤ sz y) → PL sz (fun y => f y.1 y.2.1 y.2.2.1 y.2.2.2) encMI enc) :
    CertR enc f := by
  obtain ⟨C, c, hC⟩ := (Ψ_Pl.add hB).toΦS
  exact ⟨C, c, h _ (fun y => by have := hC y.1 y.2.1 y.2.2.1; omega)
    (fun y => by have := hC y.1 y.2.1 y.2.2.1; omega)⟩
theorem pp_le_sz {Y : Type} {sz : Y → ℕ} {n r k : Y → ℕ} {P : ℕ → ℕ → ℕ → ℕ} (hP : Pp P)
    (hΨ : ∀ y, Ψ (n y) (r y) (k y) ≤ sz y) :
    ∃ A a, ∀ y, P (n y) (r y) (k y) ≤ A * (sz y + 1) ^ a := by
  obtain ⟨A, a, hA⟩ := hP
  refine ⟨A, a, fun y => (hA _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  have := Mn_le_Ψ (n y) (r y) (k y); have := hΨ y; omega
theorem agmLevel_certN : CertN fun n _ _ => AGM.agmLevel n :=
  certN_of fun _ hΨ => agmLevel_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem agmL_certN : CertN fun n _ _ => AGM.agmL n :=
  certN_of fun _ hΨ => agmL_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem finB_certN : CertN fun n _ _ => finB n :=
  certN_of fun _ hΨ => finB_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem finD1_certN : CertN fun n _ _ => finD1 n :=
  certN_of fun _ hΨ => finD1_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem dLev_certN : CertN fun n _ _ => GF.d (AGM.agmLevel n) :=
  certN_of fun _ hΨ => dl_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem k2L_certN : CertN fun n r _ => K2.k2L n r :=
  certN_of fun _ hΨ => k2L_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem k2h_certN : CertN fun _ r _ => K2.k2h r :=
  certN_of fun _ hΨ => k2h_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem k2B_certN : CertN fun n r _ => K2.k2B n r :=
  certN_of fun _ hΨ => k2B_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem k2BF_certN : CertN fun n _ _ => K2.k2BF n :=
  certN_of fun _ hΨ => k2BF_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem k2SK_certN : CertN fun n r _ => K2.k2S n (K2.k2P n r) :=
  certN_of fun _ hΨ => k2S_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
    (k2P_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ)
theorem k2SF_certN : CertN fun n r _ => K2.k2S n (K2.k2PF n r) :=
  certN_of fun _ hΨ => k2S_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
    (k2PF_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ)
theorem finNR_certN : CertN fun n _ _ => finNR n :=
  certN_of fun _ hΨ => finNR_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem nRK_certN : CertN fun n r _ => nRK n r :=
  certN_of fun _ hΨ => nRK_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem nRF_certN : CertN fun n _ _ => nRF n :=
  certN_of fun _ hΨ => nRF_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem finN_certN : CertN fun n r k => finN n r k :=
  certN_of fun _ hΨ => finN_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem k2N_certN : CertN fun n r _ => k2N n r :=
  certN_of fun _ hΨ => k2N_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem finTB_certN : CertN fun n r k => finT n r k * finBits n r k :=
  certN_of fun _ hΨ => finTB_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem nCol_certN : CertN fun n r _ => nCol n r :=
  certN_of fun _ hΨ => nCol_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem nPK_certN : CertN fun n r _ => nPK n r :=
  certN_of fun _ hΨ => nPK_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem nSd_certN : CertN fun n r _ => nSd n r :=
  certN_of fun _ hΨ => nSd_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
theorem nPF_certN : CertN fun n r _ => nPF n r :=
  certN_of fun _ hΨ => nPF_w (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.snd' (PL.snd' PL.id)) hΨ
section R
variable {sz : ℕ × ℕ × ℕ × List Bool → ℕ}
theorem hnR : PL sz (fun y : ℕ × ℕ × ℕ × List Bool => y.1) encMI tNat := PL.fst' PL.id
theorem hrR : PL sz (fun y : ℕ × ℕ × ℕ × List Bool => y.2.1) encMI tNat := PL.fst' (PL.snd' PL.id)
theorem hkR : PL sz (fun y : ℕ × ℕ × ℕ × List Bool => y.2.2.1) encMI tNat :=
  PL.fst' (PL.snd' (PL.snd' PL.id))
theorem hρR : PL sz (fun y : ℕ × ℕ × ℕ × List Bool => y.2.2.2) encMI tBits :=
  PL.snd' (PL.snd' (PL.snd' PL.id))
end R
def BfinPrime (n r k : ℕ) : ℕ :=
  (finT n r k + 1) * (Nat.size (finT n r k) + 1) + finT n r k * (2 * finBits n r k + 1)
theorem BfinPrime_Pl : Pl BfinPrime :=
  Pl.of_Lg ((Lg.rng finT_Lg).add (finT_Lg.mul (((Lg.const 2).mul finBits_Lg).add (Lg.const 1))))
theorem finPrimeL_cert : CertR tNat CORE.finPrimeL := by
  refine certR_of BfinPrime BfinPrime_Pl fun sz hΨ hB => ?_
  obtain ⟨A, a, hA⟩ := pp_le_sz finPP_Pp hΨ
  have h := primeW hρR (finPP_w hnR hrR hkR hΨ) (finBits_w hnR hrR hkR hΨ) (finT_w hnR hrR hkR hΨ)
    (fun y => by have := hB y; unfold BfinPrime at this; omega)
    (fun y => by have := hB y; unfold BfinPrime at this; omega)
    (fun y => by unfold finPP FIN.finP; positivity) A a hA
  exact h.congr fun y => by rw [CORE.finPrimeL]
def Bcut (L B S : ℕ) : ℕ :=
  (L + 1) * (Nat.size L + 1) + ((B + 1) * (Nat.size B + 1) + B * (6 * S + 1)) +
    L * (2 * (B * (6 * S + 1)) + 1)
theorem Bcut_Lg {L B S : ℕ → ℕ → ℕ → ℕ} (hL : Lg L) (hB : Lg B) (hS : Lg S) :
    Lg (fun n r k => Bcut (L n r k) (B n r k) (S n r k)) :=
  ((Lg.rng hL).add ((Lg.rng hB).add (hB.mul (((Lg.const 6).mul hS).add (Lg.const 1))))).add
    (hL.mul (((Lg.const 2).mul (hB.mul (((Lg.const 6).mul hS).add (Lg.const 1)))).add (Lg.const 1)))
  |>.mono fun _ _ _ => le_rfl
theorem finSeeds_cert : CertR (encList (encList eBL)) CORE.finSeeds := by
  refine certR_of (fun n r k => Bcut (AGM.agmL n) (finB n) (finSL n r k))
    (Pl.of_Lg (Bcut_Lg agmL_Lg finB_Lg finSL_Lg)) fun sz hΨ hB => ?_
  have h := cutW (agmL_w hnR hrR hkR hΨ) (finB_w hnR hrR hkR hΨ) (finSL_w hnR hrR hkR hΨ)
    (dropW hρR (finTB_w hnR hrR hkR hΨ))
    (fun y => by have := hB y; unfold Bcut at this; omega)
    (fun y => by have := hB y; unfold Bcut at this; omega)
    (fun y => by have := hB y; unfold Bcut at this; omega)
  exact h.congr fun y => rfl
theorem cb2W {sz : ℕ × ℕ × ℕ × List Bool → ℕ} (hΨ : ∀ y, Ψ y.1 y.2.1 y.2.2.1 ≤ sz y) :
    PL sz (fun y => cb2 y.1 y.2.1 y.2.2.2) encMI tBits :=
  (takeW (dropW hρR (nCol_w hnR hrR hkR hΨ)) (nPK_w hnR hrR hkR hΨ)).congr fun _ => rfl
theorem cb4W {sz : ℕ × ℕ × ℕ × List Bool → ℕ} (hΨ : ∀ y, Ψ y.1 y.2.1 y.2.2.1 ≤ sz y) :
    PL sz (fun y => cb4 y.1 y.2.1 y.2.2.2) encMI tBits :=
  (takeW (dropW (dropW (dropW hρR (nCol_w hnR hrR hkR hΨ)) (nPK_w hnR hrR hkR hΨ))
    (nSd_w hnR hrR hkR hΨ)) (nPF_w hnR hrR hkR hΨ)).congr fun _ => rfl
theorem cb5W {sz : ℕ × ℕ × ℕ × List Bool → ℕ} (hΨ : ∀ y, Ψ y.1 y.2.1 y.2.2.1 ≤ sz y) :
    PL sz (fun y => cb5 y.1 y.2.1 y.2.2.2) encMI tBits :=
  (dropW (dropW (dropW (dropW hρR (nCol_w hnR hrR hkR hΨ)) (nPK_w hnR hrR hkR hΨ))
    (nSd_w hnR hrR hkR hΨ)) (nPF_w hnR hrR hkR hΨ)).congr fun _ => rfl
theorem cb1W {sz : ℕ × ℕ × ℕ × List Bool → ℕ} (hΨ : ∀ y, Ψ y.1 y.2.1 y.2.2.1 ≤ sz y) :
    PL sz (fun y => cb1 y.1 y.2.1 y.2.2.2) encMI tBits :=
  (takeW hρR (nCol_w hnR hrR hkR hΨ)).congr fun _ => rfl
theorem cb3W {sz : ℕ × ℕ × ℕ × List Bool → ℕ} (hΨ : ∀ y, Ψ y.1 y.2.1 y.2.2.1 ≤ sz y) :
    PL sz (fun y => cb3 y.1 y.2.1 y.2.2.2) encMI tBits :=
  (takeW (dropW (dropW hρR (nCol_w hnR hrR hkR hΨ)) (nPK_w hnR hrR hkR hΨ))
    (nSd_w hnR hrR hkR hΨ)).congr fun _ => rfl
def Bpr (P : ℕ) : ℕ :=
  (PR.primeTrials P FIN.finS + 1) * (Nat.size (PR.primeTrials P FIN.finS) + 1) +
    PR.primeTrials P FIN.finS * (2 * PR.primeBits P + 1)
theorem Bpr_Lg {P : ℕ → ℕ → ℕ → ℕ} (hP : Pp P) : Lg (fun n r k => Bpr (P n r k)) :=
  ((Lg.rng (primeTrials_Lg hP)).add ((primeTrials_Lg hP).mul
    (((Lg.const 2).mul (primeBits_Lg hP)).add (Lg.const 1)))).mono fun _ _ _ => le_rfl
theorem primeLW {sz : ℕ × ℕ × ℕ × List Bool → ℕ} (hΨ : ∀ y, Ψ y.1 y.2.1 y.2.2.1 ≤ sz y)
    {P : ℕ → ℕ → ℕ → ℕ} (hPp : Pp P) (hpos : ∀ n r k, 0 < P n r k)
    (hP : PL sz (fun y => P y.1 y.2.1 y.2.2.1) encMI tNat) {l : ℕ × ℕ × ℕ × List Bool → List Bool}
    (hl : PL sz l encMI tBits) (hB : ∀ y, Bpr (P y.1 y.2.1 y.2.2.1) ≤ sz y) :
    PL sz (fun y => CORE.primeL (P y.1 y.2.1 y.2.2.1) (l y)) encMI tNat := by
  obtain ⟨A, a, hA⟩ := pp_le_sz hPp hΨ
  have hT := PL.ls (f := fun p : ℕ × ℕ => PR.primeTrials p.1 p.2) IMPL.PR.primeTrials_ls
    (hP.prod (PL.const (encOut := tNat) FIN.finS))
  have hb := PL.ls (f := PR.primeBits) IMPL.PR.primeBits_ls hP
  have h := primeW hl hP hb hT
    (fun y => by have := hB y; unfold Bpr at this; dsimp only; omega)
    (fun y => by have := hB y; unfold Bpr at this; dsimp only; omega) (fun y => hpos _ _ _) A a hA
  exact h.congr fun y => by rw [CORE.primeL]
theorem k2PrimeK_cert : CertR tNat (fun n r _ ρ => CORE.primeL (K2.k2P n r) (CORE.cb2 n r ρ)) :=
  certR_of (fun n r k => Bpr (K2.k2P n r)) (Pl.of_Lg (Bpr_Lg k2P_Pp)) fun _ hΨ hB =>
    primeLW hΨ k2P_Pp (fun n r _ => by unfold K2.k2P FIN.finP; positivity)
      (k2P_w hnR hrR hkR hΨ) (cb2W hΨ) hB
theorem k2PrimeF_cert : CertR tNat (fun n r _ ρ => CORE.primeL (K2.k2PF n r) (CORE.cb4 n r ρ)) :=
  certR_of (fun n r k => Bpr (K2.k2PF n r)) (Pl.of_Lg (Bpr_Lg k2PF_Pp)) fun _ hΨ hB =>
    primeLW hΨ k2PF_Pp (fun n r _ => by unfold K2.k2PF FIN.finP; positivity)
      (k2PF_w hnR hrR hkR hΨ) (cb4W hΨ) hB
theorem k2SeedsF_cert : CertR (encList (encList eBL))
    (fun n r _ ρ => AGM.cutSeeds (AGM.agmL n) (K2.k2BF n) (K2.k2S n (K2.k2PF n r)) (CORE.cb5 n r ρ)) := by
  refine certR_of (fun n r k => Bcut (AGM.agmL n) (K2.k2BF n) (K2.k2S n (K2.k2PF n r)))
    (Pl.of_Lg (Bcut_Lg agmL_Lg k2BF_Lg (k2S_Lg k2PF_Pp))) fun sz hΨ hB => ?_
  exact cutW (agmL_w hnR hrR hkR hΨ) (k2BF_w hnR hrR hkR hΨ)
    (k2S_w hnR hrR hkR hΨ (k2PF_w hnR hrR hkR hΨ)) (cb5W hΨ)
    (fun y => by have := hB y; unfold Bcut at this; omega)
    (fun y => by have := hB y; unfold Bcut at this; omega)
    (fun y => by have := hB y; unfold Bcut at this; omega)
def Bcol (n r : ℕ) : ℕ :=
  (K2.k2L n r + 1) * (Nat.size (K2.k2L n r) + 1) +
    ((n + 1) * (Nat.size n + 1) + n * (2 * k2c r + 1)) +
    K2.k2L n r * (2 * (n * (2 * k2c r + 1)) + 1)
theorem Bcol_Pl : Pl (fun n r _ => Bcol n r) :=
  ((Pl.rng k2L_Pl).add ((Pl.rng Pl.n).add (Pl.n.mul_Lg (((Lg.const 2).mul k2c_Lg).add (Lg.const 1)))) |>.add
    ((k2Ln_Pl.mul_Lg ((Lg.const 2).mul (((Lg.const 2).mul k2c_Lg).add (Lg.const 1)))).add k2L_Pl)).mono
    fun n r _ => by
      unfold Bcol
      have e : K2.k2L n r * (2 * (n * (2 * k2c r + 1)) + 1) =
          K2.k2L n r * n * (2 * (2 * k2c r + 1)) + K2.k2L n r := by ring
      rw [e]
theorem colL_cert : CertR (encList (encList tNat)) (fun n r _ ρ => CORE.colL n r (CORE.cb1 n r ρ)) := by
  refine certR_of (fun n r _ => Bcol n r) Bcol_Pl fun sz hΨ hB => ?_
  have h := colW (k2L_w hnR hrR hkR hΨ) hnR (k2c_w hnR hrR hkR hΨ) (cb1W hΨ)
    (fun y => by have := hB y; unfold Bcol at this; omega)
    (fun y => by have := hB y; unfold Bcol at this; omega)
    (fun y => by have := hB y; unfold Bcol at this; omega)
  exact h.congr fun y => rfl
abbrev encSA : ℕ × ℕ × ℕ × List Bool × ℕ × ℕ ↪ List Bool :=
  encPair tNat (encPair tNat (encPair tNat (encPair tBits (encPair tNat tNat))))
theorem seedAtK_cert : ∃ C c : ℕ, FLOW.CS (fun a : ℕ × ℕ × ℕ × List Bool × ℕ × ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
    (fun a => ((CORE.seedL a.1 a.2.1 (CORE.cb3 a.1 a.2.1 a.2.2.2.1)).getD a.2.2.2.2.1 []).getD
      a.2.2.2.2.2 []) encSA tBits := by
  obtain ⟨C, c, hC⟩ := Ψ_Pl.toΦS
  refine ⟨C, c, ?_⟩
  let sz := fun a : ℕ × ℕ × ℕ × List Bool × ℕ × ℕ => ΦS C c a.1 a.2.1 a.2.2.1
  have hΨ : ∀ y : ℕ × ℕ × ℕ × List Bool × ℕ × ℕ, Ψ y.1 y.2.1 y.2.2.1 ≤ sz y := fun y => hC _ _ _
  have hn : PL sz (fun y : ℕ × ℕ × ℕ × List Bool × ℕ × ℕ => y.1) encSA tNat := PL.fst' PL.id
  have hr : PL sz (fun y : ℕ × ℕ × ℕ × List Bool × ℕ × ℕ => y.2.1) encSA tNat := PL.fst' (PL.snd' PL.id)
  have hk : PL sz (fun y : ℕ × ℕ × ℕ × List Bool × ℕ × ℕ => y.2.2.1) encSA tNat :=
    PL.fst' (PL.snd' (PL.snd' PL.id))
  have hρ : PL sz (fun y : ℕ × ℕ × ℕ × List Bool × ℕ × ℕ => y.2.2.2.1) encSA tBits :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))
  have hi : PL sz (fun y : ℕ × ℕ × ℕ × List Bool × ℕ × ℕ => y.2.2.2.2.1) encSA tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))
  have hc : PL sz (fun y : ℕ × ℕ × ℕ × List Bool × ℕ × ℕ => y.2.2.2.2.2) encSA tNat :=
    PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))
  have h3 : PL sz (fun y : ℕ × ℕ × ℕ × List Bool × ℕ × ℕ => cb3 y.1 y.2.1 y.2.2.2.1) encSA tBits :=
    (takeW (dropW (dropW hρ (nCol_w hn hr hk hΨ)) (nPK_w hn hr hk hΨ)) (nSd_w hn hr hk hΨ)).congr
      fun _ => rfl
  exact seedAtW (k2L_w hn hr hk hΨ) (k2h_w hn hr hk hΨ)
    (k2m_w hn hr hk hΨ (k2B_w hn hr hk hΨ) (k2P_w hn hr hk hΨ)) hi hc h3
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC
def pN (a : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := a
theorem CertN.sc {f : ℕ → ℕ → ℕ → ℕ} (h : CertN f) :
    SC pN (fun a => f a.1 a.2.1 a.2.2) encNI tNat := by
  obtain ⟨C, c, h⟩ := h; exact ⟨C, c, h⟩
theorem CertR.sc {β : Type} {enc : β ↪ List Bool} {f : ℕ → ℕ → ℕ → List Bool → β} (h : CertR enc f) :
    SC pM (fun a => f a.1 a.2.1 a.2.2.1 a.2.2.2) encMI enc := by
  obtain ⟨C, c, h⟩ := h; exact ⟨C, c, h⟩
theorem SC.toCertR {β : Type} {enc : β ↪ List Bool} {f : ℕ → ℕ → ℕ → List Bool → β}
    (h : SC pM (fun a => f a.1 a.2.1 a.2.2.1 a.2.2.2) encMI enc) : CertR enc f := by
  obtain ⟨C, c, h⟩ := h; exact ⟨C, c, h⟩
theorem CertN.scM {f : ℕ → ℕ → ℕ → ℕ} (h : CertN f) :
    SC pM (fun a : ℕ × ℕ × ℕ × List Bool => f a.1 a.2.1 a.2.2.1) encMI tNat := by
  have hg : SC pM (fun a : ℕ × ℕ × ℕ × List Bool => (a.1, a.2.1, a.2.2.1)) encMI encNI :=
    SC.of_LS (LS.prod LS.fst (LS.prod (LS.fst.comp LS.snd) (LS.fst.comp (LS.snd.comp LS.snd))))
  have h2 := SC.comp (g := fun a : ℕ × ℕ × ℕ × List Bool => (a.1, a.2.1, a.2.2.1)) h.sc hg
    (fun _ => rfl)
  exact h2
theorem coreN_cert (hC : HCacheN) (hO : HOrcN) : TOPC.CoreNCert := by
  have hk : SC pN (fun a : ℕ × ℕ × ℕ => decide (a.2.2 = 2)) encNI encBool :=
    SC.ls₂ LS.natEq (SC.snd' (SC.snd' SC.id)) (SC.const 2)
  have h3 := SC.ls₂ LS.natAdd hC.sc (SC.ls₂ LS.natAdd hO.sc finN_certN.sc)
  have h := SC.ite hk k2N_certN.sc h3
  obtain ⟨C, c, h⟩ := h
  refine ⟨C, c, h.congr fun a => ?_⟩
  dsimp only
  unfold CORE.coreN CORE.coreNG
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (of_decide_eq_true h1) h2
  · exact absurd (decide_eq_true h2) h1
  · rfl
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC
section
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem replW {m x : Y → ℕ} (hm : PL sz m encY tNat) (hx : PL sz x encY tNat)
    (hr : ∀ y, (m y + 1) * (Nat.size (m y) + 1) ≤ sz y)
    (ho : ∀ y, m y * (2 * Nat.size (x y) + 1) ≤ sz y) :
    PL sz (fun y => List.replicate (m y) (x y)) encY (encList tNat) := by
  have h := PL.mapWith (szf := fun _ : ℕ × ℕ => 0) (f := fun q : ℕ × ℕ => q.1)
    (PL.of_LS LS.fst) hx (rangeW hm hr) ⟨0, fun _ _ _ => Nat.zero_le _⟩ ⟨1, fun y => by
      have := FLOW.length_encList_le_unif tNat ((List.range (m y)).map fun a => (x y, a).1)
        (Nat.size (x y)) (fun c hc => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
          rw [Turing.MultiTapeTM.encNat_apply, bits_length_eq_size])
      simp only [List.length_map, List.length_range] at this
      have := ho y
      dsimp only
      omega⟩
  exact h.congr fun y => by simp
end
theorem bnd_of_Pl {α : Type} (par : α → ℕ × ℕ × ℕ) {B : ℕ → ℕ → ℕ → ℕ} (hB : Pl B) :
    ∃ C c : ℕ, ∀ a, B (par a).1 (par a).2.1 (par a).2.2 ≤ ΦT C c (par a) := by
  obtain ⟨C, c, h⟩ := hB.toΦS; exact ⟨C, c, fun a => h _ _ _⟩
theorem SC.replicate {α : Type} {par : α → ℕ × ℕ × ℕ} {encIn : α ↪ List Bool} {m x : α → ℕ}
    (hm : SC par m encIn tNat) (hx : SC par x encIn tNat)
    (hb : ∃ C c : ℕ, ∀ a, (m a + 1) * (Nat.size (m a) + 1) + m a * (2 * Nat.size (x a) + 1) ≤
      ΦT C c (par a)) :
    SC par (fun a => List.replicate (m a) (x a)) encIn (encList tNat) := by
  obtain ⟨C₁, c₁, h₁⟩ := hm
  obtain ⟨C₂, c₂, h₂⟩ := hx
  obtain ⟨C₃, c₃, h₃⟩ := hb
  refine ⟨C₁ + C₂ + C₃, c₁ + c₂ + c₃, ?_⟩
  have h₁' := CS.liftT h₁ (C' := C₁ + C₂ + C₃) (c' := c₁ + c₂ + c₃) (by omega) (by omega)
  have h₂' := CS.liftT h₂ (C' := C₁ + C₂ + C₃) (c' := c₁ + c₂ + c₃) (by omega) (by omega)
  have hle : ∀ a, ΦT C₃ c₃ (par a) ≤ ΦT (C₁ + C₂ + C₃) (c₁ + c₂ + c₃) (par a) :=
    fun a => ΦT_mono (by omega) (by omega) _
  exact replW (sz := fun a => ΦT (C₁ + C₂ + C₃) (c₁ + c₂ + c₃) (par a)) h₁' h₂'
    (fun a => by have := h₃ a; have := hle a; omega)
    (fun a => by have := h₃ a; have := hle a; omega)
theorem primeL_lt (P : ℕ) (ρ : List Bool) (hP : 1 ≤ P) : CORE.primeL P ρ < 4 * P := by
  rw [CORE.primeL]; exact (PR.pickPrime_mem _ _ _ hP _).2
theorem finPrimeL_lt (n r k : ℕ) (ρ : List Bool) : CORE.finPrimeL n r k ρ < 4 * CORE.finPP n r k := by
  rw [CORE.finPrimeL]
  exact (PR.pickPrime_mem _ _ _ (by unfold CORE.finPP FIN.finP; exact Nat.one_le_two_pow) _).2
theorem k2P_pos (n r : ℕ) : 1 ≤ K2.k2P n r := by unfold K2.k2P FIN.finP; exact Nat.one_le_two_pow
theorem k2PF_pos (n r : ℕ) : 1 ≤ K2.k2PF n r := by unfold K2.k2PF FIN.finP; exact Nat.one_le_two_pow
def Brep (M P : ℕ) : ℕ := (M + 1) * (Nat.size M + 1) + M * (2 * Nat.size (4 * P) + 1)
theorem Brep_Pl {M P : ℕ → ℕ → ℕ → ℕ} (hM : Pl M) (hP : Pp P) :
    Pl (fun n r k => Brep (M n r k) (P n r k)) :=
  ((Pl.rng hM).add (hM.mul_Lg (((Lg.const 2).mul ((Pp.const 4).mul hP).size).add (Lg.const 1)))).mono
    fun _ _ _ => le_rfl
theorem rep_le {M P x : ℕ} (hx : x < 4 * P) :
    (M + 1) * (Nat.size M + 1) + M * (2 * Nat.size x + 1) ≤ Brep M P := by
  unfold Brep
  have := size_mono hx.le
  have : M * (2 * Nat.size x + 1) ≤ M * (2 * Nat.size (4 * P) + 1) := Nat.mul_le_mul_left _ (by omega)
  omega
theorem CertMd.toR {f : ℕ → ℕ → ℕ → List Bool → List ℕ} (h : CertMd f) : CertR (encList tNat) f := h
theorem ρM : SC pM (fun a : ℕ × ℕ × ℕ × List Bool => a.2.2.2) encMI tBits :=
  SC.snd' (SC.snd' (SC.snd' SC.id))
theorem SC.reM {β : Type} {enc : β ↪ List Bool} {f : ℕ → ℕ → ℕ → List Bool → β} (h : CertR enc f)
    {ρ' : ℕ × ℕ × ℕ × List Bool → List Bool} (hρ : SC pM ρ' encMI tBits) :
    SC pM (fun a => f a.1 a.2.1 a.2.2.1 (ρ' a)) encMI enc := by
  have hg : SC pM (fun a : ℕ × ℕ × ℕ × List Bool => (a.1, a.2.1, a.2.2.1, ρ' a)) encMI encMI :=
    SC.prod (SC.fst' SC.id) (SC.prod (SC.fst' (SC.snd' SC.id))
      (SC.prod (SC.fst' (SC.snd' (SC.snd' SC.id))) hρ))
  have h2 := SC.comp (g := fun a : ℕ × ℕ × ℕ × List Bool => (a.1, a.2.1, a.2.2.1, ρ' a)) h.sc hg
    (fun _ => rfl)
  exact h2
theorem k2Md_sc : SC pM (fun a : ℕ × ℕ × ℕ × List Bool => CORE.k2Md a.1 a.2.1 a.2.2.2) encMI
    (encList tNat) := by
  have h1 := SC.replicate nRK_certN.scM k2PrimeK_cert.sc (by
    obtain ⟨C, c, h⟩ := bnd_of_Pl pM (Brep_Pl nRK_Pl k2P_Pp)
    exact ⟨C, c, fun a => (rep_le (primeL_lt _ _ (k2P_pos _ _))).trans (h a)⟩)
  have h2 := SC.replicate nRF_certN.scM k2PrimeF_cert.sc (by
    obtain ⟨C, c, h⟩ := bnd_of_Pl pM (Brep_Pl nRF_Pl k2PF_Pp)
    exact ⟨C, c, fun a => (rep_le (primeL_lt _ _ (k2PF_pos _ _))).trans (h a)⟩)
  have h := SC.ls₂ IMPL.LS.append h1 h2
  exact h.congr fun a => by unfold CORE.k2Md; rfl
theorem finMd_sc {ρ' : ℕ × ℕ × ℕ × List Bool → List Bool} (hρ : SC pM ρ' encMI tBits) :
    SC pM (fun a => CORE.finMd a.1 a.2.1 a.2.2.1 (ρ' a)) encMI (encList tNat) := by
  have h := SC.replicate finNR_certN.scM (SC.reM finPrimeL_cert hρ) (by
    obtain ⟨C, c, h⟩ := bnd_of_Pl pM (Brep_Pl finNR_Pl finPP_Pp)
    exact ⟨C, c, fun a => (rep_le (finPrimeL_lt _ _ _ _)).trans (h a)⟩)
  exact h.congr fun a => by unfold CORE.finMd; rfl
theorem coreMd_cert (hCN : HCacheN) (hCM : HCacheMd) (hON : HOrcN) (hOM : HOrcMd) :
    TOPC.CoreMdCert := by
  have hk : SC pM (fun a : ℕ × ℕ × ℕ × List Bool => decide (a.2.2.1 = 2)) encMI encBool :=
    SC.ls₂ LS.natEq (SC.fst' (SC.snd' (SC.snd' SC.id))) (SC.const 2)
  have hNC := hCN.scM
  have hNO := hON.scM
  have hρC := SC.ls₂ lsBitsTakeN ρM hNC
  have hρD := SC.ls₂ lsBitsDropN ρM hNC
  have hρO := SC.ls₂ lsBitsTakeN hρD hNO
  have hρF := SC.ls₂ lsBitsDropN hρD hNO
  have hC := SC.reM (CertMd.toR hCM) hρC
  have hO := SC.reM (CertMd.toR hOM) hρO
  have hF := finMd_sc hρF
  have h3 := SC.ls₂ IMPL.LS.append hC (SC.ls₂ IMPL.LS.append hO hF)
  have h := SC.ite hk k2Md_sc h3
  obtain ⟨C, c, h⟩ := h
  refine ⟨C, c, h.congr fun a => ?_⟩
  dsimp only
  unfold CORE.coreMd CORE.coreMdG CORE.blkC CORE.blkO CORE.blkF
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (of_decide_eq_true h1) h2
  · exact absurd (decide_eq_true h2) h1
  · rfl
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC HypRecov.IMPL.ALG
abbrev DI := ℕ × ℕ × ℕ × List Bool × List ℕ
def FinDecCert : Prop :=
  SC (fun q : DI × List (List ℕ) => pD q.1)
    (fun q => CORE.finDecF q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2)
    (encPair encDI eDL) (encOption eNL)
def SO (n k : ℕ) (D : List (List ℕ)) : ℕ := n + k + 1 + (D.map (fun e => e.length + 1)).sum
def OutCert : Prop :=
  ∃ (Φ : ℕ × ℕ × List (List ℕ) × List ℕ → ℕ) (A a : ℕ),
    CS Φ (fun x => FIN.finalOut x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair tNat (encPair tNat (encPair eDL eNL))) tBits ∧
    ∀ n k D labels, (∀ e ∈ D, ∀ v ∈ e, v < n) →
      Φ (n, k, D, labels) ≤ A * SO n k D * (Nat.size (SO n k D) + 1) ^ a
def orcRd (od : DI) (D : List (List ℕ)) (S : List ℕ) : Option (List (List ℕ)) :=
  ORC.orcQuery od.1 od.2.1 od.2.2.1 (CORE.coreTq od.1 od.2.2.1) od.2.2.2.1 od.2.2.2.2 D S
section H
variable (H : CacheDecH)
def rdH : LoopRd H.CD DI where
  P0 := H.P0
  cnt := H.cnt
  orc := orcRd
  cs := fun x => H.cs (x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)
def szSH (x : XI H.CD DI) : ℕ := H.szC x.1 + ΦS H.C H.c x.2.2.1 x.2.2.2.1 x.2.2.2.2
def nCa (a : DI) : ℕ := (CORE.cacheComp a.1 a.2.1 a.2.2.1).N
def ρCa (a : DI) : List Bool := a.2.2.2.1.take (nCa a)
def aCa (a : DI) : ℕ := ((CORE.cacheComp a.1 a.2.1 a.2.2.1).md (ρCa a)).length
def nOa (a : DI) : ℕ := ORC.orcCoins a.1 a.2.1 a.2.2.1 (CORE.coreTq a.1 a.2.2.1)
def ρOa (a : DI) : List Bool := (a.2.2.2.1.drop (nCa a)).take (nOa a)
def bOa (a : DI) : ℕ := (ORC.orcMd a.1 a.2.1 a.2.2.1 (CORE.coreTq a.1 a.2.2.1) (ρOa a)).length
def cIn (a : DI) : DI := (a.1, a.2.1, a.2.2.1, ρCa a, a.2.2.2.2.take (aCa a))
def oIn (a : DI) : DI := (a.1, a.2.1, a.2.2.1, ρOa a, (a.2.2.2.2.drop (aCa a)).take (bOa a))
def fIn (a : DI) : DI :=
  (a.1, a.2.1, a.2.2.1, (a.2.2.2.1.drop (nCa a)).drop (nOa a), (a.2.2.2.2.drop (aCa a)).drop (bOa a))
def xI (a : DI) : XI H.CD DI := ((H.cdec (cIn a)).getD H.dflt, oIn a, a.1, a.2.1, a.2.2.1)
def DoH (a : DI) : Option (List (List ℕ)) := alg1P (rdH H) (xI H a)
def DlH (a : DI) : List (List ℕ) := (DoH H a).getD []
def loH (a : DI) : Option (List ℕ) :=
  CORE.finDecF a.1 a.2.1 a.2.2.1 (fIn a).2.2.2.1 (fIn a).2.2.2.2 (DlH H a)
def decK3F (a : DI) : List Bool :=
  if (H.cdec (cIn a)).isSome then
    if (DoH H a).isSome then
      if (loH H a).isSome then FIN.finalOut a.1 a.2.2.1 (DlH H a) ((loH H a).getD []) else []
    else []
  else []
theorem decCore_eq_K3 (n r k : ℕ) (ρ : List Bool) (vals : List ℕ) (hk : k ≠ 2) :
    CORE.decCore n r k ρ vals = decK3F H (n, r, k, ρ, vals) := by
  unfold CORE.decCore CORE.decCoreG
  rw [if_neg hk]
  have hsome := H.sem_isSome n r k (ρCa (n, r, k, ρ, vals)) (vals.take (aCa (n, r, k, ρ, vals)))
  have hsem := H.sem n r k (ρCa (n, r, k, ρ, vals)) (vals.take (aCa (n, r, k, ρ, vals)))
  show CORE.decK3 n r k ((CORE.cacheComp n r k).dec (ρCa (n, r, k, ρ, vals))
      (vals.take (aCa (n, r, k, ρ, vals))))
    (orcRd (oIn (n, r, k, ρ, vals)))
    (CORE.finDecF n r k (fIn (n, r, k, ρ, vals)).2.2.2.1 (fIn (n, r, k, ρ, vals)).2.2.2.2) = _
  unfold decK3F
  rcases hI : (CORE.cacheComp n r k).dec (ρCa (n, r, k, ρ, vals)) (vals.take (aCa (n, r, k, ρ, vals)))
    with _ | I
  · rw [hI] at hsome
    have : (H.cdec (cIn (n, r, k, ρ, vals))).isSome = false := by
      rw [show cIn (n, r, k, ρ, vals) = (n, r, k, ρCa (n, r, k, ρ, vals),
        vals.take (aCa (n, r, k, ρ, vals))) from rfl, ← hsome]; rfl
    rw [this]; rfl
  · rw [hI] at hsome
    obtain ⟨cd, hcd⟩ : ∃ cd, H.cdec (cIn (n, r, k, ρ, vals)) = some cd := by
      rcases h : H.cdec (cIn (n, r, k, ρ, vals)) with _ | cd
      · exfalso
        have : (H.cdec (n, r, k, ρCa (n, r, k, ρ, vals), vals.take (aCa (n, r, k, ρ, vals)))).isSome =
          true := by rw [← hsome]; rfl
        rw [show (n, r, k, ρCa (n, r, k, ρ, vals), vals.take (aCa (n, r, k, ρ, vals))) =
          cIn (n, r, k, ρ, vals) from rfl, h] at this
        exact absurd this (by simp)
      · exact ⟨cd, rfl⟩
    obtain ⟨hcnt, hP0, hcs⟩ := hsem I cd hI hcd
    have hx1 : (xI H (n, r, k, ρ, vals)).1 = cd := by simp [xI, hcd]
    have halg : HypRecov.ALG.alg1Dec n r k I (orcRd (oIn (n, r, k, ρ, vals))) = DoH H (n, r, k, ρ, vals) := by
      have := alg1Dec_eq_alg1P (R := rdH H) (xI H (n, r, k, ρ, vals)) I
        (by rw [hx1]; exact hcnt) (by rw [hx1]; exact hP0)
        (by
          funext P D
          show H.cs ((xI H (n, r, k, ρ, vals)).1, n, r, k) P D = _
          rw [hx1, ← hcs]; rfl)
      exact this
    rw [hcd]
    simp only [Option.isSome_some, if_true, CORE.decK3]
    rw [halg]
    rcases hD : DoH H (n, r, k, ρ, vals) with _ | D
    · rfl
    · simp only [Option.isSome_some, if_true]
      have hDl : DlH H (n, r, k, ρ, vals) = D := by simp [DlH, hD]
      have hlo : loH H (n, r, k, ρ, vals) =
          CORE.finDecF n r k (fIn (n, r, k, ρ, vals)).2.2.2.1 (fIn (n, r, k, ρ, vals)).2.2.2.2 D := by
        rw [loH, hDl]
      rw [hlo, hDl]
      rcases CORE.finDecF n r k (fIn (n, r, k, ρ, vals)).2.2.2.1 (fIn (n, r, k, ρ, vals)).2.2.2.2 D
        with _ | labs
      · rfl
      · rfl
theorem alg1P_out {CD OD : Type} {R : LoopRd CD OD}
    (hcs : ∀ x P D e, R.cs x P D = some e → e.length = x.2.2.2.1 ∧ ∀ v ∈ e, v < x.2.2.1)
    (x : XI CD OD) {D : List (List ℕ)} (h : alg1P R x = some D) :
    D.length ≤ HypRecov.ALG.Bpass x.2.2.1 x.2.2.2.2 ∧ ∀ e ∈ D, e.length = x.2.2.2.1 ∧ ∀ v ∈ e, v < x.2.2.1 := by
  rw [alg1P_eq_fold] at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  have hinv := run_inv (R := R) (x := x) (R.P0 x.1, []) hcs (inv0 x)
    (List.range (HypRecov.ALG.Bpass x.2.2.1 x.2.2.2.2))
  obtain ⟨-, -, h3, h4⟩ := hinv
  rw [List.length_range] at h3
  refine ⟨by rw [List.length_map]; exact h3, fun e he => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
  exact ⟨(h4 q hq).2.1, (h4 q hq).2.2⟩
theorem DlH_out (a : DI) : (DlH H a).length ≤ HypRecov.ALG.Bpass a.1 a.2.2.1 ∧
    ∀ e ∈ DlH H a, e.length = a.2.1 ∧ ∀ v ∈ e, v < a.1 := by
  unfold DlH
  rcases h : DoH H a with _ | D
  · simp
  · exact alg1P_out (R := rdH H) (fun x P D e he => H.cs_out _ P D e he) (xI H a) h
end H
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC HypRecov.IMPL.ALG
theorem ΦS_add (C₁ C₂ c n r k : ℕ) : ΦS C₁ c n r k + ΦS C₂ c n r k = ΦS (C₁ + C₂) c n r k := by
  simp only [ΦS_eq]; ring
theorem const_le_ΦS (C c n r k : ℕ) : C ≤ ΦS C c n r k := by
  rw [ΦS_eq]
  have h1 := one_le_Mn n r k
  have h2 := one_le_pow_lg n r k c
  calc C = C * 1 * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2
theorem ΦS_le_c {C c c' : ℕ} (h : c ≤ c') (n r k : ℕ) : ΦS C c n r k ≤ ΦS C c' n r k :=
  ΦS_mono le_rfl h n r k
theorem shape_of_S {S B : ℕ} (A a n r k : ℕ) (hS : S ≤ B * Mn n r k) :
    A * S * (Nat.size S + 1) ^ a ≤ ΦS (A * B * (Nat.size B + 1) ^ a) a n r k := by
  rw [ΦS_eq]
  have h1 : Nat.size S + 1 ≤ (Nat.size B + 1) * lg n r k := by
    have := size_mono hS
    have := size_mul_le B (Mn n r k)
    unfold lg
    nlinarith
  have h2 : (Nat.size S + 1) ^ a ≤ (Nat.size B + 1) ^ a * lg n r k ^ a := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h1 a
  calc A * S * (Nat.size S + 1) ^ a ≤ A * (B * Mn n r k) * ((Nat.size B + 1) ^ a * lg n r k ^ a) :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl hS) h2
    _ = A * B * (Nat.size B + 1) ^ a * Mn n r k * lg n r k ^ a := by ring
theorem loopTerm_le (n r k : ℕ) :
    16 * ((k + 2) * (n + 2) * (r + 2) * (n.bits.length + k.bits.length + 8)) ≤ ΦS 2560 1 n r k := by
  rw [ΦS_eq, pow_one]
  have h1 : (k + 2) * (n + 2) * (r + 2) ≤ 8 * Mn n r k := by
    calc (k + 2) * (n + 2) * (r + 2) ≤ (2 * (k + 1)) * (2 * (n + 1)) * (2 * (r + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = 8 * Mn n r k := by unfold Mn; ring
  have h2 : n.bits.length + k.bits.length + 8 ≤ 10 * lg n r k := by
    rw [bits_length_eq_size, bits_length_eq_size]
    have := size_mono (show n ≤ Mn n r k by have := n_le_Mn n r k; omega)
    have := size_mono (show k ≤ Mn n r k by have := k_le_Mn n r k; omega)
    unfold lg; omega
  calc 16 * ((k + 2) * (n + 2) * (r + 2) * (n.bits.length + k.bits.length + 8))
      ≤ 16 * ((8 * Mn n r k) * (10 * lg n r k)) := Nat.mul_le_mul le_rfl (Nat.mul_le_mul h1 h2)
    _ = 1280 * Mn n r k * lg n r k := by ring
    _ ≤ 2560 * Mn n r k * lg n r k := by
        have := Nat.zero_le (Mn n r k * lg n r k); nlinarith
theorem length_encDI_le {n r k : ℕ} {ρ ρ' : List Bool} {v v' : List ℕ} (hρ : ρ'.length ≤ ρ.length)
    (hv : (encList tNat v').length ≤ (encList tNat v).length) :
    (encDI (n, r, k, ρ', v')).length ≤ (encDI (n, r, k, ρ, v)).length := by
  simp only [length_encPair, Turing.MultiTapeTM.encBits_apply]
  omega
theorem length_cIn_le (a : DI) : (encDI (cIn a)).length ≤ (encDI a).length :=
  length_encDI_le (by simp [cIn, ρCa]) (length_encList_take_le _ _)
theorem CertN.scK {f : ℕ → ℕ → ℕ → ℕ} (h : CertN f) :
    SC (fun t : ℕ × ℕ × ℕ => t) (fun t => f t.1 t.2.1 t.2.2) encNI tNat := h
theorem CertMd.scK {f : ℕ → ℕ → ℕ → List Bool → List ℕ} (h : CertMd f) :
    SC pM (fun a => f a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat) := h
theorem CertG.scK {f : ℕ → ℕ → ℕ → List Bool → ℕ → List ℕ → ℕ} (h : CertG f) :
    SC (fun a : ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ => (a.1, a.2.1, a.2.2.1))
      (fun a => f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) encGI tNat := h
section Proj
theorem sc_n : SC pD (fun a : DI => a.1) encDI tNat := SC.of_LS LS.fst
theorem sc_r : SC pD (fun a : DI => a.2.1) encDI tNat := SC.of_LS (LS.fst.comp LS.snd)
theorem sc_k : SC pD (fun a : DI => a.2.2.1) encDI tNat := SC.of_LS (LS.fst.comp (LS.snd.comp LS.snd))
theorem sc_ρ : SC pD (fun a : DI => a.2.2.2.1) encDI tBits :=
  SC.of_LS (LS.fst.comp (LS.snd.comp (LS.snd.comp LS.snd)))
theorem sc_v : SC pD (fun a : DI => a.2.2.2.2) encDI (encList tNat) :=
  SC.of_LS (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd)))
theorem sc_nrk : SC pD (fun a : DI => (a.1, a.2.1, a.2.2.1)) encDI encNI :=
  sc_n.prod (sc_r.prod sc_k)
end Proj
section Blocks
variable (hCN : HCacheN) (hCM : HCacheMd) (hON : HOrcN) (hOM : HOrcMd)
include hCN hCM hON hOM
theorem sc_blocks :
    SC pD cIn encDI encDI ∧ SC pD oIn encDI encDI ∧ SC pD fIn encDI encDI := by
  have hNC := SC.comp (g := fun a : DI => (a.1, a.2.1, a.2.2.1)) hCN.scK sc_nrk (fun _ => rfl)
  have hNO := SC.comp (g := fun a : DI => (a.1, a.2.1, a.2.2.1)) hON.scK sc_nrk (fun _ => rfl)
  have hρC := SC.ls₂ lsBitsTakeN sc_ρ hNC
  have hρD := SC.ls₂ lsBitsDropN sc_ρ hNC
  have hρO := SC.ls₂ lsBitsTakeN hρD hNO
  have hρF := SC.ls₂ lsBitsDropN hρD hNO
  have hmdC := SC.comp hCM.scK (sc_n.prod (sc_r.prod (sc_k.prod hρC))) (fun _ => rfl)
  have haC := SC.ls FLOW.LS.length hmdC
  have hmdO := SC.comp hOM.scK (sc_n.prod (sc_r.prod (sc_k.prod hρO))) (fun _ => rfl)
  have hbO := SC.ls FLOW.LS.length hmdO
  have hvC := SC.ls₂ lsTakeN sc_v haC
  have hvD := SC.ls₂ lsDropN sc_v haC
  have hvO := SC.ls₂ lsTakeN hvD hbO
  have hvF := SC.ls₂ lsDropN hvD hbO
  have h1 := sc_n.prod (sc_r.prod (sc_k.prod (hρC.prod hvC)))
  have h2 := sc_n.prod (sc_r.prod (sc_k.prod (hρO.prod hvO)))
  have h3 := sc_n.prod (sc_r.prod (sc_k.prod (hρF.prod hvF)))
  dsimp only at h1 h2 h3
  exact ⟨h1, h2, h3⟩
end Blocks
section Loop
variable (H : CacheDecH)
theorem loopCert_H {Co co : ℕ}
    (hO : CS (fun q : DI × List (List ℕ) × List ℕ => ΦS Co co q.1.1 q.1.2.1 q.1.2.2.1)
      (fun q => orcRd q.1 q.2.1 q.2.2) (encPair encDI (encPair eDL eNL)) (encOption eDL)) :
    LoopCert H.encCD encDI H.szC (fun od : DI => ΦS Co co od.1 od.2.1 od.2.2.1) (szSH H) (rdH H) where
  P0 := H.P0_pl
  cnt := H.cnt_pl
  orc := hO
  cs := by
    have hg : PL (fun q : XI H.CD DI × List ℕ × List (List ℕ) => szSH H q.1)
        (fun q => ((q.1.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2), q.2))
        (encPair (encXI H.encCD encDI) (encPair eNL eDL))
        (encPair (encPair H.encCD (encPair tNat (encPair tNat tNat))) (encPair eNL eDL)) :=
      PL.of_LS ((LS.fst.comp LS.fst |>.prod ((LS.fst.comp (LS.snd.comp (LS.snd.comp LS.fst))).prod
        ((LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.fst)))).prod
          (LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.fst))))))).prod LS.snd)
    exact PL.comp_le H.cs_pl hg (fun q => le_rfl)
  cs_out := fun x P D e he => H.cs_out _ P D e he
theorem ΦL_xI_le (Co co : ℕ) (a : DI) :
    ΦL H.szC (fun od : DI => ΦS Co co od.1 od.2.1 od.2.2.1) (szSH H) (rdH H) (xI H a) ≤
      ΦT (7 * H.C + Co + 2560) (H.c + co + 1) (pD a) + 3 * H.C * (encDI a).length := by
  obtain ⟨n, r, k, ρ, v⟩ := a
  set cd := (H.cdec (cIn (n, r, k, ρ, v))).getD H.dflt with hcd
  have hb : H.szC cd + (H.P0 cd).length * ((maxL (H.P0 cd)).bits.length + 1) ≤
      ΦS H.C H.c n r k + H.C * (encDI (n, r, k, ρ, v)).length + H.C := by
    rcases h : H.cdec (cIn (n, r, k, ρ, v)) with _ | cd'
    · have : cd = H.dflt := by rw [hcd, h]; rfl
      rw [this]; have := H.dflt_le; omega
    · have : cd = cd' := by rw [hcd, h]; rfl
      rw [this]
      have h1 : H.szC cd' + (H.P0 cd').length * ((maxL (H.P0 cd')).bits.length + 1) ≤
          ΦS H.C H.c n r k + H.C * (encDI (cIn (n, r, k, ρ, v))).length := H.szC_le _ cd' h
      have h2 := length_cIn_le (n, r, k, ρ, v)
      have h3 := Nat.mul_le_mul_left H.C h2
      omega
  have hl := loopTerm_le n r k
  have hC := const_le_ΦS H.C H.c n r k
  show H.szC cd + ΦS Co co n r k + (H.szC cd + ΦS H.C H.c n r k) +
      ΦA (H.P0 cd) n r k ≤ ΦS (7 * H.C + Co + 2560) (H.c + co + 1) n r k + 3 * H.C * _
  unfold ΦA
  have e1 := ΦS_le_c (C := H.C) (show H.c ≤ H.c + co + 1 by omega) n r k
  have e2 := ΦS_le_c (C := Co) (show co ≤ H.c + co + 1 by omega) n r k
  have e3 := ΦS_le_c (C := 2560) (show 1 ≤ H.c + co + 1 by omega) n r k
  have e4 := ΦS_add (7 * H.C) Co (H.c + co + 1) n r k
  have e5 := ΦS_add (7 * H.C + Co) 2560 (H.c + co + 1) n r k
  have e6 : ΦS (7 * H.C) (H.c + co + 1) n r k = 7 * ΦS H.C (H.c + co + 1) n r k := by
    simp only [ΦS_eq]; ring
  have e7 : 3 * H.C * (encDI (n, r, k, ρ, v)).length = 3 * (H.C * (encDI (n, r, k, ρ, v)).length) := by
    ring
  rw [e7]
  omega
end Loop
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC HypRecov.IMPL.ALG
def K2DecCert : Prop :=
  SC pD (fun a : DI => CORE.k2DecL a.1 a.2.1 a.2.2.2.1 a.2.2.2.2) encDI tBits
section H
variable (H : CacheDecH)
theorem SO_DlH_le (a : DI) : SO a.1 a.2.2.1 (DlH H a) ≤ 6 * Mn a.1 a.2.1 a.2.2.1 := by
  obtain ⟨n, r, k, ρ, v⟩ := a
  obtain ⟨hlen, hout⟩ := DlH_out H (n, r, k, ρ, v)
  simp only at hlen hout ⊢
  have hsum : ((DlH H (n, r, k, ρ, v)).map (fun e => e.length + 1)).sum ≤
      (DlH H (n, r, k, ρ, v)).length * (r + 1) := by
    have := List.sum_le_card_nsmul ((DlH H (n, r, k, ρ, v)).map (fun e => e.length + 1)) (r + 1)
      (fun x hx => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        rw [(hout e he).1])
    simpa using this
  have hB := Bpass_le n k
  have h1 : (DlH H (n, r, k, ρ, v)).length * (r + 1) ≤ (k + 2) * (n + 2) * (r + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (k + 2) * (n + 2) * (r + 1) ≤ 4 * Mn n r k := by
    calc (k + 2) * (n + 2) * (r + 1) ≤ (2 * (k + 1)) * (2 * (n + 1)) * (r + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
      _ = 4 * Mn n r k := by unfold Mn; ring
  have h3 := n_le_Mn n r k
  have h4 := k_le_Mn n r k
  unfold SO
  omega
theorem decK3F_sc (hCN : HCacheN) (hCM : HCacheMd) (hON : HOrcN) (hOM : HOrcMd) (hOQ : HOrcQ)
    (hFin : FinDecCert) (hOut : OutCert) : SC pD (decK3F H) encDI tBits := by
  obtain ⟨hcIn, hoIn, hfIn⟩ := sc_blocks hCN hCM hON hOM
  obtain ⟨Co, co, hO⟩ := hOQ
  have hLC := loopCert_H H (Co := Co) (co := co) hO
  have hAlg := alg1P_pl hLC
  have hdec : SC pD H.cdec encDI (encOption H.encCD) := ⟨H.C, H.c, H.dec_cs⟩
  have hcdo := SC.comp (g := cIn) hdec hcIn (fun _ => by simp only [pD, cIn])
  have hxI := (SC.ls (LS.optionGetD H.dflt) hcdo).prod (hoIn.prod sc_nrk)
  have hDo := SC.compCS hAlg hxI ⟨7 * H.C + Co + 2560 + 3 * H.C, H.c + co + 1, fun a => by
    have h1 := ΦL_xI_le H Co co a
    have h2 := ΦT_mono (C := 7 * H.C + Co + 2560) (C' := 7 * H.C + Co + 2560 + 3 * H.C)
      (c := H.c + co + 1) (c' := H.c + co + 1) (by omega) le_rfl (pD a)
    have h3 : 3 * H.C * (encDI a).length ≤ (7 * H.C + Co + 2560 + 3 * H.C) * (encDI a).length :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans h1 (by omega)⟩
  have hDl := SC.ls (LS.optionGetD []) hDo
  try dsimp only at hDl
  have hlo := SC.comp (g := fun a : DI => (fIn a, DlH H a)) hFin (hfIn.prod hDl) (fun _ => by simp only [pD, fIn])
  obtain ⟨Φo, A, e, hOc, hOb⟩ := hOut
  have hlabs := SC.ls (LS.optionGetD []) hlo
  have hout := SC.compCS hOc (sc_n.prod (sc_k.prod (hDl.prod hlabs)))
    ⟨A * 6 * (Nat.size 6 + 1) ^ e, e, fun a => by
      have h1 := hOb a.1 a.2.2.1 (DlH H a) ((loH H a).getD [])
        (fun x hx v hv => ((DlH_out H a).2 x hx).2 v hv)
      have h2 := shape_of_S A e a.1 a.2.1 a.2.2.1 (SO_DlH_le H a)
      exact le_trans h1 (le_trans h2 (Nat.le_add_right _ _))⟩
  have hb1 := SC.ls LS.optionIsSome hcdo
  have hb2 := SC.ls LS.optionIsSome hDo
  have hb3 := SC.ls LS.optionIsSome hlo
  have h := SC.ite hb1 (SC.ite hb2 (SC.ite hb3 hout (SC.const [])) (SC.const [])) (SC.const [])
  dsimp only at h
  exact h
end H
theorem decCore_cert_of (H : CacheDecH) (hCN : HCacheN) (hCM : HCacheMd) (hON : HOrcN) (hOM : HOrcMd)
    (hOQ : HOrcQ) (hFin : FinDecCert) (hOut : OutCert) (hK2 : K2DecCert) : DecCoreCert := by
  have hK3 := decK3F_sc H hCN hCM hON hOM hOQ hFin hOut
  have hb : SC pD (fun a : DI => decide (a.2.2.1 = 2)) encDI encBool :=
    SC.of_LS (LS.eq' (LS.fst.comp (LS.snd.comp LS.snd)) (LS.const 2))
  have h := SC.ite hb hK2 hK3
  obtain ⟨C, c, h⟩ := h
  refine ⟨C, c, h.congr fun a => ?_⟩
  obtain ⟨n, r, k, ρ, v⟩ := a
  by_cases hk : k = 2
  · subst hk
    simp only [decide_true, if_true]
    unfold CORE.decCore CORE.decCoreG
    rw [if_pos rfl]
    rfl
  · simp only [hk, decide_false]
    exact (decCore_eq_K3 H n r k ρ v hk).symm
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC HypRecov.IMPL.ALG
def finK2F (n r : ℕ) (ρ : List Bool) (vals : List ℕ) (D : List (List ℕ)) : Option (List ℕ) :=
  FIN.finComp n (AGM.agmLevel n) (AGM.agmL n) (K2.k2BF n) (CORE.primeL (K2.k2PF n r) (CORE.cb4 n r ρ))
    (AGM.cutSeeds (AGM.agmL n) (K2.k2BF n) (K2.k2S n (K2.k2PF n r)) (CORE.cb5 n r ρ))
    (CORE.unflat (CORE.primeL (K2.k2PF n r) (CORE.cb4 n r ρ)) n (AGM.agmL n) (K2.k2BF n) (CORE.finD1 n)
      (vals.drop (CORE.nRK n r))) D
def FinK2Cert : Prop :=
  SC (fun q : DI × List (List ℕ) => pD q.1)
    (fun q => finK2F q.1.1 q.1.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2)
    (encPair encDI eDL) (encOption eNL)
def k2DL (n r : ℕ) (ρ : List Bool) (vals : List ℕ) : List (List ℕ) :=
  K2.bridges n r (K2.k2Cert (CORE.primeL (K2.k2P n r) (CORE.cb2 n r ρ)) n (AGM.agmLevel n) (AGM.agmL n)
    (K2.k2B n r) (K2.k2S n (K2.k2P n r)) (K2.k2L n r) (K2.k2h r) (CORE.colL n r (CORE.cb1 n r ρ))
    (CORE.seedL n r (CORE.cb3 n r ρ))
    (CORE.unflatK (CORE.primeL (K2.k2P n r) (CORE.cb2 n r ρ)) n (K2.k2L n r) (K2.k2h r) (AGM.agmL n)
      (K2.k2B n r) (CORE.finD1 n) (CORE.colL n r (CORE.cb1 n r ρ)) (vals.take (CORE.nRK n r))))
theorem k2DecL_eq (n r : ℕ) (ρ : List Bool) (vals : List ℕ) :
    CORE.k2DecL n r ρ vals =
      match finK2F n r ρ vals (k2DL n r ρ vals) with
      | some lab => FIN.finalOut n 2 (k2DL n r ρ vals) lab
      | none => [] := rfl
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC HypRecov.IMPL.ALG
theorem finCompN_sc {α : Type} {encIn : α ↪ List Bool} {par : α → ℕ × ℕ × ℕ} {g : α → FCI}
    (hg : SC par g encIn encFCI) {P Bf : ℕ → ℕ → ℕ → ℕ} (hP : Pp P) (hB : Lg Bf)
    (hgp : ∀ a, (g a).1 ≤ P (par a).1 (par a).2.1 (par a).2.2)
    (hgn : ∀ a, (g a).2.1 = (par a).1) (hgl : ∀ a, (g a).2.2.1 = AGM.agmLevel (par a).1)
    (hgL : ∀ a, (g a).2.2.2.1 = AGM.agmL (par a).1)
    (hgB : ∀ a, (g a).2.2.2.2.1 = Bf (par a).1 (par a).2.1 (par a).2.2)
    (hgD : ∀ a, (g a).2.2.2.2.2.1 = CORE.finD1 (par a).1) :
    SC par (fun a => finCompN (g a).1 (g a).2.1 (g a).2.2.1 (g a).2.2.2.1 (g a).2.2.2.2.1 (g a).2.2.2.2.2.1
      (g a).2.2.2.2.2.2.1 (g a).2.2.2.2.2.2.2.1 (g a).2.2.2.2.2.2.2.2) encIn (encList tNat) := by
  obtain ⟨C, c, hT⟩ := (T_Pl hP hB).toΦS
  have hf : CS szF (fun y : FCI => finCompN y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1
      y.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.1 y.2.2.2.2.2.2.2.2) encFCI (encList tNat) := finCompN_pl
  refine SC.compCS hf hg ⟨C, c, fun a => ?_⟩
  have h1 := szF_mono (g a) _ (hgp a)
  rw [hgn, hgl, hgL, hgB, hgD] at h1
  have h2 := gB_le_T (P (par a).1 (par a).2.1 (par a).2.2) (par a).1 (AGM.agmLevel (par a).1)
    (AGM.agmL (par a).1) (Bf (par a).1 (par a).2.1 (par a).2.2) (CORE.finD1 (par a).1)
  have h3 := hT (par a).1 (par a).2.1 (par a).2.2
  have h4 : ΦT C c (par a) = ΦS C c (par a).1 (par a).2.1 (par a).2.2 := rfl
  omega
theorem SC.liftD {β : Type} {e : β ↪ List Bool} {f : DI → β} (h : SC pD f encDI e) :
    SC (fun q : DI × List (List ℕ) => pD q.1) (fun q => f q.1) (encPair encDI eDL) e :=
  SC.comp (g := fun q : DI × List (List ℕ) => q.1) h (SC.of_LS LS.fst) (fun _ => rfl)
theorem sc_mi : SC pD (fun a : DI => ((a.1, a.2.1, a.2.2.1, a.2.2.2.1) : ℕ × ℕ × ℕ × List Bool)) encDI encMI :=
  sc_n.prod (sc_r.prod (sc_k.prod sc_ρ))
theorem CertR.di {β : Type} {e : β ↪ List Bool} {f : ℕ → ℕ → ℕ → List Bool → β} (h : CertR e f) :
    SC pD (fun a : DI => f a.1 a.2.1 a.2.2.1 a.2.2.2.1) encDI e :=
  SC.comp (g := fun a : DI => ((a.1, a.2.1, a.2.2.1, a.2.2.2.1) : ℕ × ℕ × ℕ × List Bool)) h.sc sc_mi
    (fun _ => rfl)
theorem CertN.di {f : ℕ → ℕ → ℕ → ℕ} (h : CertN f) : SC pD (fun a : DI => f a.1 a.2.1 a.2.2.1) encDI tNat :=
  SC.comp (g := fun a : DI => (a.1, a.2.1, a.2.2.1)) h.sc sc_nrk (fun _ => rfl)
def gFin (q : DI × List (List ℕ)) : FCI :=
  (CORE.finPrimeL q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1, q.1.1, AGM.agmLevel q.1.1, AGM.agmL q.1.1,
    CORE.finB q.1.1, CORE.finD1 q.1.1, CORE.finSeeds q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1, q.1.2.2.2.2, q.2)
theorem finDecCert : FinDecCert := by
  have hg : SC (fun q : DI × List (List ℕ) => pD q.1) gFin (encPair encDI eDL) encFCI :=
    (SC.liftD (CertR.di finPrimeL_cert)).prod ((SC.liftD sc_n).prod
      ((SC.liftD (CertN.di agmLevel_certN)).prod ((SC.liftD (CertN.di agmL_certN)).prod
      ((SC.liftD (CertN.di finB_certN)).prod ((SC.liftD (CertN.di finD1_certN)).prod
      ((SC.liftD (CertR.di finSeeds_cert)).prod ((SC.liftD sc_v).prod (SC.of_LS LS.snd))))))))
  have hP : Pp (fun n r k => 4 * CORE.finPP n r k) := (Pp.const 4).mul finPP_Pp
  have h := finCompN_sc hg hP finB_Lg (fun q => (finPrimeL_lt _ _ _ _).le) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have h2 := SC.ls LS.someP h
  refine h2.congr fun q => ?_
  exact (finDecF_eqN _ _ _ _ _ _).symm
def gK2 (q : DI × List (List ℕ)) : FCI :=
  (CORE.primeL (K2.k2PF q.1.1 q.1.2.1) (CORE.cb4 q.1.1 q.1.2.1 q.1.2.2.2.1), q.1.1, AGM.agmLevel q.1.1,
    AGM.agmL q.1.1, K2.k2BF q.1.1, CORE.finD1 q.1.1,
    AGM.cutSeeds (AGM.agmL q.1.1) (K2.k2BF q.1.1) (K2.k2S q.1.1 (K2.k2PF q.1.1 q.1.2.1))
      (CORE.cb5 q.1.1 q.1.2.1 q.1.2.2.2.1),
    q.1.2.2.2.2.drop (CORE.nRK q.1.1 q.1.2.1), q.2)
theorem finK2F_eqN (n r : ℕ) (ρ : List Bool) (vals : List ℕ) (D : List (List ℕ)) :
    finK2F n r ρ vals D = some (finCompN (CORE.primeL (K2.k2PF n r) (CORE.cb4 n r ρ)) n (AGM.agmLevel n)
      (AGM.agmL n) (K2.k2BF n) (CORE.finD1 n)
      (AGM.cutSeeds (AGM.agmL n) (K2.k2BF n) (K2.k2S n (K2.k2PF n r)) (CORE.cb5 n r ρ))
      (vals.drop (CORE.nRK n r)) D) := by
  have : Fact (CORE.primeL (K2.k2PF n r) (CORE.cb4 n r ρ)).Prime :=
    ⟨by rw [CORE.primeL]; exact PR.pickPrime_prime _ _ _ _⟩
  exact finComp_eqN n (AGM.agmLevel n) (AGM.agmL n) (K2.k2BF n) (CORE.finD1 n) rfl _ _ D
theorem finK2Cert : FinK2Cert := by
  have hv : SC pD (fun a : DI => a.2.2.2.2.drop (CORE.nRK a.1 a.2.1)) encDI (encList tNat) :=
    SC.ls₂ lsDropN sc_v (CertN.di nRK_certN)
  have hg : SC (fun q : DI × List (List ℕ) => pD q.1) gK2 (encPair encDI eDL) encFCI :=
    (SC.liftD (CertR.di k2PrimeF_cert)).prod ((SC.liftD sc_n).prod
      ((SC.liftD (CertN.di agmLevel_certN)).prod ((SC.liftD (CertN.di agmL_certN)).prod
      ((SC.liftD (CertN.di k2BF_certN)).prod ((SC.liftD (CertN.di finD1_certN)).prod
      ((SC.liftD (CertR.di k2SeedsF_cert)).prod ((SC.liftD hv).prod (SC.of_LS LS.snd))))))))
  have hP : Pp (fun n r _ => 4 * K2.k2PF n r) := (Pp.const 4).mul k2PF_Pp
  have h := finCompN_sc (Bf := fun n _ _ => K2.k2BF n) hg hP k2BF_Lg
    (fun q => (primeL_lt _ _ (k2PF_pos _ _)).le) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have h2 := SC.ls LS.someP h
  refine h2.congr fun q => ?_
  exact (finK2F_eqN _ _ _ _ _).symm
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC
def indN (A : List ℕ) (u v : ℕ) : ℕ := if u ∈ A ∧ v ∈ A then 1 else 0
def t3c (c : ℕ) (t : IMPL.AGM.T3) : ℕ := if c = 0 then t.1 else if c = 1 then t.2.1 else t.2.2
abbrev FI := IMPL.AGM.MI × ℕ × ℕ × ℕ × List ℕ
abbrev encFI : FI ↪ List Bool :=
  encPair IMPL.AGM.encMI (encPair tNat (encPair tNat (encPair tNat (encList tNat))))
def fragN (z : FI) : ℕ :=
  (SYN.cinvN z.1.1 z.2.2.1 z.2.2.2.1 2 *
    t3c z.2.1 (IMPL.AGM.measN z.1.1 z.1.2.1 (z.1.2.2.1 * z.1.2.2.1) z.1.2.2.2.2.1
      (IMPL.AGM.incN z.1.1 z.1.2.2.1 z.1.2.2.2.1 (indN z.2.2.2.2) z.1.2.2.2.2.2.1) z.1.2.2.2.2.2.2)) % z.1.1
def ΦF (z : FI) : ℕ := IMPL.AGM.ΦM z.1 + SYN.Φq z.2.2.1 z.2.2.2.1
section
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem t3cW {c : Y → ℕ} {t : Y → IMPL.AGM.T3} (hc : PL sz c encY tNat)
    (ht : PL sz t encY IMPL.AGM.encT3) : PL sz (fun y => t3c (c y) (t y)) encY tNat := by
  have h := PL.ite (ALG.PL.natEq' hc (PL.const 0)) (PL.fst' ht)
    (PL.ite (ALG.PL.natEq' hc (PL.const 1)) (PL.fst' (PL.snd' ht)) (PL.snd' (PL.snd' ht)))
  refine h.congr fun y => ?_
  unfold t3c
  by_cases h0 : c y = 0 <;> by_cases h1 : c y = 1 <;> simp [h0, h1]
end
theorem fragN_pl : PL ΦF fragN encFI tNat := by
  have hm : PL ΦF (fun z : FI => z.1) encFI IMPL.AGM.encMI := PL.fst' PL.id
  have hA : PL (fun q : FI × ℕ × ℕ => ΦF q.1) (fun q => q.1.2.2.2.2)
      (encPair encFI (encPair tNat tNat)) (encList tNat) :=
    PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.fst' PL.id))))
  have hu : PL (fun q : FI × ℕ × ℕ => ΦF q.1) (fun q => q.2.1)
      (encPair encFI (encPair tNat tNat)) tNat := PL.fst' (PL.snd' PL.id)
  have hv : PL (fun q : FI × ℕ × ℕ => ΦF q.1) (fun q => q.2.2)
      (encPair encFI (encPair tNat tNat)) tNat := PL.snd' (PL.snd' PL.id)
  have hw0 := PL.ite (ALG.PL.and' (ALG.PL.contains' hA hu) (ALG.PL.contains' hA hv))
    (PL.const (encOut := tNat) 1) (PL.const 0)
  have hw : PL (fun q : FI × ℕ × ℕ => ΦF q.1) (fun q => indN q.1.2.2.2.2 q.2.1 q.2.2)
      (encPair encFI (encPair tNat tNat)) tNat := by
    refine hw0.congr fun q => ?_
    unfold indN
    by_cases h1 : q.2.1 ∈ q.1.2.2.2.2 <;> by_cases h2 : q.2.2 ∈ q.1.2.2.2.2 <;> simp [h1, h2]
  have hmeas := IMPL.AGM.measIncN_w (Z := FI) (m := fun z => z.1) (w := fun z => indN z.2.2.2.2) ΦF
    hm hw (fun z => by unfold ΦF; omega)
  have hc : PL ΦF (fun z : FI => z.2.1) encFI tNat := PL.fst' (PL.snd' PL.id)
  have ht := t3cW hc hmeas
  have hcinv : PL ΦF (fun z : FI => SYN.cinvN z.1.1 z.2.2.1 z.2.2.2.1 2) encFI tNat :=
    SYN.cinvN_pl.comp_le (g := fun z : FI => (z.1.1, z.2.2.1, z.2.2.2.1, 2))
      ((PL.fst' (PL.fst' PL.id)).prod ((PL.fst' (PL.snd' (PL.snd' PL.id))).prod
        ((PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))).prod (PL.const 2))))
      (fun z => by unfold ΦF; dsimp only; omega)
  have hp : PL ΦF (fun z : FI => z.1.1) encFI tNat := PL.fst' (PL.fst' PL.id)
  exact (PL.ls₂ (f := fun q : ℕ × ℕ => q.1 % q.2) HypRecov.LS.LS.natMod (ALG.PL.natMul' hcinv ht)
    hp).congr fun z => rfl
theorem triC_castT {p : ℕ} (c : ℕ) (T : IMPL.AGM.T3) :
    CORE.triC c (IMPL.AGM.castT p T) = ((t3c c T : ℕ) : ZMod p) := by
  unfold CORE.triC IMPL.AGM.castT t3c; split_ifs <;> rfl
theorem frag_val (p : ℕ) [hp : Fact p.Prime] (n l r q : ℕ) (U : List ℕ) (s : List Bool) (A : List ℕ)
    (a j c : ℕ) :
    (CORE.pairInv p r q *
        CORE.triC c (HypRecov.AGM.meas p l (n * n) s (HypRecov.AGM.inc n U (CORE.indW p A) a) j)).val =
      fragN ((p, l, n, U, s, a, j), c, r, q, A) := by
  have hp0 : 0 < p := hp.out.pos
  have hW : CORE.indW p A = fun u v => ((indN A u v : ℕ) : ZMod p) := by
    funext u v; unfold CORE.indW indN; split_ifs <;> simp
  have hx : HypRecov.AGM.inc n U (fun u v => ((indN A u v : ℕ) : ZMod p)) a =
      fun i => ((IMPL.AGM.incN p n U (indN A) a i : ℕ) : ZMod p) := by
    funext i; exact (IMPL.AGM.cast_incN hp0 n U _ a i).symm
  rw [hW, hx, ← IMPL.AGM.castT_measN hp0, triC_castT]
  unfold CORE.pairInv
  rw [← SYN.cinvN_cast p r q 2, ← Nat.cast_mul, ZMod.val_natCast]
  rfl
theorem gZ_val (p : ℕ) [Fact p.Prime] (n l L B D1 r q : ℕ) (seeds : List (List (List Bool))) (i : ℕ)
    (A : List ℕ) :
    (CORE.gZ p n l L B D1 r q seeds i A).val =
      fragN ((p, l, n, List.range n, HypRecov.AGM.seedAt seeds (i / 3 / D1 / B % L) (i / 3 / D1 % B),
        i / 3 / D1 / B / L, i / 3 % D1), i % 3, r, q, A) := by
  unfold CORE.gZ CORE.fEntry
  exact frag_val p n l r q _ _ A _ _ _
theorem gK_val (p : ℕ) [Fact p.Prime] (n r q l Lφ B S D1 : ℕ) (col : List (List ℕ))
    (seedBits : List (List (List Bool))) (i : ℕ) (A : List ℕ) :
    (CORE.gK p n r q l Lφ B S D1 col seedBits i A).val =
      fragN ((p, l, n,
        K2.sampU n col (i / 3 / D1 / B / Lφ / n) (CORE.colAt col (i / 3 / D1 / B / Lφ / n) (i / 3 / D1 / B / Lφ % n)),
        HypRecov.AGM.seedAt (K2.sampSeeds Lφ B S seedBits (i / 3 / D1 / B / Lφ / n)
          (CORE.colAt col (i / 3 / D1 / B / Lφ / n) (i / 3 / D1 / B / Lφ % n))) (i / 3 / D1 / B % Lφ)
          (i / 3 / D1 % B),
        i / 3 / D1 / B / Lφ % n, i / 3 % D1), i % 3, r, q, A) := by
  unfold CORE.gK CORE.fEntryU
  exact frag_val p n l r q _ _ A _ _ _
theorem seedAt_cut (L B S : ℕ) (bits : List Bool) (φ ρ : ℕ) :
    HypRecov.AGM.seedAt (HypRecov.AGM.cutSeeds L B S bits) φ ρ =
      if φ < L ∧ ρ < B then (bits.drop ((φ * B + ρ) * S)).take S else [] := by
  unfold HypRecov.AGM.seedAt HypRecov.AGM.cutSeeds
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
  by_cases h1 : φ < L <;> by_cases h2 : ρ < B <;> simp [h1, h2]
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC
def pG (a : ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ) : ℕ × ℕ × ℕ := (a.1, a.2.1, a.2.2.1)
abbrev GI := ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ
theorem gn : SC pG (fun a : GI => a.1) encGI tNat := SC.fst' SC.id
theorem gr : SC pG (fun a : GI => a.2.1) encGI tNat := SC.fst' (SC.snd' SC.id)
theorem gk : SC pG (fun a : GI => a.2.2.1) encGI tNat := SC.fst' (SC.snd' (SC.snd' SC.id))
theorem gρ : SC pG (fun a : GI => a.2.2.2.1) encGI tBits := SC.fst' (SC.snd' (SC.snd' (SC.snd' SC.id)))
theorem gi : SC pG (fun a : GI => a.2.2.2.2.1) encGI tNat :=
  SC.fst' (SC.snd' (SC.snd' (SC.snd' (SC.snd' SC.id))))
theorem gA : SC pG (fun a : GI => a.2.2.2.2.2) encGI (encList tNat) :=
  SC.snd' (SC.snd' (SC.snd' (SC.snd' (SC.snd' SC.id))))
section
variable {α : Type} {par : α → ℕ × ℕ × ℕ} {encIn : α ↪ List Bool}
theorem CertN.re {f : ℕ → ℕ → ℕ → ℕ} (h : CertN f) {n r k : α → ℕ} (hn : SC par n encIn tNat)
    (hr : SC par r encIn tNat) (hk : SC par k encIn tNat) (hpar : ∀ a, (n a, r a, k a) = par a) :
    SC par (fun a => f (n a) (r a) (k a)) encIn tNat := by
  have h2 := SC.comp (g := fun a => (n a, r a, k a)) h.sc (hn.prod (hr.prod hk)) hpar
  exact h2
theorem CertR.re {β : Type} {enc : β ↪ List Bool} {f : ℕ → ℕ → ℕ → List Bool → β} (h : CertR enc f)
    {n r k : α → ℕ} {ρ : α → List Bool} (hn : SC par n encIn tNat) (hr : SC par r encIn tNat)
    (hk : SC par k encIn tNat) (hρ : SC par ρ encIn tBits) (hpar : ∀ a, (n a, r a, k a) = par a) :
    SC par (fun a => f (n a) (r a) (k a) (ρ a)) encIn enc := by
  have h2 := SC.comp (g := fun a => (n a, r a, k a, ρ a)) h.sc (hn.prod (hr.prod (hk.prod hρ))) hpar
  exact h2
theorem rangeSC {n : α → ℕ} (hn : SC par n encIn tNat)
    (hb : ∃ C c : ℕ, ∀ a, (n a + 1) * (Nat.size (n a) + 1) ≤ ΦT C c (par a)) :
    SC par (fun a => List.range (n a)) encIn (encList tNat) := by
  obtain ⟨C₁, c₁, h₁⟩ := hn
  obtain ⟨C₂, c₂, h₂⟩ := hb
  refine ⟨C₁ + C₂, c₁ + c₂, ?_⟩
  exact rangeW (sz := fun a => ΦT (C₁ + C₂) (c₁ + c₂) (par a))
    (CS.liftT h₁ (C' := C₁ + C₂) (c' := c₁ + c₂) (by omega) (by omega))
    (fun a => (h₂ a).trans (ΦT_mono (by omega) (by omega) _))
end
theorem getDN {β : Type} {enc : β ↪ List Bool} (d : β) :
    LS (fun p : List β × ℕ => p.1.getD p.2 d) (encPair (encList enc) tNat) enc :=
  ((IMPL.LS.headD d).comp lsDropN).congr fun p => (getD_eq_headD_drop _ _ _).symm
theorem ls_qid : LS (fun p : ℕ × ℕ => HypRecov.qid p.1 p.2) (encPair tNat tNat) tNat := by
  have h1 : LS (fun p : ℕ × ℕ => 1 + Nat.clog 2 p.2) (encPair tNat tNat) tNat :=
    LS.add' (LS.const 1) (LS.clog2.comp LS.snd)
  refine (LS.ite (LS.le' LS.fst h1) LS.fst h1).congr fun p => ?_
  unfold HypRecov.qid
  by_cases h : p.1 ≤ 1 + Nat.clog 2 p.2
  · simp [h]
  · simp [h]; omega
theorem Φq_le (r q : ℕ) (hq : q ≤ r + 2) :
    SYN.Φq r q ≤ (r + 3) * (Nat.size (r + 2) + Nat.size r + 2) := by
  unfold SYN.Φq
  rw [bits_length_eq_size, bits_length_eq_size]
  have := size_mono hq
  exact Nat.mul_le_mul (by omega) (by omega)
def BF (n r : ℕ) : ℕ := wG (AGM.agmLevel n) + n + (r + 3) * (Nat.size (r + 2) + Nat.size r + 2)
theorem BF_Pl : Pl (fun n r _ => BF n r) :=
  (((Pl.of_Lg wG_Lg).add Pl.n).add ((Pl.r.add (Pl.const 3)).mul_Lg
    (((Pp.r.add (Pp.const 2)).size.add Pp.r.size).add (Lg.const 2)))).mono fun _ _ _ => le_rfl
theorem fragSC {z : GI → FI} (hz : SC pG z encGI encFI)
    (hl : ∀ a, (z a).1.2.1 = AGM.agmLevel a.1) (hn : ∀ a, (z a).1.2.2.1 = a.1)
    (hr : ∀ a, (z a).2.2.1 = a.2.1) (hq : ∀ a, (z a).2.2.2.1 ≤ a.2.1 + 2) :
    SC pG (fun a => fragN (z a)) encGI tNat := by
  obtain ⟨C, c, hC⟩ := BF_Pl.toΦS
  refine SC.compCS fragN_pl hz ⟨C, c, fun a => ?_⟩
  have h1 := hC a.1 a.2.1 a.2.2.1
  have h2 := Φq_le (z a).2.2.1 (z a).2.2.2.1 (by rw [hr a]; exact hq a)
  show IMPL.AGM.ΦM (z a).1 + SYN.Φq (z a).2.2.1 (z a).2.2.2.1 ≤
    ΦS C c a.1 a.2.1 a.2.2.1 + C * (encGI a).length
  unfold IMPL.AGM.ΦM
  unfold BF at h1
  rw [hl a, hn a]
  rw [hr a] at h2 ⊢
  have h3 := Nat.zero_le (C * (encGI a).length)
  linarith
theorem divSC {α : Type} {par : α → ℕ × ℕ × ℕ} {encIn : α ↪ List Bool} {x y : α → ℕ}
    (hx : SC par x encIn tNat) (hy : SC par y encIn tNat) :
    SC par (fun a => x a / y a) encIn tNat := SC.ls₂ LS.natDiv hx hy
theorem modSC {α : Type} {par : α → ℕ × ℕ × ℕ} {encIn : α ↪ List Bool} {x y : α → ℕ}
    (hx : SC par x encIn tNat) (hy : SC par y encIn tNat) :
    SC par (fun a => x a % y a) encIn tNat := SC.ls₂ HypRecov.LS.LS.natMod hx hy
theorem getDSC {α : Type} {par : α → ℕ × ℕ × ℕ} {encIn : α ↪ List Bool} {β : Type}
    {enc : β ↪ List Bool} (d : β) {l : α → List β} {i : α → ℕ}
    (hl : SC par l encIn (encList enc)) (hi : SC par i encIn tNat) :
    SC par (fun a => (l a).getD (i a) d) encIn enc := SC.ls₂ (getDN d) hl hi
theorem finPrimeL_prime (n r k : ℕ) (ρ : List Bool) : (CORE.finPrimeL n r k ρ).Prime := by
  rw [CORE.finPrimeL]; exact PR.pickPrime_prime _ _ _ _
theorem rngBnd : ∃ C c : ℕ, ∀ a : GI, (a.1 + 1) * (Nat.size a.1 + 1) ≤ ΦT C c (pG a) := by
  obtain ⟨C, c, h⟩ := bnd_of_Pl pG (Pl.rng Pl.n)
  exact ⟨C, c, fun a => h a⟩
theorem finG_sc {ρ' : GI → List Bool} {i' : GI → ℕ} (hρ : SC pG ρ' encGI tBits)
    (hi : SC pG i' encGI tNat) :
    SC pG (fun a => CORE.finG a.1 a.2.1 a.2.2.1 (ρ' a) (i' a) a.2.2.2.2.2) encGI tNat := by
  have hp := CertR.re finPrimeL_cert gn gr gk hρ fun _ => rfl
  have hs0 := CertR.re finSeeds_cert gn gr gk hρ fun _ => rfl
  have hl := CertN.re agmLevel_certN gn gr gk fun _ => rfl
  have hL := CertN.re agmL_certN gn gr gk fun _ => rfl
  have hB := CertN.re finB_certN gn gr gk fun _ => rfl
  have hD := CertN.re finD1_certN gn gr gk fun _ => rfl
  have hU := rangeSC gn rngBnd
  have i3 := divSC hi (SC.const 3)
  have iD := divSC i3 hD
  have iB := divSC iD hB
  have hφ := modSC iB hL
  have hρr := modSC iD hB
  have ha := divSC iB hL
  have hj := modSC i3 hD
  have hc := modSC hi (SC.const 3)
  have hs := getDSC [] (getDSC [] hs0 hφ) hρr
  have hq := SC.ls₂ ls_qid gr gk
  have hz := (hp.prod (hl.prod (gn.prod (hU.prod (hs.prod (ha.prod hj)))))).prod
    (hc.prod (gr.prod (hq.prod gA)))
  have h := fragSC hz (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun a => by dsimp only; unfold HypRecov.qid; omega)
  refine h.congr fun a => ?_
  have : Fact (CORE.finPrimeL a.1 a.2.1 a.2.2.1 (ρ' a)).Prime := ⟨finPrimeL_prime _ _ _ _⟩
  unfold CORE.finG
  rw [gZ_val]
  rfl
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC
theorem primeL_prime (P : ℕ) (ρ : List Bool) : (CORE.primeL P ρ).Prime := by
  rw [CORE.primeL]; exact PR.pickPrime_prime _ _ _ _
def sampF (t : ℕ × List ℕ × ℕ) : List ℕ := (List.range t.1).filter fun x => t.2.1.getD x 0 == t.2.2
theorem sampF_pl : PL (fun t : ℕ × List ℕ × ℕ => (t.1 + 1) * (Nat.size t.1 + 1)) sampF
    (encPair tNat (encPair (encList tNat) tNat)) (encList tNat) := by
  have hl := rangeW (sz := fun t : ℕ × List ℕ × ℕ => (t.1 + 1) * (Nat.size t.1 + 1))
    (encY := encPair tNat (encPair (encList tNat) tNat)) (PL.fst' PL.id)
    (fun _ => le_rfl)
  have ht0 := ALG.PL.natEq'
    (PL.ls₂ (getDN 0) (PL.fst' (PL.snd' (PL.fst' PL.id))) (PL.snd' PL.id))
    (PL.snd' (PL.snd' (PL.fst' PL.id)))
    (sz := fun q : (ℕ × List ℕ × ℕ) × ℕ => (q.1.1 + 1) * (Nat.size q.1.1 + 1))
    (encY := encPair (encPair tNat (encPair (encList tNat) tNat)) tNat)
  have ht : PL (fun q : (ℕ × List ℕ × ℕ) × ℕ => (q.1.1 + 1) * (Nat.size q.1.1 + 1))
      (fun q => q.1.2.1.getD q.2 0 == q.1.2.2)
      (encPair (encPair tNat (encPair (encList tNat) tNat)) tNat) encBool :=
    ht0.congr fun q => by
      dsimp only
      by_cases h : q.1.2.1.getD q.2 0 = q.1.2.2
      · rw [decide_eq_true h, beq_iff_eq.2 h]
      · rw [decide_eq_false h, beq_eq_false_iff_ne.2 h]
  exact (ALG.PL.filterW (t := fun t x => t.2.1.getD x 0 == t.2.2) hl ht).congr fun _ => rfl
theorem sampU_eq (n : ℕ) (col : List (List ℕ)) (i c : ℕ) :
    K2.sampU n col i c = sampF (n, col.getD i [], c) := rfl
theorem rngBnd' : ∃ C c : ℕ, ∀ a : GI, (a.1 + 1) * (Nat.size a.1 + 1) ≤
    ΦT C c (pG a) + C * (encGI a).length := by
  obtain ⟨C, c, h⟩ := rngBnd
  exact ⟨C, c, fun a => (h a).trans (Nat.le_add_right _ _)⟩
theorem seedAt_cut' (L B S : ℕ) (bits : List Bool) (φ ρ : ℕ) :
    HypRecov.AGM.seedAt (HypRecov.AGM.cutSeeds L B S bits) φ ρ =
      if (decide (φ < L) && decide (ρ < B)) = true then (bits.drop ((φ * B + ρ) * S)).take S else [] := by
  rw [seedAt_cut]
  by_cases h1 : φ < L <;> by_cases h2 : ρ < B <;> simp [h1, h2]
theorem k2G_sc {i' : GI → ℕ} (hi : SC pG i' encGI tNat) :
    SC pG (fun a => CORE.k2G a.1 a.2.1 a.2.2.2.1 (i' a) a.2.2.2.2.2) encGI tNat := by
  have pK := CertR.re k2PrimeK_cert gn gr gk gρ fun _ => rfl
  have pF := CertR.re k2PrimeF_cert gn gr gk gρ fun _ => rfl
  have hl := CertN.re agmLevel_certN gn gr gk fun _ => rfl
  have hL := CertN.re agmL_certN gn gr gk fun _ => rfl
  have hB := CertN.re k2B_certN gn gr gk fun _ => rfl
  have hBF := CertN.re k2BF_certN gn gr gk fun _ => rfl
  have hS := CertN.re k2SK_certN gn gr gk fun _ => rfl
  have hD := CertN.re finD1_certN gn gr gk fun _ => rfl
  have hR := CertN.re nRK_certN gn gr gk fun _ => rfl
  have hcol := CertR.re colL_cert gn gr gk gρ fun _ => rfl
  have hsF := CertR.re k2SeedsF_cert gn gr gk gρ fun _ => rfl
  have hU := rangeSC gn rngBnd
  have i3 := divSC hi (SC.const 3)
  have iD := divSC i3 hD
  have iB := divSC iD hB
  have iL := divSC iB hL
  have hI := divSC iL gn
  have ha := modSC iL gn
  have hφ := modSC iB hL
  have hρr := modSC iD hB
  have hj := modSC i3 hD
  have hc := modSC hi (SC.const 3)
  have hrow := getDSC [] hcol hI
  have hcc := getDSC 0 hrow ha
  have hUK := SC.compCS sampF_pl (gn.prod (hrow.prod hcc)) rngBnd'
  obtain ⟨Cs, cs, hsa⟩ := seedAtK_cert
  have hsb := SC.compCS hsa (gn.prod (gr.prod (gk.prod (gρ.prod (hI.prod hcc)))))
    ⟨Cs, cs, fun _ => Nat.le_add_right _ _⟩
  have hoff := SC.ls₂ LS.natMul (SC.ls₂ LS.natAdd (SC.ls₂ LS.natMul hφ hB) hρr) hS
  have hcut := SC.ls lsBitsToList (SC.ls₂ lsBitsTakeN (SC.ls₂ lsBitsDropN hsb hoff) hS)
  have hcond := SC.ls₂ LS.and (SC.ls₂ LS.natLt hφ hL) (SC.ls₂ LS.natLt hρr hB)
  have hs := SC.ite hcond hcut (SC.const (encOut := encList encBool) [])
  have hzK := (pK.prod (hl.prod (gn.prod (hUK.prod (hs.prod (ha.prod hj)))))).prod
    (hc.prod (gr.prod ((SC.const (encOut := tNat) 2).prod gA)))
  have hK := fragSC hzK (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by dsimp only; omega)
  have hi' := SC.ls₂ LS.natSub hR hi
  have j3 := divSC hi' (SC.const 3)
  have jD := divSC j3 hD
  have jB := divSC jD hBF
  have hφ' := modSC jB hL
  have hρ' := modSC jD hBF
  have ha'' := divSC jB hL
  have hj' := modSC j3 hD
  have hc' := modSC hi' (SC.const 3)
  have hs' := getDSC [] (getDSC [] hsF hφ') hρ'
  have hzZ := (pF.prod (hl.prod (gn.prod (hU.prod (hs'.prod (ha''.prod hj')))))).prod
    (hc'.prod (gr.prod ((SC.const (encOut := tNat) 2).prod gA)))
  have hZ := fragSC hzZ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => by dsimp only; omega)
  have hlt := SC.ls₂ LS.natLt hi hR
  have h := SC.ite hlt hK hZ
  refine h.congr fun a => ?_
  unfold CORE.k2G CORE.catG
  dsimp only
  by_cases h1 : i' a < CORE.nRK a.1 a.2.1
  · rw [if_pos (decide_eq_true h1), if_pos h1]
    have : Fact (CORE.primeL (K2.k2P a.1 a.2.1) (CORE.cb2 a.1 a.2.1 a.2.2.2.1)).Prime :=
      ⟨primeL_prime _ _⟩
    rw [gK_val, K2.sampSeeds, seedAt_cut']
    rfl
  · rw [if_neg (fun h => h1 (of_decide_eq_true h)), if_neg h1]
    have : Fact (CORE.primeL (K2.k2PF a.1 a.2.1) (CORE.cb4 a.1 a.2.1 a.2.2.2.1)).Prime :=
      ⟨primeL_prime _ _⟩
    rw [gZ_val]
    rfl
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC
theorem CertG.sc {f : ℕ → ℕ → ℕ → List Bool → ℕ → List ℕ → ℕ} (h : CertG f) :
    SC pG (fun a : GI => f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) encGI tNat := by
  obtain ⟨C, c, h⟩ := h; exact ⟨C, c, h⟩
theorem CertG.re {f : ℕ → ℕ → ℕ → List Bool → ℕ → List ℕ → ℕ} (h : CertG f) {ρ' : GI → List Bool}
    {i' : GI → ℕ} (hρ : SC pG ρ' encGI tBits) (hi : SC pG i' encGI tNat) :
    SC pG (fun a : GI => f a.1 a.2.1 a.2.2.1 (ρ' a) (i' a) a.2.2.2.2.2) encGI tNat := by
  have h2 := SC.comp (g := fun a : GI => (a.1, a.2.1, a.2.2.1, ρ' a, i' a, a.2.2.2.2.2)) h.sc
    (gn.prod (gr.prod (gk.prod (hρ.prod (hi.prod gA))))) (fun _ => rfl)
  exact h2
theorem coreG_cert (hCN : HCacheN) (hCM : HCacheMd) (hCG : HCacheG) (hON : HOrcN) (hOM : HOrcMd)
    (hOG : HOrcG) : TOPC.CoreGCert := by
  have hk : SC pG (fun a : GI => decide (a.2.2.1 = 2)) encGI encBool := SC.ls₂ LS.natEq gk (SC.const 2)
  have hK := k2G_sc gi
  have hNC := CertN.re hCN gn gr gk fun _ => rfl
  have hNO := CertN.re hON gn gr gk fun _ => rfl
  have hρC := SC.ls₂ lsBitsTakeN gρ hNC
  have hρD := SC.ls₂ lsBitsDropN gρ hNC
  have hρO := SC.ls₂ lsBitsTakeN hρD hNO
  have hρF := SC.ls₂ lsBitsDropN hρD hNO
  have haC := SC.ls FLOW.LS.length (CertR.re (CertMd.toR hCM) gn gr gk hρC fun _ => rfl)
  have haO := SC.ls FLOW.LS.length (CertR.re (CertMd.toR hOM) gn gr gk hρO fun _ => rfl)
  have hi1 := SC.ls₂ LS.natSub haC gi
  have hi2 := SC.ls₂ LS.natSub haO hi1
  have hgC := CertG.re hCG hρC gi
  have hgO := CertG.re hOG hρO hi1
  have hgF := finG_sc hρF hi2
  have hin := SC.ite (SC.ls₂ LS.natLt hi1 haO) hgO hgF
  have hout := SC.ite (SC.ls₂ LS.natLt gi haC) hgC hin
  have h := SC.ite hk hK hout
  obtain ⟨C, c, h⟩ := h
  refine ⟨C, c, h.congr fun a => ?_⟩
  unfold CORE.coreG CORE.coreGG CORE.blkC CORE.blkO CORE.blkF
  dsimp only
  by_cases hk2 : a.2.2.1 = 2
  · rw [if_pos (decide_eq_true hk2), if_pos hk2]
    all_goals rfl
  · rw [if_neg (fun h => hk2 (of_decide_eq_true h)), if_neg hk2]
    unfold CORE.catG
    by_cases h2 : a.2.2.2.2.1 < ((CORE.cacheComp a.1 a.2.1 a.2.2.1).md
        (a.2.2.2.1.take (CORE.cacheComp a.1 a.2.1 a.2.2.1).N)).length
    · rw [if_pos (decide_eq_true h2), if_pos h2]
    · rw [if_neg (fun h => h2 (of_decide_eq_true h)), if_neg h2]
      by_cases h3 : a.2.2.2.2.1 - ((CORE.cacheComp a.1 a.2.1 a.2.2.1).md
          (a.2.2.2.1.take (CORE.cacheComp a.1 a.2.1 a.2.2.1).N)).length <
          (ORC.orcMd a.1 a.2.1 a.2.2.1 (CORE.coreTq a.1 a.2.2.1)
            ((a.2.2.2.1.drop (CORE.cacheComp a.1 a.2.1 a.2.2.1).N).take
              (ORC.orcCoins a.1 a.2.1 a.2.2.1 (CORE.coreTq a.1 a.2.2.1)))).length
      · rw [if_pos (decide_eq_true h3), if_pos (show (a.2.2.2.2.1 - ((CORE.cacheComp a.1 a.2.1 a.2.2.1).md
          (a.2.2.2.1.take (CORE.cacheComp a.1 a.2.1 a.2.2.1).N)).length <
          ((CORE.orcComp a.1 a.2.1 a.2.2.1).md ((a.2.2.2.1.drop (CORE.cacheComp a.1 a.2.1 a.2.2.1).N).take
            (CORE.orcComp a.1 a.2.1 a.2.2.1).N)).length) from h3)]
        all_goals rfl
      · rw [if_neg (fun h => h3 (of_decide_eq_true h)), if_neg (show ¬(a.2.2.2.2.1 - ((CORE.cacheComp a.1 a.2.1 a.2.2.1).md
          (a.2.2.2.1.take (CORE.cacheComp a.1 a.2.1 a.2.2.1).N)).length <
          ((CORE.orcComp a.1 a.2.1 a.2.2.1).md ((a.2.2.2.1.drop (CORE.cacheComp a.1 a.2.1 a.2.2.1).N).take
            (CORE.orcComp a.1 a.2.1 a.2.2.1).N)).length) from h3)]
        all_goals rfl
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC
def HCacheGG : Prop :=
  CertG fun n r k ρ i A => if A.length = qid r k then (CORE.cacheComp n r k).g ρ i A else 0
def HOrcGG : Prop :=
  CertG fun n r k ρ i A => if A.length = qid r k then ORC.orcG n r k (CORE.coreTq n k) ρ i A else 0
def coreGg (n r k : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) : ℕ :=
  if k = 2 then CORE.k2G n r ρ i A else
    CORE.catG ((CORE.cacheComp n r k).md (CORE.blkC (CORE.cacheComp n r k) ρ)).length
      (fun i A => if A.length = qid r k then (CORE.cacheComp n r k).g (CORE.blkC (CORE.cacheComp n r k) ρ) i A
        else 0)
      (CORE.catG ((CORE.orcComp n r k).md (CORE.blkO (CORE.cacheComp n r k) (CORE.orcComp n r k) ρ)).length
        (fun i A => if A.length = qid r k then
          ORC.orcG n r k (CORE.coreTq n k) (CORE.blkO (CORE.cacheComp n r k) (CORE.orcComp n r k) ρ) i A else 0)
        (CORE.finG n r k (CORE.blkF (CORE.cacheComp n r k) (CORE.orcComp n r k) ρ))) i A
theorem coreGg_eq (n r k : ℕ) (ρ : List Bool) (i : ℕ) (A : List ℕ) (hA : A.length = qid r k) :
    coreGg n r k ρ i A = CORE.coreG n r k ρ i A := by
  unfold coreGg CORE.coreG CORE.coreGG
  by_cases hk : k = 2
  · simp only [hk, if_true]; rfl
  · simp only [hk, if_false, CORE.catG, hA, if_true]; rfl
theorem coreGg_sc (hCN : HCacheN) (hCM : HCacheMd) (hCG : HCacheGG) (hON : HOrcN) (hOM : HOrcMd)
    (hOG : HOrcGG) : SC pG (fun a : GI => coreGg a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)
      encGI tNat := by
  have hk : SC pG (fun a : GI => decide (a.2.2.1 = 2)) encGI encBool := SC.ls₂ LS.natEq gk (SC.const 2)
  have hK := k2G_sc gi
  have hNC := CertN.re hCN gn gr gk fun _ => rfl
  have hNO := CertN.re hON gn gr gk fun _ => rfl
  have hρC := SC.ls₂ lsBitsTakeN gρ hNC
  have hρD := SC.ls₂ lsBitsDropN gρ hNC
  have hρO := SC.ls₂ lsBitsTakeN hρD hNO
  have hρF := SC.ls₂ lsBitsDropN hρD hNO
  have haC := SC.ls FLOW.LS.length (CertR.re (CertMd.toR hCM) gn gr gk hρC fun _ => rfl)
  have haO := SC.ls FLOW.LS.length (CertR.re (CertMd.toR hOM) gn gr gk hρO fun _ => rfl)
  have hi1 := SC.ls₂ LS.natSub haC gi
  have hi2 := SC.ls₂ LS.natSub haO hi1
  have hgC := CertG.re hCG hρC gi
  have hgO := CertG.re hOG hρO hi1
  have hgF := finG_sc hρF hi2
  have hin := SC.ite (SC.ls₂ LS.natLt hi1 haO) hgO hgF
  have hout := SC.ite (SC.ls₂ LS.natLt gi haC) hgC hin
  have h := SC.ite hk hK hout
  refine h.congr fun a => ?_
  unfold coreGg CORE.blkC CORE.blkO CORE.blkF
  dsimp only
  by_cases hk2 : a.2.2.1 = 2
  · rw [if_pos (decide_eq_true hk2), if_pos hk2]
    all_goals rfl
  · rw [if_neg (fun h => hk2 (of_decide_eq_true h)), if_neg hk2]
    unfold CORE.catG
    by_cases h2 : a.2.2.2.2.1 < ((CORE.cacheComp a.1 a.2.1 a.2.2.1).md
        (a.2.2.2.1.take (CORE.cacheComp a.1 a.2.1 a.2.2.1).N)).length
    · rw [if_pos (decide_eq_true h2), if_pos h2]
    · rw [if_neg (fun h => h2 (of_decide_eq_true h)), if_neg h2]
      by_cases h3 : a.2.2.2.2.1 - ((CORE.cacheComp a.1 a.2.1 a.2.2.1).md
          (a.2.2.2.1.take (CORE.cacheComp a.1 a.2.1 a.2.2.1).N)).length <
          (ORC.orcMd a.1 a.2.1 a.2.2.1 (CORE.coreTq a.1 a.2.2.1)
            ((a.2.2.2.1.drop (CORE.cacheComp a.1 a.2.1 a.2.2.1).N).take
              (ORC.orcCoins a.1 a.2.1 a.2.2.1 (CORE.coreTq a.1 a.2.2.1)))).length
      · rw [if_pos (decide_eq_true h3), if_pos (show (a.2.2.2.2.1 - ((CORE.cacheComp a.1 a.2.1 a.2.2.1).md
          (a.2.2.2.1.take (CORE.cacheComp a.1 a.2.1 a.2.2.1).N)).length <
          ((CORE.orcComp a.1 a.2.1 a.2.2.1).md ((a.2.2.2.1.drop (CORE.cacheComp a.1 a.2.1 a.2.2.1).N).take
            (CORE.orcComp a.1 a.2.1 a.2.2.1).N)).length) from h3)]
        all_goals rfl
      · rw [if_neg (fun h => h3 (of_decide_eq_true h)), if_neg (show ¬(a.2.2.2.2.1 - ((CORE.cacheComp a.1 a.2.1 a.2.2.1).md
          (a.2.2.2.1.take (CORE.cacheComp a.1 a.2.1 a.2.2.1).N)).length <
          ((CORE.orcComp a.1 a.2.1 a.2.2.1).md ((a.2.2.2.1.drop (CORE.cacheComp a.1 a.2.1 a.2.2.1).N).take
            (CORE.orcComp a.1 a.2.1 a.2.2.1).N)).length) from h3)]
        all_goals rfl
theorem coreGG_cert (hCN : HCacheN) (hCM : HCacheMd) (hCG : HCacheGG) (hON : HOrcN) (hOM : HOrcMd)
    (hOG : HOrcGG) : TOPC.HypG TOP.coreSkG := by
  have hg := coreGg_sc hCN hCM hCG hON hOM hOG
  have hq : SC pG (fun a : GI => decide (a.2.2.2.2.2.length = qid a.2.1 a.2.2.1)) encGI encBool :=
    SC.ls₂ LS.natEq (SC.ls FLOW.LS.length gA) (SC.ls₂ ls_qid gr gk)
  have h := SC.ite hq hg (SC.const 0)
  obtain ⟨C, c, h⟩ := h
  refine ⟨C, c, h.congr fun a => ?_⟩
  show _ = TOP.coreGG _ _ _ _ _ _
  unfold TOP.coreGG
  by_cases hA : a.2.2.2.2.2.length = qid a.2.1 a.2.2.1
  · rw [if_pos (decide_eq_true hA), if_pos hA, coreGg_eq _ _ _ _ _ _ hA]
  · rw [if_neg (fun h => hA (of_decide_eq_true h)), if_neg hA]
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open Turing.MultiTapeTM renaming encNat → tNat
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.ORC HypRecov.GF
section Repl
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem replC {m x : Y → ℕ} (hm : PL sz m encY tNat) (hx : PL sz x encY tNat)
    (hr : ∀ y, (m y + 1) * ((m y).bits.length + 1) ≤ sz y)
    (ho : ∀ y, m y * (2 * (x y).bits.length + 1) ≤ sz y) :
    PL sz (fun y => List.replicate (m y) (x y)) encY encNL := by
  have h := PL.mapW (list := fun y => List.range (m y)) (f := fun y _ => x y) (PL.range' hm hr) (lift1 hx)
    ⟨1, fun y => by
      have h1 := length_encList_le tNat ((List.range (m y)).map fun _ => x y) (b := (x y).bits.length)
        (fun a ha => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha; simp)
      simp only [List.length_map, List.length_range] at h1
      have := ho y; omega⟩
  exact h.congr fun y => by simp [List.map_const']
end Repl
def ΦMd (T : ℕ → ℕ → ℕ) (x : X4) : ℕ :=
  ΦPr T x + ΦG x.1 x.2.1 x.2.2.1 + IMPL.SYN.Φq x.2.1 (qv x.2.1 x.2.2.1) +
    (nSyn x.1 x.2.1 x.2.2.1 + 1) * ((nSyn x.1 x.2.1 x.2.2.1).bits.length + 1) +
    nSyn x.1 x.2.1 x.2.2.1 * (2 * (liftMod x.2.1 x.2.2.1).bits.length + 1) +
    (x.1 + 1) * (x.1.bits.length + 1) +
    x.1 * (2 * (orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2).bits.length + 1)
section Md
variable (T : ℕ → ℕ → ℕ) (hT : LS (fun x : ℕ × ℕ => T x.1 x.2) (encPair tNat tNat) tNat)
  (cT : ℕ) (hTb : ∀ n k, T n k ≤ cT * ((n + 1) * (k + 1)) ^ cT)
include hT hTb
theorem orcMd_pl : PL (ΦMd T) (fun x : X4 => orcMd x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2) enc4
    encNL := by
  have hn : PL (ΦMd T) (fun x : X4 => x.1) enc4 tNat := PL.of_LS LS.fst
  have hr : PL (ΦMd T) (fun x : X4 => x.2.1) enc4 tNat := PL.of_LS (LS.fst.comp LS.snd)
  have hk : PL (ΦMd T) (fun x : X4 => x.2.2.1) enc4 tNat := PL.of_LS (LS.fst.comp (LS.snd.comp LS.snd))
  have hbG : ∀ x : X4, ΦG x.1 x.2.1 x.2.2.1 ≤ ΦMd T x := fun x => by unfold ΦMd; omega
  have hq : PL (ΦMd T) (fun x : X4 => qv x.2.1 x.2.2.1) enc4 tNat :=
    PL.of_LS (qv_ls.comp ((LS.fst.comp LS.snd).prod (LS.fst.comp (LS.snd.comp LS.snd))))
  have hL : PL (ΦMd T) (fun x : X4 => liftMod x.2.1 x.2.2.1) enc4 tNat :=
    (IMPL.SYN.liftMod_pl.comp_le (g := fun x : X4 => (x.2.1, qv x.2.1 x.2.2.1)) (hr.prod hq)
      (fun x => by unfold ΦMd; dsimp only; omega)).congr fun x => by
        simp only [liftMod]; rw [IMPL.SYN.liftAN_eq]
  have hnS : PL (ΦMd T) (fun x : X4 => nSyn x.1 x.2.1 x.2.2.1) enc4 tNat :=
    (PL.natMul' (PL.natMul' hn (PL.natMul' (PL.const 2) (PL.natSub' hk (PL.const 1))))
      (Fd_C hn hr hbG)).congr fun _ => rfl
  have hp : PL (ΦMd T) (fun x : X4 => orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2) enc4 tNat :=
    (orcPrime_pl T hT cT hTb).comp_le (g := fun x => x) PL.id (fun x => by unfold ΦMd; omega)
  exact (PL.append' (replC hnS hL (fun x => by unfold ΦMd; omega) (fun x => by unfold ΦMd; omega))
    (replC hn hp (fun x => by unfold ΦMd; omega) (fun x => by unfold ΦMd; omega))).congr
    fun x => rfl
omit hT in
theorem ΦMd_Ln : Ln m4 (ΦMd T) := by
  have hm := fun x : X4 => mm_ge x.1 x.2.1 x.2.2.1
  have hq : ∀ x : X4, qv x.2.1 x.2.2.1 ≤ x.2.1 := fun x => VER.qOf_le _ _
  have hS : ∀ x : X4, Fd x.1 x.2.1 ≤ 36 * (Nat.size (m4 x) + 1) * (x.2.1 + 1) :=
    fun x => IMPL.SYN.dB_le_size x.2.1 (show x.1 ≤ m4 x by have := hm x; simp only [m4]; omega)
  have hN : Ln m4 (fun x => nSyn x.1 x.2.1 x.2.2.1) := ⟨72, 1, fun x => by
    show x.1 * (2 * (x.2.2.1 - 1)) * Fd x.1 x.2.1 ≤ 72 * (m4 x + 1) * (Nat.size (m4 x) + 1) ^ 1
    have h1 := hS x
    have h2 : (x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1) ≤ m4 x := le_rfl
    rw [pow_one]
    generalize Nat.size (m4 x) + 1 = S at h1 ⊢
    generalize m4 x = M at h2 ⊢
    calc x.1 * (2 * (x.2.2.1 - 1)) * Fd x.1 x.2.1
        ≤ (x.1 + 1) * (2 * (x.2.2.1 + 1)) * (36 * S * (x.2.1 + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h1
      _ = 72 * ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) * S := by ring
      _ ≤ 72 * (M + 1) * S := Nat.mul_le_mul_right _ (by omega)⟩
  have hNs : Lg m4 (fun x => Nat.size (nSyn x.1 x.2.1 x.2.2.1)) := Lg.size (Pp.of_Ln hN)
  have hLm : Lg m4 (fun x => Nat.size (liftMod x.2.1 x.2.2.1)) :=
    ((Lg.size_of_le (m := m4) (g := fun x => x.2.1) fun x => by have := hm x; simp only [m4] at *; omega).add
      (Lg.const 2)).mono fun x => by
      have h1 := MEAS.liftA_le_log x.2.1 (qv x.2.1 x.2.2.1) (hq x)
      have h2 := log_le_size x.2.1
      show Nat.size (2 ^ (MEAS.liftA x.2.1 (qv x.2.1 x.2.2.1) + 1)) ≤ _
      rw [Nat.size_pow]; omega
  have hpz : Lg m4 (fun x => Nat.size (orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2)) :=
    (lenPT_Lg T cT hTb).mono fun x => by
      have := orcPrime_lt x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2
      exact Nat.size_le.mpr (this.trans (Nat.lt_pow_succ_log_self (by norm_num) _))
  have t1 := ΦPr_Ln T cT hTb
  have t2 : Ln m4 (fun x => ΦG x.1 x.2.1 x.2.2.1) := ΦG_Ln.comp (fun x : X4 => (x.1, x.2.1, x.2.2.1))
  have t3 : Ln m4 (fun x => IMPL.SYN.Φq x.2.1 (qv x.2.1 x.2.2.1)) :=
    ((Ln.lin (f := fun x : X4 => qv x.2.1 x.2.2.1 + 1) 1 fun x => by
        have := hq x; have := hm x; simp only [m4] at *; omega).mul_Lg
      ((((Lg.size_of_le (g := fun x : X4 => qv x.2.1 x.2.2.1) fun x => by
          have := hq x; have := hm x; simp only [m4] at *; omega).add
        (Lg.size_of_le (g := fun x : X4 => x.2.1) fun x => by
          have := hm x; simp only [m4] at *; omega)).add (Lg.const 2)))).mono
      fun x => by unfold IMPL.SYN.Φq; simp only [Nat.size_eq_bits_len]; exact le_rfl
  have t4 : Ln m4 (fun x => (nSyn x.1 x.2.1 x.2.2.1 + 1) * ((nSyn x.1 x.2.1 x.2.2.1).bits.length + 1)) :=
    ((hN.add (Ln.lin (f := fun _ : X4 => 1) 1 fun x => by omega)).mul_Lg (hNs.add (Lg.const 1))).mono fun x => by
      simp only [Nat.size_eq_bits_len]; exact le_rfl
  have t5 : Ln m4 (fun x => nSyn x.1 x.2.1 x.2.2.1 * (2 * (liftMod x.2.1 x.2.2.1).bits.length + 1)) :=
    (hN.mul_Lg (((Lg.const 2).mul hLm).add (Lg.const 1))).mono fun x => by
      simp only [Nat.size_eq_bits_len]; exact le_rfl
  have t6 : Ln m4 (fun x => (x.1 + 1) * (x.1.bits.length + 1)) :=
    ((Ln.lin (f := fun x : X4 => x.1 + 1) 1 fun x => by have := hm x; simp only [m4] at *; omega).mul_Lg
      ((Lg.size_of_le (g := fun x : X4 => x.1) fun x => by
        have := hm x; simp only [m4] at *; omega).add (Lg.const 1))).mono
      fun x => by simp only [Nat.size_eq_bits_len]; exact le_rfl
  have t7 : Ln m4 (fun x => x.1 * (2 * (orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2).bits.length + 1)) :=
    ((Ln.lin (f := fun x : X4 => x.1) 1 fun x => by have := hm x; simp only [m4] at *; omega).mul_Lg
      (((Lg.const 2).mul hpz).add (Lg.const 1))).mono fun x => by
      simp only [Nat.size_eq_bits_len]; exact le_rfl
  exact ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).mono fun x => by
    unfold ΦMd; exact le_rfl
end Md
theorem coreTq_ls : LS (fun x : ℕ × ℕ => CORE.coreTq x.1 x.2) (encPair tNat tNat) tNat :=
  (LS.mul' (LS.add' (LS.mul' (LS.add' LS.snd (LS.const 1)) (LS.sub' LS.fst (LS.const 1))) (LS.const 1))
    (LS.mul' LS.fst LS.fst)).congr fun _ => rfl
theorem coreTq_le (n k : ℕ) : CORE.coreTq n k ≤ 3 * ((n + 1) * (k + 1)) ^ 3 := by
  unfold CORE.coreTq ALG.Bpass
  have h1 : (k + 1) * (n - 1) + 1 ≤ (n + 1) * (k + 1) := by
    have : (k + 1) * (n - 1) ≤ (k + 1) * n := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have h0 : n ≤ (n + 1) * (k + 1) := by nlinarith
  have h2 : n * n ≤ ((n + 1) * (k + 1)) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul h0 h0
  calc ((k + 1) * (n - 1) + 1) * (n * n) ≤ ((n + 1) * (k + 1)) * ((n + 1) * (k + 1)) ^ 2 :=
        Nat.mul_le_mul h1 h2
    _ = ((n + 1) * (k + 1)) ^ 3 := by ring
    _ ≤ 3 * ((n + 1) * (k + 1)) ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
theorem oq_ls : LS (fun q : (ℕ × ℕ × ℕ × List Bool × List ℕ) × List (List ℕ) × List ℕ =>
    ((q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2, q.2.1, q.2.2) : QIn)) FC.encOQ encQIn :=
  (LS.fst.comp LS.fst).prod ((LS.fst.comp (LS.snd.comp LS.fst)).prod
    ((LS.fst.comp (LS.snd.comp (LS.snd.comp LS.fst))).prod
      ((LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.fst)))).prod
        ((LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.fst)))).prod
          ((LS.fst.comp LS.snd).prod (LS.snd.comp LS.snd))))))
theorem ΦS_eq (C c n r k : ℕ) :
    TOPC.ΦS C c n r k = C * mm n r k * (Nat.size (mm n r k) + 1) ^ c := by
  unfold TOPC.ΦS mm; rfl
theorem hOrcQ_of {C₁ c₁ C₂ c₂ : ℕ} (hfcv : FcvCert C₁ c₁) (hfcd : FcdCert C₂ c₂) : FC.HOrcQ := by
  obtain ⟨C, c, hC⟩ := ΦQry_shape CORE.coreTq 3 coreTq_le C₁ c₁ C₂ c₂
  have h : PL (fun q : (ℕ × ℕ × ℕ × List Bool × List ℕ) × List (List ℕ) × List ℕ =>
      TOPC.ΦS C c q.1.1 q.1.2.1 q.1.2.2.1)
      (fun q => ORC.orcQuery q.1.1 q.1.2.1 q.1.2.2.1 (CORE.coreTq q.1.1 q.1.2.2.1) q.1.2.2.2.1
        q.1.2.2.2.2 q.2.1 q.2.2) FC.encOQ (encOption (encList (encList tNat))) :=
    (orcQuery_pl CORE.coreTq coreTq_ls 3 coreTq_le hfcv hfcd).comp_le
      (g := fun q : (ℕ × ℕ × ℕ × List Bool × List ℕ) × List (List ℕ) × List ℕ =>
        ((q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.1.2.2.2.2, q.2.1, q.2.2) : QIn))
      (PL.of_LS oq_ls) (fun q => (hC _).trans (le_of_eq (ΦS_eq _ _ _ _ _).symm))
  exact ⟨C, c, h⟩
theorem hOrcMd : FC.HOrcMd := by
  obtain ⟨C, c, hC⟩ := (ΦMd_Ln CORE.coreTq 3 coreTq_le).shape fun x => one_le_mm _ _ _
  have h : PL (fun a : X4 => TOPC.ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => ORC.orcMd a.1 a.2.1 a.2.2.1 (CORE.coreTq a.1 a.2.2.1) a.2.2.2) enc4 (encList tNat) :=
    (orcMd_pl CORE.coreTq coreTq_ls 3 coreTq_le).comp_le (g := fun x => x) PL.id
      (fun x => (hC x).trans (le_of_eq (ΦS_eq _ _ _ _ _).symm))
  exact ⟨C, c, h⟩
theorem hOrcN : FC.HOrcN := by
  obtain ⟨C, c, hC⟩ := (ΦPr_Ln CORE.coreTq 3 coreTq_le).shape fun x => one_le_mm _ _ _
  have hc : PL (ΦPr CORE.coreTq) (fun x : X4 => orcCoins x.1 x.2.1 x.2.2.1 (CORE.coreTq x.1 x.2.2.1))
      enc4 tNat :=
    (PL.natAdd' (nPrimeCoins_pl CORE.coreTq coreTq_ls)
      (PL.natMul' (PL.natMul' (PL.of_LS (qv_ls.comp ((LS.fst.comp LS.snd).prod
        (LS.fst.comp (LS.snd.comp LS.snd))))) (PL.natAdd' (PL.of_LS LS.fst) (PL.const 1)))
        (parBits_pl CORE.coreTq coreTq_ls))).congr fun _ => rfl
  have h : PL (fun a : ℕ × ℕ × ℕ => TOPC.ΦS C c a.1 a.2.1 a.2.2)
      (fun a => orcCoins a.1 a.2.1 a.2.2 (CORE.coreTq a.1 a.2.2)) (encPair tNat (encPair tNat tNat)) tNat :=
    hc.comp_le (g := fun a : ℕ × ℕ × ℕ => ((a.1, a.2.1, a.2.2, []) : X4))
      (PL.of_LS (LS.fst.prod ((LS.fst.comp LS.snd).prod ((LS.snd.comp LS.snd).prod (LS.const [])))))
      (fun a => (hC _).trans (le_of_eq (ΦS_eq _ _ _ _ _).symm))
  exact ⟨C, c, h⟩
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.GF HypRecov.SYN UFam
theorem m_ge (n r K : ℕ) :
    n + 1 ≤ (n + 1) * (r + 1) * (K + 1) ∧ r + 1 ≤ (n + 1) * (r + 1) * (K + 1) ∧
    K + 1 ≤ (n + 1) * (r + 1) * (K + 1) ∧ (r + 1) * (K + 1) ≤ (n + 1) * (r + 1) * (K + 1) ∧
    (n + 1) * (r + 1) ≤ (n + 1) * (r + 1) * (K + 1) ∧
    (n + 1) * (K + 1) ≤ (n + 1) * (r + 1) * (K + 1) := by
  have h1 : 1 ≤ n + 1 := by omega
  have h2 : 1 ≤ r + 1 := by omega
  have h3 : 1 ≤ K + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc n + 1 = (n + 1) * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2) h3
  · calc r + 1 = 1 * (r + 1) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h3
  · calc K + 1 = 1 * 1 * (K + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl
  · calc (r + 1) * (K + 1) = 1 * (r + 1) * (K + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) le_rfl
  · calc (n + 1) * (r + 1) = (n + 1) * (r + 1) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul le_rfl h3
  · calc (n + 1) * (K + 1) = (n + 1) * 1 * (K + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h2) le_rfl
theorem toψ {m X a k : ℕ} (hk : k ≤ 1000) (ha : a ≤ m) (hX : X ≤ k * ((m.size + 1) ^ 2 * a)) :
    X ≤ ψS 1000 2 m := by
  unfold ψS
  calc X ≤ k * ((m.size + 1) ^ 2 * a) := hX
    _ ≤ 1000 * ((m.size + 1) ^ 2 * m) := Nat.mul_le_mul hk (Nat.mul_le_mul le_rfl ha)
    _ = 1000 * m * (m.size + 1) ^ 2 := by ring
theorem s1_le_sq (s : ℕ) : s + 1 ≤ (s + 1) ^ 2 := by nlinarith
theorem wB_le' {n r r' m : ℕ} (hr : r' ≤ r) (hn : n ≤ m) :
    wG (levB n r') ≤ 109 * (m.size + 1) * (r + 1) :=
  (wB_le_size r' hn).trans (Nat.mul_le_mul_left _ (by omega))
theorem wK_le {n r r' K m j : ℕ} (hr : r' ≤ r) (hn : n ≤ m) (hj : j ≤ 4 * (K + 1)) :
    wG (levB n r') * j ≤ 436 * ((m.size + 1) ^ 2 * ((r + 1) * (K + 1))) := by
  have h1 := wB_le' (m := m) hr hn
  have h2 := s1_le_sq m.size
  calc wG (levB n r') * j ≤ (109 * (m.size + 1) * (r + 1)) * (4 * (K + 1)) := Nat.mul_le_mul h1 hj
    _ = 436 * ((m.size + 1) * ((r + 1) * (K + 1))) := by ring
    _ ≤ 436 * ((m.size + 1) ^ 2 * ((r + 1) * (K + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
theorem ΦLab_le' {n r r' m : ℕ} (hr : r' ≤ r) (hn : n ≤ m) (hrm : r ≤ m) :
    ΦLab n r' ≤ 136 * ((m.size + 1) ^ 2 * (r + 1)) := by
  unfold ΦLab
  have h1 := wB_le' hr hn
  have h2 := wA_le_size hn
  have h3 := bits_two_mul_le (show r' ≤ m by omega)
  have h4 := s1_le_sq m.size
  have e3 : (2 * r' + 1) * ((2 * r').bits.length + 1) ≤ (2 * (r + 1)) * (2 * (m.size + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e2 : 19 * (m.size + 1) ≤ 19 * ((m.size + 1) * (r + 1)) := by nlinarith
  have : 109 * (m.size + 1) * (r + 1) + 19 * ((m.size + 1) * (r + 1)) +
      2 * (r + 1) * (2 * (m.size + 1)) = 132 * ((m.size + 1) * (r + 1)) := by ring
  have h5 : (m.size + 1) * (r + 1) ≤ (m.size + 1) ^ 2 * (r + 1) := Nat.mul_le_mul_right _ h4
  omega
section Comp
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n r Kb : Y → ℕ}
  (hn : PL sz n encY Turing.MultiTapeTM.encNat) (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hKb : PL sz Kb encY Turing.MultiTapeTM.encNat)
  (hb : ∀ y, ψS 1000 2 ((n y + 1) * (r y + 1) * (Kb y + 1)) ≤ sz y)
include hb in
theorem hbX (y : Y) {X a k : ℕ} (hk : k ≤ 1000) (ha : a ≤ (n y + 1) * (r y + 1) * (Kb y + 1))
    (hX : X ≤ k * ((((n y + 1) * (r y + 1) * (Kb y + 1)).size + 1) ^ 2 * a)) : X ≤ sz y :=
  (toψ hk ha hX).trans (hb y)
include hb in
theorem hb_n (y : Y) : n y ≤ (n y + 1) * (r y + 1) * (Kb y + 1) := by
  have := (m_ge (n y) (r y) (Kb y)).1; omega
include hb in
theorem hb_r (y : Y) : r y ≤ sz y :=
  hbX hb y (k := 1) (a := r y + 1) (by omega) (m_ge _ _ _).2.1 (by
    have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero 2 (Nat.succ_ne_zero
      ((((n y + 1) * (r y + 1) * (Kb y + 1)).size))))
    nlinarith)
include hb in
theorem hb_w (y : Y) {r' j : ℕ} (hr' : r' ≤ r y) (hj : j ≤ 4 * (Kb y + 1)) :
    wG (levB (n y) r') * j ≤ sz y :=
  hbX hb y (by norm_num) (m_ge _ _ _).2.2.2.1 (wK_le hr' (hb_n hb y) hj)
include hb in
theorem hb_w0 (y : Y) : wG (levB (n y) (r y)) ≤ sz y := by
  have := hb_w hb y (r' := r y) (j := 1) le_rfl (by omega); simpa using this
include hb in
theorem hb_lab (y : Y) {r' : ℕ} (hr' : r' ≤ r y) : ΦLab (n y) r' ≤ sz y :=
  hbX hb y (by norm_num) (m_ge _ _ _).2.1
    (ΦLab_le' hr' (hb_n hb y) (by have := (m_ge (n y) (r y) (Kb y)).2.1; omega))
include hn hr hb in
theorem parC : PL sz (fun y => levB (n y) (r y)) encY Turing.MultiTapeTM.encNat := levB_C hn hr (hb_r hb)
include hn hr hb in
theorem dC : PL sz (fun y => d (levB (n y) (r y))) encY Turing.MultiTapeTM.encNat :=
  (PL.ls LS.natOfUnary (PL.dU.comp_le (parC hn hr hb) (hb_w0 hb))).congr fun _ => rfl
include hn hr hb in
theorem rootC : PL sz (fun y => gRootB (levB (n y) (r y))) encY eB :=
  gRootB_C hn hr fun y => hb_lab hb y le_rfl
include hb in
theorem hb_K (y : Y) : 2 * Kb y + 1 ≤ sz y := by
  have h1 := hb_w hb y (r' := r y) (j := 2 * Kb y + 1) le_rfl (by omega)
  have h2 := one_le_wG (levB (n y) (r y))
  nlinarith
include hn hr hKb hb in
theorem synC {T : Y → List (List Bool)} (hT : PL sz T encY (encList eB)) :
    PL sz (fun y => ((T y).take (2 * Kb y)).map (gfFit (levB (n y) (r y)))) encY (encList eB) := by
  have hKu : PL sz (fun y => 2 * Kb y) encY encUnary :=
    PL.natToUnary.comp_le (PL.natMul' (PL.const 2) hKb) fun y => by have := hb_K hb y; omega
  have htake : PL sz (fun y => (T y).take (2 * Kb y)) encY (encList eB) := PL.ls₂ LS.take hT hKu
  exact mapNormC (U := gfFam) (par := fun y => levB (n y) (r y)) (parC hn hr hb) htake fun y =>
    hb_w hb y le_rfl (by
      have := List.length_take_le (2 * Kb y) (T y)
      show ((T y).take (2 * Kb y)).length + 1 ≤ _
      omega)
end Comp
end HypRecov.IMPL.SYN

end


