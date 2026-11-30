-- Prove2me | Definitions.hex_88.hex_ff.Def_HRC_IMPL15
-- name    : HRC_IMPL15
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:14:24.798657+00:00
-- url     : https://prove2.me/theorems/88ff7a0c-65ce-57c8-b8e3-1ce230d3e5bd
-- title:
--   Hypergraph recovery library, part IMPL15 (IMPL)
-- statement:
--   Part `HRC_IMPL15` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.SYN.GCertB`: IMPL/SYN/GCertB — certificate of the raw full-cut decoder `gFullT`
--
--   - `Solutions.IMPL.SYN.GVo`: IMPL/SYN/GVo — IMPL-VO's SYN hypotheses (Solutions/IMPL/VO/Hyp.lean) as theorems
--
--   - `Solutions.IMPL.VO.TopSyn`: IMPL-VO / TopSyn — hypothesis-free oracle certificates (IMPL-SYN's certificates plugged in)
--
--   - `Solutions.IMPL.TOPC.Basic2`: IMPL-TOPC / Basic2 — `nCopies`, `padW`, framed values, `frames`, `parseSt`, `setElemsF`, `maj`
--
--   - `Solutions.IMPL.TOPC.Basic3`: IMPL-TOPC / Basic3 — `setElemsF`, `zip`, counter maps `(range |l|).map F`, maps with summed sizes
--
--   - `Solutions.IMPL.TOPC.Comb`: IMPL-TOPC / Comb — `CS` combinators: maps with summed sizes, counter maps `(range |l|).map F`
--
--   - `Solutions.IMPL.TOPC.CDec`: IMPL-TOPC / CDec — typed-input helpers and the certificate of `decTF` (intrinsic size `ΨT`)
--
--   - `Solutions.IMPL.TOPC.CUpd`: IMPL-TOPC / CUpd — raw-prefix helpers and the certificate of `updModsF` (intrinsic size `ΨR`)
--
--   - `Solutions.IMPL.TOPC.CSub`: IMPL-TOPC / CSub — the certificate of `subTF` (intrinsic size `ΨT`)
--
--   - `Solutions.IMPL.TOPC.CUpd2`: IMPL-TOPC / CUpd2 — the certificate of one copy's update `updCopy` (needs positive moduli)
--
--   - `Solutions.IMPL.TOPC.CUpd3`: IMPL-TOPC / CUpd3 — the certificate of `updHRawF` (intrinsic size `ΨR` of the raw prefix)
--
--   - `Solutions.IMPL.TOPC.CUpd4`: IMPL-TOPC / CUpd4 — the certificate of `updHRawF`
--
--   - `Solutions.IMPL.TOPC.CSub2`: IMPL-TOPC / CSub2 — the certificate of `subTF` (intrinsic size `ΨT`)
--
--   - `Solutions.IMPL.FC.K2A`: IMPL-FC / K2A — residue form of the `k = 2` certificate decoder and its output invariants
--
--   - `Solutions.IMPL.FC.K2B`: IMPL-FC / K2B — certificate of the residue registers of one `k = 2` sample
--
--   - `Solutions.IMPL.FC.K2C`: IMPL-FC / K2C — the size bound `BK` of the `k = 2` bridge-list certificate and `BK_Pl : Pl BK`
--
--   - `Solutions.IMPL.FC.K2D`: IMPL-FC / K2D — certificate of the bridge list `k2DL` of the `k = 2` decoder
--
--   - `Solutions.IMPL.FC.K2E`: IMPL-FC / K2E — certificate of one sample forest `kSf ((y, i), c)` (measure `sD S y`)
--
--   - `Solutions.IMPL.FC.K2F`: IMPL-FC / K2F — the certificate edge list (two `flatMap` loops) and the bridge list `k2DL`
--
--   - `Solutions.IMPL.FC.K2Main`: IMPL-FC / K2Main — certificate of the `k = 2` decoder `CORE.k2DecL` (`K2DecCert`)
--
--   - `Solutions.IMPL.FRAG.Base`: IMPL-FRAG / Base — additive certificates of the fragment functionals
--
--   - `Solutions.IMPL.FRAG.Orc1`: IMPL-FRAG / Orc1 — ORC's fragment coefficient `orcG` with an ADDITIVE measure
--
--   It builds on the parts `HRC_IMPL13`, `HRC_IMPL14`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_03.hex_43.Def_HRC_IMPL13
import Definitions.hex_41.hex_9b.Def_HRC_IMPL14

section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.GF HypRecov.SYN UFam
theorem ΦInner_le' {n r r' m : ℕ} (hr : r' ≤ r) (hrn : r' ≤ n) (hn : n ≤ m) :
    ΦInner n r' ≤ 185 * ((m.size + 1) ^ 2 * ((n + 1) * (r + 1))) := by
  unfold ΦInner
  have h1 := wB_le' hr hn
  have h2 := wA_le_size hn
  have h4 := s1_le_sq m.size
  have e1 : wG (levB n r') * (n + 1) ≤ 109 * (m.size + 1) * (r + 1) * (n + 1) :=
    Nat.mul_le_mul_right _ h1
  have hsq : (r' + 2) * (r' + 2) ≤ 4 * ((n + 1) * (r + 1)) := by
    have := Nat.mul_le_mul (show r' + 2 ≤ 2 * (n + 1) by omega) (show r' + 2 ≤ 2 * (r + 1) by omega)
    linarith
  have e2 : wG (levA n) * (r' + 2) * (r' + 2) ≤ 19 * (m.size + 1) * (4 * ((n + 1) * (r + 1))) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul h2 hsq
  have h5 : (m.size + 1) * ((n + 1) * (r + 1)) ≤ (m.size + 1) ^ 2 * ((n + 1) * (r + 1)) :=
    Nat.mul_le_mul_right _ h4
  have : 109 * (m.size + 1) * (r + 1) * (n + 1) + 19 * (m.size + 1) * (4 * ((n + 1) * (r + 1))) =
      185 * ((m.size + 1) * ((n + 1) * (r + 1))) := by ring
  omega
theorem decB_le {n K m : ℕ} (hn : n ≤ m) :
    (K + 2) * (2 * ((n + 1) * (n.bits.length + 1)) + 1) ≤
      6 * ((m.size + 1) ^ 2 * ((n + 1) * (K + 1))) := by
  have h1 := bits_le_size hn
  have h4 := s1_le_sq m.size
  have e : 2 * ((n + 1) * (n.bits.length + 1)) + 1 ≤ 3 * ((n + 1) * (m.size + 1)) := by
    have := Nat.mul_le_mul_left (n + 1) (show n.bits.length + 1 ≤ m.size + 1 by omega)
    have : 1 ≤ (n + 1) * (m.size + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  calc (K + 2) * (2 * ((n + 1) * (n.bits.length + 1)) + 1)
      ≤ (2 * (K + 1)) * (3 * ((n + 1) * (m.size + 1))) := Nat.mul_le_mul (by omega) e
    _ = 6 * ((m.size + 1) * ((n + 1) * (K + 1))) := by ring
    _ ≤ 6 * ((m.size + 1) ^ 2 * ((n + 1) * (K + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
theorem rg_le {K m : ℕ} (hK : K ≤ m) :
    (2 * K + 1) * ((2 * K).bits.length + 1) ≤ 4 * ((m.size + 1) ^ 2 * (K + 1)) := by
  have h1 := bits_two_mul_le hK
  have h4 := s1_le_sq m.size
  calc (2 * K + 1) * ((2 * K).bits.length + 1) ≤ (2 * (K + 1)) * (2 * (m.size + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ = 4 * ((m.size + 1) * (K + 1)) := by ring
    _ ≤ 4 * ((m.size + 1) ^ 2 * (K + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)
theorem length_gLabR (n r : ℕ) (T : List ℕ) : (gLabR n r T).length = d (levB n r) := by
  unfold gLabR
  split_ifs with h
  · exact length_gfZero _
  · rw [min_eq_left (by omega), ← rAlphaL_eq]; exact ((gLD n r).alphaL r T).2
theorem gDecR_encLen {n r : ℕ} {z : List Bool} {T : List ℕ} (h : gDecR n r z = some T) :
    (encList Turing.MultiTapeTM.encNat T).length ≤ 2 * ((n + 1) * (n.bits.length + 1)) := by
  unfold gDecR at h
  split_ifs at h
  exact rInnerDec_encLen h
section Comp
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {n r Kb : Y → ℕ}
  {T : Y → List (List Bool)} {S : Y → List ℕ}
  (hn : PL sz n encY Turing.MultiTapeTM.encNat) (hr : PL sz r encY Turing.MultiTapeTM.encNat) (hKb : PL sz Kb encY Turing.MultiTapeTM.encNat)
  (hT : PL sz T encY (encList eB)) (hS : PL sz S encY (encList Turing.MultiTapeTM.encNat))
  (hb : ∀ y, ψS 1000 2 ((n y + 1) * (r y + 1) * (Kb y + 1)) ≤ sz y)
include hn hr in
theorem minC : PL sz (fun y => min (r y) (n y)) encY Turing.MultiTapeTM.encNat :=
  (PL.ite (PL.natLe' hr hn) hr hn).congr fun y => by rw [min_def]; simp only [decide_eq_true_eq]
include hn hr hb in
theorem gDecR_C : PL (fun q : Y × List Bool => sz q.1) (fun q => gDecR (n q.1) (r q.1) q.2)
    (encPair encY eB) (encOption (encList Turing.MultiTapeTM.encNat)) := by
  have hb' : ∀ q : Y × List Bool, ψS 1000 2 ((n q.1 + 1) * (r q.1 + 1) * (Kb q.1 + 1)) ≤ sz q.1 :=
    fun q => hb q.1
  have hI := rInnerDec_C (lift1 hn) (minC (lift1 hn) (lift1 hr)) pl2 fun q =>
    hbX hb' q (by norm_num) (m_ge _ _ _).2.2.2.2.1
      (ΦInner_le' (min_le_left _ _) (min_le_right _ _) (hb_n hb q.1))
  exact (PL.ite (PL.natLt' (lift1 hn) (lift1 hr)) (PL.const none) hI).congr fun q => by
    unfold gDecR; by_cases h : n q.1 < r q.1 <;> simp [h]
include hn hr hb in
theorem gLabR_C : PL (fun q : Y × List ℕ => sz q.1) (fun q => gLabR (n q.1) (r q.1) q.2)
    (encPair encY (encList Turing.MultiTapeTM.encNat)) eB := by
  have hb' : ∀ q : Y × List ℕ, ψS 1000 2 ((n q.1 + 1) * (r q.1 + 1) * (Kb q.1 + 1)) ≤ sz q.1 :=
    fun q => hb q.1
  have hA := rAlphaL_C (lift1 hn) (minC (lift1 hn) (lift1 hr)) pl2 fun q =>
    hb_lab hb' q (min_le_left _ _)
  have hZ : PL (fun q : Y × List ℕ => sz q.1) (fun q => gfZero (levB (n q.1) (r q.1)))
      (encPair encY (encList Turing.MultiTapeTM.encNat)) eB :=
    gfZero_pl.comp_le (parC (lift1 hn) (lift1 hr) hb') (hb_w0 hb')
  exact (PL.ite (PL.natLt' (lift1 hn) (lift1 hr)) hZ hA).congr fun q => by
    unfold gLabR; by_cases h : n q.1 < r q.1 <;> simp [h]
include hn hr hKb hT hb in
theorem gOuterR_C : PL sz (fun y => gOuterR (n y) (r y) (Kb y)
    (((T y).take (2 * Kb y)).map (gfFit (levB (n y) (r y))))) encY
    (encOption (encList (ePR gfFam))) := by
  have hpar := parC hn hr hb
  have hs := synC hn hr hKb hb hT
  have hsl : ∀ y, ((((T y).take (2 * Kb y)).map (gfFit (levB (n y) (r y))))).length ≤ 2 * Kb y :=
    fun y => by rw [List.length_map]; exact (List.length_take_le _ _).trans (by omega)
  have hlam := rPadeLam_pl (U := gfFam) (par := fun y => levB (n y) (r y)) hpar hKb hs fun y =>
    hb_w hb y le_rfl ((Nat.add_le_add_right (Nat.add_le_add_left (hsl y) (Kb y)) 1).trans
      (by omega))
  have hlamL : ∀ y, ((rPadeLam (gfOps (levB (n y) (r y))) (Kb y)
      (((T y).take (2 * Kb y)).map (gfFit (levB (n y) (r y))))).getD []).length ≤ Kb y + 1 :=
    fun y => by
      cases h : rPadeLam (gfOps (levB (n y) (r y))) (Kb y)
        (((T y).take (2 * Kb y)).map (gfFit (levB (n y) (r y)))) with
      | none => simp
      | some l => simpa using rPadeLam_length _ _ _ _ h
  have hlam' := PL.getD' [] hlam
  have hP := rMonic_pl (U := gfFam) (par := fun y => levB (n y) (r y)) hpar hlam' fun y =>
    hb_w hb y le_rfl ((Nat.add_le_add_right (hlamL y) 1).trans (by omega))
  have hPL : ∀ y, (rMonic (gfOps (levB (n y) (r y))) ((rPadeLam (gfOps (levB (n y) (r y))) (Kb y)
      (((T y).take (2 * Kb y)).map (gfFit (levB (n y) (r y))))).getD [])).length ≤ Kb y + 1 :=
    fun y => (length_rMonic_le _ _).trans (hlamL y)
  have hD := dC hn hr hb
  have hroots := rRootsTrG_pl (U := gfFam) (par := fun y => levB (n y) (r y)) hpar hD hD
    (rootC hn hr hb) hP fun y => by
      have h1 := hb_w hb y (r' := r y) (j := Kb y + 3) le_rfl (by omega)
      have e : wG (levB (n y) (r y)) = 3 * d (levB (n y) (r y)) + 1 := rfl
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hPL y) 1)) _) _) ?_
      show wG (levB (n y) (r y)) * (Kb y + 1 + 1) + d (levB (n y) (r y)) + d (levB (n y) (r y)) ≤ sz y
      have h4 : wG (levB (n y) (r y)) * (Kb y + 3) =
          wG (levB (n y) (r y)) * (Kb y + 1 + 1) + wG (levB (n y) (r y)) := by ring
      omega
  have hb' : ∀ q : Y × List Bool, ψS 1000 2 ((n q.1 + 1) * (r q.1 + 1) * (Kb q.1 + 1)) ≤ sz q.1 :=
    fun q => hb q.1
  have hcoef := rPadeCoef_pl (U := gfFam) (par := fun q : Y × List Bool => levB (n q.1) (r q.1))
    (parC (lift1 hn) (lift1 hr) hb') (lift1 hKb) (lift1 hs) (lift1 hlam') pl2 fun q =>
      hb_w hb q.1 le_rfl ((Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (hsl q.1) _)
        (hlamL q.1)) 1).trans (by omega))
  refine rOuter_pl (U := gfFam) (par := fun y => levB (n y) (r y))
    (lamF := fun y => rPadeLam (gfOps (levB (n y) (r y))))
    (rootsF := fun y => rRootsTrG (gfOps (levB (n y) (r y))) (d (levB (n y) (r y)))
      (d (levB (n y) (r y))) (gRootB (levB (n y) (r y))))
    (coefF := fun y => rPadeCoef (gfOps (levB (n y) (r y))))
    (dec := fun y => gDecR (n y) (r y)) (lab := fun y => gLabR (n y) (r y))
    (B := fun y => 2 * ((n y + 1) * ((n y).bits.length + 1)))
    hpar hs hr hKb hlam hroots hcoef (gDecR_C hn hr hb) (gLabR_C hn hr hb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y ws h
    exact (rRootsTrG_length _ _ _ _ _ _ h).trans (hPL y)
  · intro y ws h
    exact rRootsTrG_valid (gfOps_closed _) _ _ _ _ _ h
  · intro y lam z
    exact rPadeCoef_valid (gfOps_closed _) _ _ _ _
  · intro y T'
    exact length_gLabR _ _ _
  · intro y z T' h
    exact gDecR_encLen h
  · intro y
    exact hbX hb y (by norm_num) (m_ge _ _ _).2.2.2.2.2 (decB_le (hb_n hb y))
  · intro y
    exact hb_w hb y le_rfl (by omega)
  · intro y
    exact hbX hb y (by norm_num) (m_ge _ _ _).2.2.1
      (rg_le (by have := (m_ge (n y) (r y) (Kb y)).2.2.1; omega))
include hn hr hKb hT hS hb in
theorem gFullT_C : PL sz (fun y => gFullT (n y) (r y) (Kb y) (T y) (S y)) encY
    (encOption (encList (encList Turing.MultiTapeTM.encNat))) :=
  rFullT_pl (U := gfFam) (par := fun y => levB (n y) (r y))
    (outer := fun y => gOuterR (n y) (r y) (Kb y)) (lab := fun y => gLabR (n y) (r y))
    (T := fun y => ((T y).take (2 * Kb y)).map (gfFit (levB (n y) (r y))))
    (parC hn hr hb) (gOuterR_C hn hr hKb hT hb) hS (gLabR_C hn hr hb) (hb_w0 hb)
end Comp
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.GF HypRecov.SYN
theorem fcvCert : VO.FcvCert 132 1 := fcValL_pl
theorem gFullT_fit (n r Kb : ℕ) (T : List (List Bool)) (S : List ℕ) :
    gFullT n r Kb (T.map (gfFit (levB n r))) S = gFullT n r Kb T S := by
  unfold gFullT
  congr 1
  rw [← List.map_take, List.map_map]
  exact List.map_congr_left fun y _ => gfFit_of_length (length_gfFit _ _)
theorem fcdT_eq (n r Kb : ℕ) (T : List (G (levB n r))) (S : List ℕ) :
    VO.fcdT n r Kb T S = rFullT (fieldOps (G (levB n r)))
      (outerDec PADE.padeLam PADE.padeCoef (d (levB n r)) (gBasis n r) ((gLD n r).innerDec n r)
        ((gLD n r).alphaL r) r Kb) ((gLD n r).alphaL r) S T := by
  unfold VO.fcdT rFullT
  show Option.bind _ _ = Option.bind _ _
  congr 1
  funext M
  rw [List.mergeSort_eq_insertionSort]
  rfl
theorem map_mkB_val (l : ℕ) : ∀ T : List (List Bool),
    (T.map (GFB.mkB l)).map Subtype.val = T.map (gfFit l)
  | [] => rfl
  | y :: T => by
    show (GFB.mkB l y).1 :: (T.map (GFB.mkB l)).map Subtype.val = gfFit l y :: T.map (gfFit l)
    rw [gf_val_mk, map_mkB_val l T]; rfl
theorem fcdB_eq (x : VO.FcdIn) :
    VO.fcdB x = gFullT x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  unfold VO.fcdB
  rw [fcdT_eq, gFull_sem, map_mkB_val, gFullT_fit]
theorem fcdCert : VO.FcdCert 1000 2 :=
  (gFullT_C (Y := VO.FcdIn) (sz := fun x => VO.ψ 1000 2 ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)))
    (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.fst' (PL.snd' (PL.snd' PL.id)))
    (PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))) (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))
    fun _ => le_rfl).congr fun x => (fcdB_eq x).symm
theorem synGCert : VO.SynGCert 148 3 := synGCert_of_fcv fcvCert
theorem fcdCert_shape (x : VO.FcdIn) :
    VO.ψ 1000 2 ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) ≤
      1000 * ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) *
        (Nat.size ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) + 1) ^ 2 + 1000 * (VO.encFcd x).length :=
  Nat.le_add_right _ _
theorem fcvCert_shape (n r k : ℕ) :
    VO.ψ 132 1 ((n + 1) * (r + 1)) ≤
      132 * ((n + 1) * (r + 1) * (k + 1)) * (Nat.size ((n + 1) * (r + 1) * (k + 1)) + 1) ^ 1 := by
  unfold VO.ψ
  have h1 : (n + 1) * (r + 1) ≤ (n + 1) * (r + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 := size_mono h1
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.pow_le_pow_left (by omega) 1)
end HypRecov.IMPL.SYN

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.VO
open Turing.MultiTapeTM renaming encNat → tNat
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.ORC HypRecov.GF
theorem hOrcQ : FC.HOrcQ := hOrcQ_of IMPL.SYN.fcvCert IMPL.SYN.fcdCert
abbrev GIn : Type := ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ
def g4 (x : GIn) : X4 := (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
def ΦOG (T : ℕ → ℕ → ℕ) (C c : ℕ) (x : GIn) : ℕ :=
  ΦPr T (g4 x) + ΦG x.1 x.2.1 x.2.2.1 + ΦV (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1) +
    ψ C c ((x.1 + 1) * (x.2.1 + 1) * (x.2.2.1 + 1)) * 4 ^ x.2.2.2.2.2.length +
    4 ^ (x.2.2.2.2.2.filter (fun i => decide (i < x.1))).length *
      ((encList tNat (x.2.2.2.2.2.filter (fun i => decide (i < x.1)))).length +
        (orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1).bits.length + x.2.1 + qv x.2.1 x.2.2.1 + 1)
section G
variable (T : ℕ → ℕ → ℕ) (hT : LS (fun x : ℕ × ℕ => T x.1 x.2) (encPair tNat tNat) tNat)
  (cT : ℕ) (hTb : ∀ n k, T n k ≤ cT * ((n + 1) * (k + 1)) ^ cT)
  {C c : ℕ} (hsg : SynGCert C c) (hgo : GOddCert)
include hT hTb hsg hgo
theorem orcGR_pl : PL (ΦOG T C c)
    (fun x : GIn => orcGR x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    TOPC.encGI tNat := by
  have hn : PL (ΦOG T C c) (fun x : GIn => x.1) TOPC.encGI tNat := PL.of_LS LS.fst
  have hr : PL (ΦOG T C c) (fun x : GIn => x.2.1) TOPC.encGI tNat := PL.of_LS (LS.fst.comp LS.snd)
  have hk : PL (ΦOG T C c) (fun x : GIn => x.2.2.1) TOPC.encGI tNat :=
    PL.of_LS (LS.fst.comp (LS.snd.comp LS.snd))
  have hi : PL (ΦOG T C c) (fun x : GIn => x.2.2.2.2.1) TOPC.encGI tNat :=
    PL.of_LS (LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd))))
  have hA : PL (ΦOG T C c) (fun x : GIn => x.2.2.2.2.2) TOPC.encGI encNL :=
    PL.of_LS (LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd))))
  have hbG : ∀ x : GIn, ΦG x.1 x.2.1 x.2.2.1 ≤ ΦOG T C c x := fun x => by unfold ΦOG; omega
  have hF := Fd_C hn hr hbG
  have hk1 : PL (ΦOG T C c) (fun x : GIn => 2 * (x.2.2.1 - 1)) TOPC.encGI tNat :=
    PL.natMul' (PL.const 2) (PL.natSub' hk (PL.const 1))
  have hnS : PL (ΦOG T C c) (fun x : GIn => nSyn x.1 x.2.1 x.2.2.1) TOPC.encGI tNat :=
    (PL.natMul' (PL.natMul' hn hk1) hF).congr fun _ => rfl
  have hctx : PL (ΦOG T C c) (fun x : GIn => ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1)
      TOPC.encGI encVC :=
    (ctxOf_pl T hT cT hTb).comp_le (g := g4)
      (PL.of_LS (LS.fst.prod ((LS.fst.comp LS.snd).prod ((LS.fst.comp (LS.snd.comp LS.snd)).prod
        (LS.fst.comp (LS.snd.comp (LS.snd.comp LS.snd)))))))
      (fun x => by unfold ΦOG; omega)
  have hiF : PL (ΦOG T C c) (fun x : GIn => x.2.2.2.2.1 / Fd x.1 x.2.1) TOPC.encGI tNat :=
    PL.ls₂ IMPL.SYN.LS.natDiv hi hF
  have hsyn : PL (ΦOG T C c) (fun x : GIn => synG x.1 x.2.1 x.2.2.1
      (x.2.2.2.2.1 / Fd x.1 x.2.1 / (2 * (x.2.2.1 - 1))) (x.2.2.2.2.1 / Fd x.1 x.2.1 % (2 * (x.2.2.1 - 1)))
      (x.2.2.2.2.1 % Fd x.1 x.2.1) x.2.2.2.2.2) TOPC.encGI tNat :=
    hsg.comp_le (g := fun x : GIn => (x.1, x.2.1, x.2.2.1,
      x.2.2.2.2.1 / Fd x.1 x.2.1 / (2 * (x.2.2.1 - 1)), x.2.2.2.2.1 / Fd x.1 x.2.1 % (2 * (x.2.2.1 - 1)),
      x.2.2.2.2.1 % Fd x.1 x.2.1, x.2.2.2.2.2)) (hn.prod (hr.prod (hk.prod ((PL.ls₂ IMPL.SYN.LS.natDiv hiF hk1).prod
      ((PL.ls₂ HypRecov.LS.LS.natMod hiF hk1).prod ((PL.ls₂ HypRecov.LS.LS.natMod hi hF).prod hA))))))
      (fun x => by unfold ΦOG; dsimp only; omega)
  have hAf : PL (ΦOG T C c) (fun x : GIn => x.2.2.2.2.2.filter (fun i => decide (i < x.1)))
      TOPC.encGI encNL :=
    PL.filterW (t := fun x i => decide (i < x.1)) hA (PL.natLt' pl2 (lift1 hn))
  have hrd : PL (fun y : GIn × List ℕ => ΦOG T C c y.1)
      (fun y => PvR (ctxOf y.1.1 y.1.2.1 y.1.2.2.1 (T y.1.1 y.1.2.2.1) y.1.2.2.2.1)
        (y.1.2.2.2.2.1 - nSyn y.1.1 y.1.2.1 y.1.2.2.1) y.2) (encPair TOPC.encGI encNL) tNat :=
    PvR_pl.comp_le (g := fun y : GIn × List ℕ =>
      (ctxOf y.1.1 y.1.2.1 y.1.2.2.1 (T y.1.1 y.1.2.2.1) y.1.2.2.2.1,
        y.1.2.2.2.2.1 - nSyn y.1.1 y.1.2.1 y.1.2.2.1, y.2)) (lift1 hctx |>.prod ((PL.natSub' (lift1 hi) (lift1 hnS)).prod pl2))
      (fun y => (ΦQ_le_ΦV _).trans (by unfold ΦOG; dsimp only; omega))
  have hver : PL (ΦOG T C c) (fun x : GIn => verGR (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1)
      x.2.1 (qv x.2.1 x.2.2.1) (x.2.2.2.2.1 - nSyn x.1 x.2.1 x.2.2.1) x.2.2.2.2.2) TOPC.encGI tNat :=
    hgo (pf := fun x : GIn => (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1).1)
      (rf := fun x : GIn => x.2.1) (qf := fun x : GIn => qv x.2.1 x.2.2.1)
      (Af := fun x : GIn => x.2.2.2.2.2.filter (fun i => decide (i < x.1)))
      (f := fun x C => PvR (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1)
        (x.2.2.2.2.1 - nSyn x.1 x.2.1 x.2.2.1) C)
      ((PL.of_LS (sz := fun _ : VC => 0) ls_cp).comp_le hctx (fun _ => Nat.zero_le _)) hr
      (PL.of_LS (qv_ls.comp ((LS.fst.comp LS.snd).prod (LS.fst.comp (LS.snd.comp LS.snd))))) hAf hrd
      (fun x => by unfold ΦOG ctxOf ctxP; dsimp only; omega)
  exact (PL.ite (PL.natLt' hi hnS) hsyn hver).congr fun x => by unfold orcGR; simp only [decide_eq_true_eq]
theorem orcG_pl' : PL (ΦOG T C c)
    (fun x : GIn => orcG x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    TOPC.encGI tNat :=
  (orcGR_pl T hT cT hTb hsg hgo).congr fun x => (orcG_eq _ _ _ _ _ _ _).symm
end G
theorem orcG_pl : PL (ΦOG CORE.coreTq 148 3)
    (fun x : GIn => orcG x.1 x.2.1 x.2.2.1 (CORE.coreTq x.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    TOPC.encGI tNat :=
  orcG_pl' CORE.coreTq coreTq_ls 3 coreTq_le IMPL.SYN.synGCert IMPL.SYN.gOddCert
end HypRecov.IMPL.VO

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary frames
  encFramed ComputableInO ComputableInDegree length_frame unframe_frame
  length_le_length_encList length_le_encList_of_mem encList_cons encList_nil)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
variable {α β γ : Type}
theorem clog_two_eq_size (m : ℕ) : Nat.clog 2 m = Nat.size (m - 1) := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have := Nat.lt_size_self (m - 1)
    omega
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) m
    have : 0 < 2 ^ Nat.clog 2 m := Nat.two_pow_pos _
    omega
theorem nCopies_eq (m : ℕ) : nCopies m = 2 * (m - 1).bits.length + 8 := by
  rw [nCopies, clog_two_eq_size, Nat.size_eq_bits_len]
theorem ls_nCopies : LS nCopies tNat tNat := by
  have h : LS (fun m : ℕ => (m - 1).bits.length) tNat tNat :=
    LS_length.comp (LS.bits.comp (LS.sub' LS.id (LS.const 1)))
  exact (LS.add' (LS.mul' (LS.const 2) h) (LS.const 8)).congr fun m => (nCopies_eq m).symm
theorem nCopies_le (m : ℕ) : nCopies m ≤ 2 * m.bits.length + 8 := by
  rw [nCopies_eq]
  have := length_bits_le_of_le' (show m - 1 ≤ m by omega)
  omega
theorem ls_toUnary {f : γ → ℕ} {encIn : γ ↪ List Bool} (hf : LS f encIn tNat)
    (hb : ∃ K, ∀ x, f x ≤ K * ((encIn x).length + 1)) : LS f encIn encUnary := by
  obtain ⟨K, hK⟩ := hb
  have hU : CS (fun n : ℕ => n) (fun n : ℕ => n) tNat encUnary := PL.natToUnary
  exact CS.toLS (CS.comp (Φ := fun n : ℕ => n) (f := fun n : ℕ => n) (g := f) (Ψ := fun _ => 0)
    hU (CS.of_LS hf) ⟨K, fun x => by have := hK x; simpa using this⟩)
theorem padW_eq (q v : ℕ) :
    padW q v = v.bits ++ List.replicate (q.bits.length - v.bits.length) false := by
  rw [padW, Nat.size_eq_bits_len q]
theorem ls_padW : LS (fun p : ℕ × ℕ => padW p.1 p.2) (encPair tNat tNat) tBits := by
  have hc : LS (fun p : ℕ × ℕ => p.1.bits.length - p.2.bits.length) (encPair tNat tNat) tNat :=
    LS.sub' (LS_length.comp (LS.bits.comp LS.fst)) (LS_length.comp (LS.bits.comp LS.snd))
  have hcU : LS (fun p : ℕ × ℕ => p.1.bits.length - p.2.bits.length) (encPair tNat tNat) encUnary :=
    ls_toUnary hc ⟨1, fun p => by
      have := Turing.MultiTapeTM.length_encPair (enc₁ := tNat) (enc₂ := tNat) p
      simp only [Turing.MultiTapeTM.encNat_apply] at this
      omega⟩
  have hr : LS (fun p : ℕ × ℕ => List.replicate (p.1.bits.length - p.2.bits.length) false)
      (encPair tNat tNat) tBits :=
    ls_listToBits.comp ((LS.replicateU (enc := encBool) false).comp hcU)
  exact (HypRecov.LS.LS.append (LS.bits.comp LS.snd) hr).congr fun p => (padW_eq p.1 p.2).symm
theorem length_padW_le (q v : ℕ) : (padW q v).length ≤ q.bits.length + v.bits.length := by
  rw [padW_eq]; simp; omega
theorem ls_unframed {enc : α ↪ List Bool} : LS (fun a : α => a) (encFramed enc) enc := by
  have h := LS.of_encIn_eq (δ := α) (encD := encFramed enc) LS.unframe (fun a => encFramed enc a)
    (fun a => rfl)
  exact LS.of_enc_eq h fun a => by simp
theorem ls_frames : LS frames tBits (encList tBits) :=
  LS.of_poly (ComputableInDegree.inO Turing.MultiTapeTM.computableInDegree_frames)
    (LinB.poly ⟨1, fun _ => by simp⟩) ⟨1, fun _ => by simp⟩
theorem ls_parseCopy : LS parseCopy tBits encCopy :=
  (LS.unframe.prod (ls_frames.comp LS.dropFrame)).congr fun _ => rfl
theorem ls_parseSt : LS parseSt tBits encSt :=
  ((LS.map ls_parseCopy (ls_frames.comp LS.unframe)).prod LS.dropFrame).congr fun _ => rfl
theorem count_eq_countP' (l : List (List Bool)) (x : List Bool) :
    l.count x = l.countP fun a => decide (a = x) := by
  rw [List.count_eq_countP]
  congr 1
  funext a
  rw [Bool.eq_iff_iff]; simp
theorem ls_maj : LS maj (encList tBits) tBits := by
  have hcnt : LS (fun p : List Bool × List (List Bool) => p.2.countP fun a => decide (a = p.1))
      (encPair tBits (encList tBits)) tNat :=
    FLOW.LS.countP (t := fun q : List Bool × List Bool => decide (q.2 = q.1))
      (LS.eq.comp (LS.snd.prod LS.fst))
  have ht : LS (fun q : List (List Bool) × List Bool => decide (q.1.length < 2 * q.1.count q.2))
      (encPair (encList tBits) tBits) encBool :=
    (LS.lt' (FLOW.LS.length.comp LS.fst) (LS.mul' (LS.const 2)
      (hcnt.comp (LS.snd.prod LS.fst)))).congr fun q => by rw [count_eq_countP']
  have hf := FLOW.LS.findWith ht LS.id LS.id
  exact (FLOW.LS.optionGetD [] |>.comp hf).congr fun l => rfl
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary frames
  encFramed ComputableInO ComputableInDegree length_frame unframe_frame
  length_le_length_encList length_le_encList_of_mem encList_cons encList_nil length_encList_take_le
  length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
variable {α β γ π : Type}
theorem length_unframe_add_dropFrame_le :
    ∀ v : List Bool, 2 * (unframe v).length + (dropFrame v).length ≤ v.length
  | [] | [true] => by simp [unframe, dropFrame]
  | false :: v => by simp [unframe, dropFrame]
  | true :: b :: v => by
    have ih := length_unframe_add_dropFrame_le v
    simp only [unframe, dropFrame, List.length_cons]
    omega
theorem ofBits_lt (u : List Bool) : ofBits u < 2 ^ u.length := by
  induction u with
  | nil => simp [ofBits]
  | cons b u ih =>
    have e : ofBits (b :: u) = Nat.bit b (ofBits u) := rfl
    rw [e, Nat.bit_val, List.length_cons, pow_succ]
    cases b <;> simp <;> omega
theorem length_bits_ofBits_le (u : List Bool) : (ofBits u).bits.length ≤ u.length := by
  rw [Nat.size_eq_bits_len, Nat.size_le]; exact ofBits_lt u
theorem length_dropFrame_iter_le : ∀ (i : ℕ) (w : List Bool), (dropFrame^[i] w).length ≤ w.length
  | 0, w => le_rfl
  | i + 1, w => by
    rw [Function.iterate_succ_apply]
    exact (length_dropFrame_iter_le i _).trans (Turing.MultiTapeTM.length_dropFrame_le w)
theorem encList_append {enc : α ↪ List Bool} (l l' : List α) :
    encList enc (l ++ l') = encList enc l ++ encList enc l' := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]
def seStep (s : List Bool × List ℕ) (_ : Bool) : List Bool × List ℕ :=
  if s.1.headD false then (dropFrame s.1.tail, s.2 ++ [ofBits (unframe s.1.tail)]) else ([], s.2)
theorem setElemsF_nil : ∀ f, setElemsF f [] = []
  | 0 => rfl
  | _ + 1 => rfl
theorem foldl_seStep : ∀ (l : List Bool) (w : List Bool) (acc : List ℕ),
    (l.foldl seStep (w, acc)).2 = acc ++ setElemsF l.length w
  | [], w, acc => by simp [setElemsF]
  | b :: l, w, acc => by
    rw [List.foldl_cons]
    rcases w with _ | ⟨c, w'⟩
    · simp only [seStep, List.headD_nil, Bool.false_eq_true, if_false]
      rw [foldl_seStep l [] acc, setElemsF_nil, setElemsF_nil]
    · cases c
      · simp only [seStep, List.headD_cons, Bool.false_eq_true, if_false]
        rw [foldl_seStep l [] acc, setElemsF_nil]
        simp [setElemsF]
      · simp only [seStep, List.headD_cons, if_true, List.tail_cons]
        rw [foldl_seStep l _ _]
        simp [setElemsF]
theorem seStep_inv (s : List Bool × List ℕ) (b : Bool) :
    (seStep s b).1.length + (encList tNat (seStep s b).2).length ≤
      s.1.length + (encList tNat s.2).length := by
  unfold seStep
  rcases s with ⟨_ | ⟨c, w'⟩, acc⟩
  · simp
  · cases c
    · simp
    · simp only [List.headD_cons, if_true, List.tail_cons, List.length_cons]
      have h1 := length_unframe_add_dropFrame_le w'
      have h2 := length_bits_ofBits_le (unframe w')
      have h3 : (encList tNat (acc ++ [ofBits (unframe w')])).length =
          (encList tNat acc).length + (2 * (ofBits (unframe w')).bits.length + 1) := by
        rw [encList_append]; simp
      rw [h3]
      omega
theorem ls_seStep : LS (fun p : (List Bool × List ℕ) × Bool => seStep p.1 p.2)
    (encPair (encPair tBits (encList tNat)) encBool) (encPair tBits (encList tNat)) := by
  have hw : LS (fun p : (List Bool × List ℕ) × Bool => p.1.1)
      (encPair (encPair tBits (encList tNat)) encBool) tBits := LS.fst.comp LS.fst
  have hacc : LS (fun p : (List Bool × List ℕ) × Bool => p.1.2)
      (encPair (encPair tBits (encList tNat)) encBool) (encList tNat) :=
    LS.snd.comp LS.fst
  have ht := ls_bitsTail.comp hw
  exact (LS.ite ((ls_bitsHeadD false).comp hw)
    ((LS.dropFrame.comp ht).prod (LS.snoc.comp (hacc.prod (LS.ofBits.comp (LS.unframe.comp ht)))))
    ((LS.const []).prod hacc)).congr fun p => rfl
theorem ls_setElems5 :
    LS (fun pre : List Bool => setElemsF pre.length (dropFrame^[5] pre)) tBits (encList tNat) := by
  have h := LS.foldl (encA := encBool) (encL := tBits) (encB := encPair tBits (encList tNat))
    (list := fun pre : List Bool => pre) (init := fun pre => (dropFrame^[5] pre, []))
    (step := seStep) LS.id ((LS.dropFrames 5).prod (LS.const [])) ls_seStep ⟨3, fun pre i _ => by
      have hinv := HypRecov.IMPL.foldl_take_inv
        (fun s : List Bool × List ℕ => s.1.length + (encList tNat s.2).length ≤ pre.length)
        seStep pre (dropFrame^[5] pre, [])
        (by simpa using length_dropFrame_iter_le 5 pre)
        (fun s b _ hs => (seStep_inv s b).trans hs) i
      rw [length_encPair]
      simp only [Turing.MultiTapeTM.encBits_apply]
      omega⟩
  exact (LS.snd.comp h).congr fun pre => by
    rw [foldl_seStep]; simp
theorem ls_setElemsSelf : LS (fun w : List Bool => setElemsF w.length w) tBits (encList tNat) := by
  have h := LS.foldl (encA := encBool) (encL := tBits) (encB := encPair tBits (encList tNat))
    (list := fun pre : List Bool => pre) (init := fun pre => (pre, []))
    (step := seStep) LS.id (LS.id.prod (LS.const [])) ls_seStep ⟨3, fun pre i _ => by
      have hinv := HypRecov.IMPL.foldl_take_inv
        (fun s : List Bool × List ℕ => s.1.length + (encList tNat s.2).length ≤ pre.length)
        seStep pre (pre, []) (by simp) (fun s b _ hs => (seStep_inv s b).trans hs) i
      rw [length_encPair]
      simp only [Turing.MultiTapeTM.encBits_apply]
      omega⟩
  exact (LS.snd.comp h).congr fun pre => by
    rw [foldl_seStep]; simp
def zipStep [Inhabited β] (s : List β × List (α × β)) (a : α) : List β × List (α × β) :=
  if s.1.isEmpty then s else (s.1.tail, s.2 ++ [(a, s.1.headD default)])
theorem foldl_zipStep [Inhabited β] : ∀ (l : List α) (l' : List β) (acc : List (α × β)),
    l.foldl zipStep (l', acc) = (l'.drop l.length, acc ++ l.zip l')
  | [], l', acc => by simp
  | a :: l, [], acc => by
    rw [List.foldl_cons, show zipStep ([], acc) a = ([], acc) by simp [zipStep],
      foldl_zipStep l [] acc]; simp
  | a :: l, b :: l', acc => by
    rw [List.foldl_cons, zipStep, if_neg (by simp)]
    simp only [List.tail_cons, List.headD_cons]
    rw [foldl_zipStep l l' _]; simp
theorem length_encList_zip_le {encA : α ↪ List Bool} {encB : β ↪ List Bool} :
    ∀ (l : List α) (l' : List β), (encList (encPair encA encB) (l.zip l')).length ≤
      2 * (encList encA l).length + (encList encB l').length
  | [], l' => by simp
  | a :: l, [] => by simp
  | a :: l, b :: l' => by
    have := length_encList_zip_le (encA := encA) (encB := encB) l l'
    simp only [List.zip_cons_cons, encList_cons, List.length_append, length_frame, length_encPair]
    omega
theorem ls_zip [Inhabited β] {encA : α ↪ List Bool} {encB : β ↪ List Bool} :
    LS (fun p : List α × List β => p.1.zip p.2) (encPair (encList encA) (encList encB))
      (encList (encPair encA encB)) := by
  have hs : LS (fun q : (List β × List (α × β)) × α => zipStep q.1 q.2)
      (encPair (encPair (encList encB) (encList (encPair encA encB))) encA)
      (encPair (encList encB) (encList (encPair encA encB))) :=
    (LS.ite (LS.isEmpty.comp (LS.fst.comp LS.fst)) (LS.fst)
      ((LS.tail.comp (LS.fst.comp LS.fst)).prod (LS.snoc.comp ((LS.snd.comp LS.fst).prod
        (LS.snd.prod ((LS.headD default).comp (LS.fst.comp LS.fst))))))).congr fun q => by
      rfl
  have h := LS.foldl (encA := encA) (encL := encList encA)
    (list := fun p : List α × List β => p.1) (init := fun p => (p.2, [])) LS.fst
    (LS.snd.prod (LS.const [])) hs ⟨3, fun p i _ => by
      rw [foldl_zipStep, length_encPair, List.nil_append]
      have h1 := length_encList_zip_le (encA := encA) (encB := encB) (p.1.take i) p.2
      have h2 := length_encList_take_le encA p.1 i
      have h3 : (encList encB (p.2.drop (p.1.take i).length)).length ≤ (encList encB p.2).length :=
        Turing.MultiTapeTM.SizedListEncoding.length_drop_le (encA := encB) p.2 _
      have h4 := length_encPair (enc₁ := encList encA) (enc₂ := encList encB) p
      dsimp only at *
      omega⟩
  exact (LS.snd.comp h).congr fun p => by rw [foldl_zipStep]; simp
theorem zipWith_eq_map_zip (f : α → β → γ) (l : List α) (l' : List β) :
    List.zipWith f l l' = (l.zip l').map fun p => f p.1 p.2 := by
  induction l generalizing l' with
  | nil => simp
  | cons a l ih => cases l' <;> simp [ih]
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary
  ComputableInO length_le_length_encList length_le_encList_of_mem encList_cons encList_nil
  length_encList_take_le length_encPair length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
variable {α β γ π : Type}
theorem length_encList_eq {enc : α ↪ List Bool} (l : List α) :
    (encList enc l).length = (l.map fun a => 2 * (enc a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]
theorem sum_map_le_sum_map {l : List α} {f g : α → ℕ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
theorem sum_map_mul (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_add]
theorem le_sum_map_of_mem {l : List α} {f : α → ℕ} {a : α} (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | h
    · omega
    · have := ih h; omega
section
variable {Φ : γ → ℕ} {encIn : γ ↪ List Bool}
theorem CS.mapWithS {encP : π ↪ List Bool} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {g : π × α → β} {Φg : π × α → ℕ} {par : γ → π} {list : γ → List α}
    (hg : CS Φg g (encPair encP enc) encB) (hpar : CS Φ par encIn encP)
    (hlist : CS Φ list encIn (encList enc))
    (hsum : ∃ k, ∀ x, ((list x).map fun a =>
      Φg (par x, a) + (encPair encP enc (par x, a)).length + 1).sum ≤ k * (Φ x + (encIn x).length + 1)) :
    CS Φ (fun x => (list x).map fun a => g (par x, a)) encIn (encList encB) := by
  obtain ⟨k, hk⟩ := hsum
  obtain ⟨c, hc⟩ := hg.length_le
  refine CS.mapWith hg hpar hlist ⟨k, fun x a ha => ?_⟩ ⟨(2 * c + 1) * k, fun x => ?_⟩
  · have := le_sum_map_of_mem (f := fun a => Φg (par x, a) + (encPair encP enc (par x, a)).length + 1) ha
    have := hk x
    dsimp only at *
    omega
  · dsimp only
    rw [length_encList_eq, List.map_map]
    calc _ ≤ ((list x).map fun a => (2 * c + 1) *
            (Φg (par x, a) + (encPair encP enc (par x, a)).length + 1)).sum :=
          sum_map_le_sum_map fun a _ => by
            have := hc (par x, a)
            simp only [Function.comp_apply] at this ⊢
            nlinarith
      _ = (2 * c + 1) * ((list x).map fun a =>
            Φg (par x, a) + (encPair encP enc (par x, a)).length + 1).sum := sum_map_mul _ _ _
      _ ≤ (2 * c + 1) * (k * (Φ x + (encIn x).length + 1)) := Nat.mul_le_mul_left _ (hk x)
      _ = _ := by ring
def rmStep (F : π × ℕ → β) (s : π × ℕ × List β) (_ : α) : π × ℕ × List β :=
  (s.1, s.2.1 + 1, s.2.2 ++ [F (s.1, s.2.1)])
theorem foldl_rmStep (F : π × ℕ → β) : ∀ (l : List α) (p : π) (i : ℕ) (acc : List β),
    l.foldl (rmStep F) (p, i, acc) = (p, i + l.length, acc ++ (List.range' i l.length).map fun j => F (p, j))
  | [], p, i, acc => by simp
  | a :: l, p, i, acc => by
    rw [List.foldl_cons, rmStep, foldl_rmStep F l]
    simp [List.range'_succ, Nat.add_assoc, Nat.add_comm 1]
theorem foldl_rmStep0 (F : π × ℕ → β) (l : List α) (p : π) :
    l.foldl (rmStep F) (p, 0, []) = (p, l.length, (List.range l.length).map fun j => F (p, j)) := by
  rw [foldl_rmStep]; simp [List.range_eq_range']
theorem CS.rangeMap {encP : π ↪ List Bool} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {F : π × ℕ → β} {ΦF : π × ℕ → ℕ} {par : γ → π} {list : γ → List α}
    (hF : CS ΦF F (encPair encP tNat) encB) (hpar : CS Φ par encIn encP)
    (hlist : CS Φ list encIn (encList enc))
    (hsize : ∃ k, ∀ x, ∀ i < (list x).length, ΦF (par x, i) ≤ k * (Φ x + (encIn x).length + 1))
    (hout : ∃ k, ∀ x, (encList encB ((List.range (list x).length).map fun i => F (par x, i))).length ≤
      k * (Φ x + (encIn x).length + 1)) :
    CS Φ (fun x => (List.range (list x).length).map fun i => F (par x, i)) encIn (encList encB) := by
  obtain ⟨ks, hks⟩ := hsize
  obtain ⟨ko, hko⟩ := hout
  obtain ⟨cp, hcp⟩ := hpar.length_le
  obtain ⟨cl, hcl⟩ := hlist.length_le
  let encS : π × ℕ × List β ↪ List Bool := encPair encP (encPair tNat (encList encB))
  have hp1 : LS (fun q : (π × ℕ × List β) × α => q.1.1) (encPair encS enc) encP := LS.fst.comp LS.fst
  have hp2 : LS (fun q : (π × ℕ × List β) × α => q.1.2.1) (encPair encS enc) tNat :=
    LS.fst.comp (LS.snd.comp LS.fst)
  have hp3 : LS (fun q : (π × ℕ × List β) × α => q.1.2.2) (encPair encS enc) (encList encB) :=
    LS.snd.comp (LS.snd.comp LS.fst)
  have hFq : CS (fun q : (π × ℕ × List β) × α => ΦF (q.1.1, q.1.2.1))
      (fun q => F (q.1.1, q.1.2.1)) (encPair encS enc) encB :=
    CS.comp hF (CS.of_LS (hp1.prod hp2)) ⟨1, fun q => by dsimp only; omega⟩
  have hstep : CS (fun q : (π × ℕ × List β) × α => ΦF (q.1.1, q.1.2.1))
      (fun q => rmStep F q.1 q.2) (encPair encS enc) encS :=
    CS.prod (CS.of_LS hp1) (CS.prod (CS.of_LS (LS.add' hp2 (LS.const 1)))
      (LS.compCS LS.snoc (CS.prod (CS.of_LS hp3) hFq)))
  have hinit : CS Φ (fun x => (par x, 0, ([] : List β))) encIn encS :=
    CS.prod hpar (CS.of_LS (LS.const _))
  have h := CS.foldl (encA := enc) (encL := encList enc) (encB := encS) (list := list)
    (init := fun x => (par x, 0, ([] : List β))) (step := rmStep F) hlist hinit hstep
    ⟨2 * cp + 2 * cl + ko + 4, fun x i hi => ?_⟩ ⟨ks, fun x i hi => ?_⟩
  · refine (CS.snd' (CS.snd' h)).congr fun x => ?_
    simp only [foldl_rmStep0]
  · rw [foldl_rmStep0]
    have hti : (list x |>.take i).length ≤ (list x).length := List.length_take_le' _ _
    have e : (List.range ((list x).take i).length).map (fun j => F (par x, j)) =
        ((List.range (list x).length).map fun j => F (par x, j)).take ((list x).take i).length := by
      rw [← List.map_take, List.take_range, min_eq_left hti]
    have h1 : (encList encB ((List.range ((list x).take i).length).map fun j => F (par x, j))).length ≤
        ko * (Φ x + (encIn x).length + 1) := by
      rw [e]; exact (length_encList_take_le _ _ _).trans (hko x)
    have h2 := hcp x
    have h3 := hcl x
    have h4 := length_le_length_encList enc (list x)
    have h5 := length_bits_le_self ((list x).take i).length
    simp only [encS, length_encPair, Turing.MultiTapeTM.encNat_apply]
    dsimp only at h2 h3
    nlinarith
  · rw [foldl_rmStep0]
    have : ((list x).take i).length = i := by rw [List.length_take]; omega
    simp only [this]
    exact hks x i hi
end
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary encFramed
  ComputableInO length_le_length_encList length_le_encList_of_mem encList_cons encList_nil
  length_encList_take_le length_encPair length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
variable {α β γ π X : Type}
def ΨT (C c : ℕ) (a : ℕ × ℕ × ℕ × ℕ × X) : ℕ := nCopies a.2.2.2.1 * ΦS C c a.1 a.2.1 a.2.2.1
theorem one_le_ΦS {C : ℕ} (hC : 1 ≤ C) (c n r k : ℕ) : 1 ≤ ΦS C c n r k := by
  unfold ΦS
  have h1 : 1 ≤ (n + 1) * (r + 1) * (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 1 ≤ (Nat.size ((n + 1) * (r + 1) * (k + 1)) + 1) ^ c := Nat.one_le_pow _ _ (by omega)
  have : 1 ≤ C * ((n + 1) * (r + 1) * (k + 1)) := Nat.one_le_iff_ne_zero.2 (by positivity)
  nlinarith
theorem prod3_le_ΦS {C : ℕ} (hC : 1 ≤ C) (c n r k : ℕ) : (n + 1) * (r + 1) * (k + 1) ≤ ΦS C c n r k := by
  unfold ΦS
  have h2 : 1 ≤ (Nat.size ((n + 1) * (r + 1) * (k + 1)) + 1) ^ c := Nat.one_le_pow _ _ (by omega)
  have : (n + 1) * (r + 1) * (k + 1) ≤ C * ((n + 1) * (r + 1) * (k + 1)) := Nat.le_mul_of_pos_left _ hC
  exact this.trans (Nat.le_mul_of_pos_right _ h2)
theorem encNI_le {C : ℕ} (hC : 1 ≤ C) (c n r k : ℕ) : (encNI (n, r, k)).length ≤ 2 * ΦS C c n r k := by
  have h := prod3_le_ΦS hC c n r k
  have hn := length_bits_le_self n
  have hr := length_bits_le_self r
  have hk := length_bits_le_self k
  have e : (n + 1) * (r + 1) * (k + 1) = (n + 1) * (r + 1) + k * ((n + 1) * (r + 1)) := by ring
  have e2 : (n + 1) * (r + 1) = n + 1 + r * (n + 1) := by ring
  have h1 : k ≤ k * ((n + 1) * (r + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : r ≤ r * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have : n + r + k + 1 ≤ (n + 1) * (r + 1) * (k + 1) := by omega
  simp only [encNI, length_encPair, Turing.MultiTapeTM.encNat_apply]
  omega
theorem nCopies_pos (m : ℕ) : 1 ≤ nCopies m := by unfold nCopies; omega
theorem ΦS_le_ΨT {C : ℕ} (c : ℕ) (a : ℕ × ℕ × ℕ × ℕ × X) : ΦS C c a.1 a.2.1 a.2.2.1 ≤ ΨT C c a := by
  unfold ΨT; exact Nat.le_mul_of_pos_left _ (nCopies_pos _)
theorem sum_map_const_add (l : List α) (A : ℕ) (f : α → ℕ) :
    (l.map fun a => A + f a).sum = l.length * A + (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring
theorem sum_length_le_encList {enc : α ↪ List Bool} (l : List α) :
    (l.map fun a => (enc a).length).sum ≤ (encList enc l).length := by
  rw [length_encList_eq]; exact sum_map_le_sum_map fun a _ => by omega
section proj
variable {encX : X ↪ List Bool}
abbrev encT (encX : X ↪ List Bool) : ℕ × ℕ × ℕ × ℕ × X ↪ List Bool :=
  encPair tNat (encPair tNat (encPair tNat (encPair tNat encX)))
theorem ls_pn : LS (fun a : ℕ × ℕ × ℕ × ℕ × X => a.1) (encT encX) tNat := LS.fst
theorem ls_pr : LS (fun a : ℕ × ℕ × ℕ × ℕ × X => a.2.1) (encT encX) tNat := LS.fst.comp LS.snd
theorem ls_pk : LS (fun a : ℕ × ℕ × ℕ × ℕ × X => a.2.2.1) (encT encX) tNat :=
  LS.fst.comp (LS.snd.comp LS.snd)
theorem ls_pm : LS (fun a : ℕ × ℕ × ℕ × ℕ × X => a.2.2.2.1) (encT encX) tNat :=
  LS.fst.comp (LS.snd.comp (LS.snd.comp LS.snd))
theorem ls_px : LS (fun a : ℕ × ℕ × ℕ × ℕ × X => a.2.2.2.2) (encT encX) encX :=
  LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd))
theorem ls_p3 : LS (fun a : ℕ × ℕ × ℕ × ℕ × X => ((a.1, a.2.1, a.2.2.1) : ℕ × ℕ × ℕ)) (encT encX) encNI :=
  ls_pn.prod (ls_pr.prod ls_pk)
theorem len_px_le (a : ℕ × ℕ × ℕ × ℕ × X) : (encX a.2.2.2.2).length ≤ (encT encX a).length := by
  simp only [encT, length_encPair]; omega
end proj
theorem decTF_cs {Co : CoreSk} {C c : ℕ} (hC : 1 ≤ C)
    (hD : CS (fun a : ℕ × ℕ × ℕ × List Bool × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.dec a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) encDI tBits) :
    CS (ΨT C c) (decTF Co) encDecT tBits := by
  have hin : LS (fun p : (ℕ × ℕ × ℕ) × Copy => ((p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.map ofBits) :
      ℕ × ℕ × ℕ × List Bool × List ℕ)) (encPair encNI encCopy) encDI :=
    (LS.fst.comp LS.fst).prod ((LS.fst.comp (LS.snd.comp LS.fst)).prod
      ((LS.snd.comp (LS.snd.comp LS.fst)).prod ((LS.fst.comp LS.snd).prod
        (LS.map LS.ofBits (LS.snd.comp LS.snd)))))
  have hg : CS (fun p : (ℕ × ℕ × ℕ) × Copy => ΦS C c p.1.1 p.1.2.1 p.1.2.2)
      (fun p => Co.dec p.1.1 p.1.2.1 p.1.2.2 p.2.1 (p.2.2.map ofBits)) (encPair encNI encCopy) tBits :=
    CS.comp hD (CS.of_LS hin) ⟨1, fun p => by dsimp only; omega⟩
  have hst : LS (fun a : ℕ × ℕ × ℕ × ℕ × (List Copy × List Bool) => a.2.2.2.2) encDecT encSt :=
    ls_unframed.comp (ls_px (encX := encFramed encSt))
  have hlist : LS (fun a : ℕ × ℕ × ℕ × ℕ × (List Copy × List Bool) =>
      a.2.2.2.2.1.take (nCopies a.2.2.2.1)) encDecT (encList encCopy) :=
    ls_takeN.comp ((LS.fst.comp hst).prod (ls_nCopies.comp (ls_pm (encX := encFramed encSt))))
  have hm := CS.mapWithS (Φ := ΨT C c) (encIn := encDecT) hg (CS.of_LS ls_p3) (CS.of_LS hlist)
    ⟨9, fun a => ?_⟩
  · exact (LS.compCS ls_maj hm).congr fun a => rfl
  · set l := a.2.2.2.2.1.take (nCopies a.2.2.2.1)
    have hΦ := one_le_ΦS hC c a.1 a.2.1 a.2.2.1
    have hNI := encNI_le hC c a.1 a.2.1 a.2.2.1
    calc (l.map fun x => ΦS C c a.1 a.2.1 a.2.2.1 +
            (encPair encNI encCopy ((a.1, a.2.1, a.2.2.1), x)).length + 1).sum
        ≤ (l.map fun x => 9 * ΦS C c a.1 a.2.1 a.2.2.1 + (encCopy x).length).sum :=
          sum_map_le_sum_map fun x _ => by rw [length_encPair]; dsimp only; omega
      _ = l.length * (9 * ΦS C c a.1 a.2.1 a.2.2.1) + (l.map fun x => (encCopy x).length).sum :=
          sum_map_const_add _ _ _
      _ ≤ 9 * ΨT C c a + (encDecT a).length := by
          have h1 : l.length ≤ nCopies a.2.2.2.1 := List.length_take_le _ _
          have h2 := sum_length_le_encList (enc := encCopy) l
          have h3 : (encList encCopy l).length ≤ (encList encCopy a.2.2.2.2.1).length :=
            length_encList_take_le encCopy a.2.2.2.2.1 (nCopies a.2.2.2.1)
          have h4 : (encList encCopy a.2.2.2.2.1).length ≤ (encSt a.2.2.2.2).length := by
            show _ ≤ (encPair (encList encCopy) tBits a.2.2.2.2).length
            rw [length_encPair]; omega
          have h5 : (encSt a.2.2.2.2).length ≤ (encFramed encSt a.2.2.2.2).length := by
            simp [Turing.MultiTapeTM.encFramed_apply]; omega
          have h6 := len_px_le (encX := encFramed encSt) a
          have h7 : l.length * (9 * ΦS C c a.1 a.2.1 a.2.2.1) ≤ 9 * ΨT C c a := by
            unfold ΨT
            calc l.length * (9 * ΦS C c a.1 a.2.1 a.2.2.1)
                ≤ nCopies a.2.2.2.1 * (9 * ΦS C c a.1 a.2.1 a.2.2.1) := Nat.mul_le_mul_right _ h1
              _ = 9 * (nCopies a.2.2.2.1 * ΦS C c a.1 a.2.1 a.2.2.1) := by ring
          change (encT (encFramed encSt) a).length ≥ _ at h6
          show _ ≤ 9 * ΨT C c a + (encT (encFramed encSt) a).length
          omega
      _ ≤ 9 * (ΨT C c a + (encDecT a).length + 1) := by omega
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary encFramed
  ComputableInO length_le_length_encList length_le_encList_of_mem encList_cons encList_nil
  length_encList_take_le length_encPair length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
variable {α : Type}
def ΨR (C c : ℕ) (pre : List Bool) : ℕ :=
  nCopies (LS.natField 3 pre) * ΦS C c (LS.natField 0 pre) (LS.natField 1 pre) (LS.natField 2 pre)
theorem ls_nf (i : ℕ) : LS (LS.natField i) tBits tNat := HypRecov.LS.LS.natField i
theorem ls_p3R : LS (fun pre : List Bool =>
    ((LS.natField 0 pre, LS.natField 1 pre, LS.natField 2 pre) : ℕ × ℕ × ℕ)) tBits encNI :=
  (ls_nf 0).prod ((ls_nf 1).prod (ls_nf 2))
theorem ls_stR : LS (fun pre : List Bool => parseSt (LS.field 4 pre)) tBits encSt :=
  ls_parseSt.comp (HypRecov.LS.LS.field 4)
theorem ls_copiesR : LS (fun pre : List Bool =>
    (parseSt (LS.field 4 pre)).1.take (nCopies (LS.natField 3 pre))) tBits (encList encCopy) :=
  ls_takeN.comp ((LS.fst.comp ls_stR).prod (ls_nCopies.comp (ls_nf 3)))
theorem ΦS_le_ΨR {C : ℕ} (c : ℕ) (pre : List Bool) :
    ΦS C c (LS.natField 0 pre) (LS.natField 1 pre) (LS.natField 2 pre) ≤ ΨR C c pre := by
  unfold ΨR; exact Nat.le_mul_of_pos_left _ (nCopies_pos _)
theorem foldl_append_eq (L : List (List α)) (acc : List α) :
    L.foldl (fun acc l => acc ++ l) acc = acc ++ L.flatten := by
  induction L generalizing acc with
  | nil => simp
  | cons l L ih => simp [ih]
theorem length_encList_flatten_le {enc : α ↪ List Bool} (L : List (List α)) :
    (encList enc L.flatten).length ≤ (encList (encList enc) L).length := by
  induction L with
  | nil => simp
  | cons l L ih => simp only [List.flatten_cons, encList_append, encList_cons, List.length_append,
      length_frame]; omega
theorem ls_flatten {enc : α ↪ List Bool} :
    LS (fun L : List (List α) => L.flatten) (encList (encList enc)) (encList enc) := by
  have h := LS.foldl (encA := encList enc) (encL := encList (encList enc)) (encB := encList enc)
    (list := fun L : List (List α) => L) (init := fun _ => []) (step := fun acc l => acc ++ l)
    LS.id (LS.const []) FLOW.LS.listAppend ⟨1, fun L i _ => by
      rw [foldl_append_eq, List.nil_append]
      have := length_encList_flatten_le (enc := enc) (L.take i)
      have := length_encList_take_le (encList enc) L i
      omega⟩
  exact h.congr fun L => by rw [foldl_append_eq, List.nil_append]
def modsC (Co : CoreSk) (p : (ℕ × ℕ × ℕ) × Copy) : List ℕ :=
  (Co.md p.1.1 p.1.2.1 p.1.2.2 p.2.1).take p.2.2.length
theorem modsC_cs {Co : CoreSk} {C c : ℕ}
    (hM : CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.md a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat)) :
    CS (fun p : (ℕ × ℕ × ℕ) × Copy => ΦS C c p.1.1 p.1.2.1 p.1.2.2) (modsC Co)
      (encPair encNI encCopy) (encList tNat) := by
  have hmi : LS (fun p : (ℕ × ℕ × ℕ) × Copy => ((p.1.1, p.1.2.1, p.1.2.2, p.2.1) :
      ℕ × ℕ × ℕ × List Bool)) (encPair encNI encCopy) encMI :=
    (LS.fst.comp LS.fst).prod ((LS.fst.comp (LS.snd.comp LS.fst)).prod
      ((LS.snd.comp (LS.snd.comp LS.fst)).prod (LS.fst.comp LS.snd)))
  have hmd : CS (fun p : (ℕ × ℕ × ℕ) × Copy => ΦS C c p.1.1 p.1.2.1 p.1.2.2)
      (fun p => Co.md p.1.1 p.1.2.1 p.1.2.2 p.2.1) (encPair encNI encCopy) (encList tNat) :=
    CS.comp hM (CS.of_LS hmi) ⟨1, fun p => by dsimp only; omega⟩
  have hlen : LS (fun p : (ℕ × ℕ × ℕ) × Copy => p.2.2.length) (encPair encNI encCopy) tNat :=
    FLOW.LS.length.comp (LS.snd.comp LS.snd)
  exact (LS.compCS ls_takeN (CS.prod hmd (CS.of_LS hlen))).congr fun p => rfl
theorem updModsF_eq' (Co : CoreSk) (pre : List Bool) :
    updModsF Co pre = (((parseSt (LS.field 4 pre)).1.take (nCopies (LS.natField 3 pre))).map fun x =>
      modsC Co ((LS.natField 0 pre, LS.natField 1 pre, LS.natField 2 pre), x)).flatten := by
  simp only [updModsF, modsC, List.flatMap_def]
theorem copiesR_sum (C c : ℕ) (hC : 1 ≤ C) : ∃ K, ∀ pre : List Bool,
    (((parseSt (LS.field 4 pre)).1.take (nCopies (LS.natField 3 pre))).map fun x =>
      ΦS C c (LS.natField 0 pre) (LS.natField 1 pre) (LS.natField 2 pre) +
        (encPair encNI encCopy ((LS.natField 0 pre, LS.natField 1 pre, LS.natField 2 pre), x)).length
          + 1).sum ≤ K * (ΨR C c pre + pre.length + 1) := by
  obtain ⟨K, hK⟩ := ls_stR.length_le
  refine ⟨K + 7, fun pre => ?_⟩
  set n := LS.natField 0 pre
  set r := LS.natField 1 pre
  set k := LS.natField 2 pre
  set l := (parseSt (LS.field 4 pre)).1.take (nCopies (LS.natField 3 pre))
  have hΦ := one_le_ΦS hC c n r k
  have hNI := encNI_le hC c n r k
  have h1 : l.length ≤ nCopies (LS.natField 3 pre) := List.length_take_le _ _
  have h2 := sum_length_le_encList (enc := encCopy) l
  have h3 : (encList encCopy l).length ≤ (encList encCopy (parseSt (LS.field 4 pre)).1).length :=
    length_encList_take_le _ _ _
  have h4 : (encList encCopy (parseSt (LS.field 4 pre)).1).length ≤
      (encSt (parseSt (LS.field 4 pre))).length := by
    show _ ≤ (encPair (encList encCopy) tBits _).length
    rw [length_encPair]; omega
  have h5 : (encSt (parseSt (LS.field 4 pre))).length ≤ K * (pre.length + 1) := hK pre
  have h7 : l.length * (7 * ΦS C c n r k) ≤ 7 * ΨR C c pre := by
    unfold ΨR
    calc l.length * (7 * ΦS C c n r k) ≤ nCopies (LS.natField 3 pre) * (7 * ΦS C c n r k) :=
          Nat.mul_le_mul_right _ h1
      _ = 7 * (nCopies (LS.natField 3 pre) * ΦS C c n r k) := by ring
  calc (l.map fun x => ΦS C c n r k + (encPair encNI encCopy ((n, r, k), x)).length + 1).sum
      ≤ (l.map fun x => 7 * ΦS C c n r k + (encCopy x).length).sum :=
        sum_map_le_sum_map fun x _ => by rw [length_encPair]; dsimp only; omega
    _ = l.length * (7 * ΦS C c n r k) + (l.map fun x => (encCopy x).length).sum :=
        sum_map_const_add _ _ _
    _ ≤ (K + 7) * (ΨR C c pre + pre.length + 1) := by nlinarith
theorem updModsF_cs {Co : CoreSk} {C c : ℕ} (hC : 1 ≤ C)
    (hM : CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.md a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat)) :
    CS (ΨR C c) (updModsF Co) tBits (encList tNat) := by
  obtain ⟨K, hK⟩ := copiesR_sum C c hC
  have hm := CS.mapWithS (Φ := ΨR C c) (encIn := tBits) (modsC_cs (Co := Co) hM) (CS.of_LS ls_p3R)
    (CS.of_LS ls_copiesR) ⟨K, fun pre => hK pre⟩
  exact (LS.compCS ls_flatten hm).congr fun pre => (updModsF_eq' Co pre).symm
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary encFramed
  ComputableInO length_le_length_encList length_le_encList_of_mem encList_cons encList_nil
  length_encList_take_le length_encPair length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
variable {α β γ π X : Type}
theorem ls_getDN {enc : α ↪ List Bool} (d : α) :
    LS (fun p : List α × ℕ => p.1.getD p.2 d) (encPair (encList enc) tNat) enc :=
  ((LS.headD d).comp ls_dropN).congr fun p => (HypRecov.IMPL.getD_eq_headD_drop _ _ _).symm
theorem sum_getD_bits_le : ∀ (md : List ℕ) (W : ℕ),
    ((List.range W).map fun i => (md.getD i 1).bits.length).sum ≤
      (md.map fun q => q.bits.length).sum + W
  | [], W => by
    have : ((List.range W).map fun i => (([] : List ℕ).getD i 1).bits.length) = List.replicate W 1 := by
      rw [List.eq_replicate_iff]; simp
    rw [this]; simp
  | q :: md, 0 => by simp
  | q :: md, W + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have h := sum_getD_bits_le md W
    have e : ((fun i => ((q :: md).getD i 1).bits.length) ∘ Nat.succ) =
        fun i => (md.getD i 1).bits.length := by funext i; simp
    rw [e]
    simp only [List.getD_cons_zero, List.sum_cons, List.map_cons]
    omega
theorem map_getD_range (l : List α) (d : α) : (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
def subW (q : ℕ) (w w' : List Bool) : List Bool := padW q ((ofBits w + (q - ofBits w')) % q)
theorem length_subW_le (q : ℕ) (w w' : List Bool) :
    (subW q w w').length ≤ 2 * q.bits.length + w.length := by
  unfold subW
  refine (length_padW_le _ _).trans ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.zero_sub, Nat.add_zero, Nat.mod_zero]
    have := length_bits_ofBits_le w
    omega
  · have : ((ofBits w + (q - ofBits w')) % q).bits.length ≤ q.bits.length :=
      length_bits_le_of_le' (Nat.mod_lt _ hq).le
    omega
def subF (q : (List ℕ × List (List Bool) × List (List Bool)) × ℕ) : List Bool :=
  subW (q.1.1.getD q.2 1) (q.1.2.1.getD q.2 []) (q.1.2.2.getD q.2 [])
theorem ls_subF : LS subF (encPair (encPair (encList tNat) (encPair (encList tBits) (encList tBits))) tNat)
    tBits := by
  have hq : LS (fun q : (List ℕ × List (List Bool) × List (List Bool)) × ℕ => q.1.1.getD q.2 1)
      (encPair (encPair (encList tNat) (encPair (encList tBits) (encList tBits))) tNat) tNat :=
    (ls_getDN 1).comp ((LS.fst.comp LS.fst).prod LS.snd)
  have hw : LS (fun q : (List ℕ × List (List Bool) × List (List Bool)) × ℕ =>
      ofBits (q.1.2.1.getD q.2 []))
      (encPair (encPair (encList tNat) (encPair (encList tBits) (encList tBits))) tNat) tNat :=
    LS.ofBits.comp ((ls_getDN []).comp ((LS.fst.comp (LS.snd.comp LS.fst)).prod LS.snd))
  have hw' : LS (fun q : (List ℕ × List (List Bool) × List (List Bool)) × ℕ =>
      ofBits (q.1.2.2.getD q.2 []))
      (encPair (encPair (encList tNat) (encPair (encList tBits) (encList tBits))) tNat) tNat :=
    LS.ofBits.comp ((ls_getDN []).comp ((LS.snd.comp (LS.snd.comp LS.fst)).prod LS.snd))
  exact (ls_padW.comp (hq.prod (LS.mod' (LS.add' hw (LS.sub' hq hw')) hq))).congr fun q => rfl
theorem subCopy_eq (Co : CoreSk) (n r k : ℕ) (x x' : Copy) :
    subCopy Co n r k x x' = (x.1, (List.range x.2.length).map fun i =>
      subF ((Co.md n r k x.1, x.2, x'.2), i)) := by
  simp only [subCopy, subF, subW]
abbrev encSP : (ℕ × ℕ × ℕ) × (Copy × Copy) ↪ List Bool := encPair encNI (encPair encCopy encCopy)
theorem subCopy_cs {Co : CoreSk} {C c : ℕ}
    (hM : CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.md a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat)) :
    CS (fun p : (ℕ × ℕ × ℕ) × (Copy × Copy) => ΦS C c p.1.1 p.1.2.1 p.1.2.2)
      (fun p => subCopy Co p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) encSP encCopy := by
  have hρ : LS (fun p : (ℕ × ℕ × ℕ) × (Copy × Copy) => p.2.1.1) encSP tBits :=
    LS.fst.comp (LS.fst.comp LS.snd)
  have hmi : LS (fun p : (ℕ × ℕ × ℕ) × (Copy × Copy) =>
      ((p.1.1, p.1.2.1, p.1.2.2, p.2.1.1) : ℕ × ℕ × ℕ × List Bool)) encSP encMI :=
    (LS.fst.comp LS.fst).prod ((LS.fst.comp (LS.snd.comp LS.fst)).prod
      ((LS.snd.comp (LS.snd.comp LS.fst)).prod hρ))
  have hmd : CS (fun p : (ℕ × ℕ × ℕ) × (Copy × Copy) => ΦS C c p.1.1 p.1.2.1 p.1.2.2)
      (fun p => Co.md p.1.1 p.1.2.1 p.1.2.2 p.2.1.1) encSP (encList tNat) :=
    CS.comp hM (CS.of_LS hmi) ⟨1, fun p => by dsimp only; omega⟩
  obtain ⟨cM, hcM⟩ := hmd.length_le
  have hws : LS (fun p : (ℕ × ℕ × ℕ) × (Copy × Copy) => p.2.1.2) encSP (encList tBits) :=
    LS.snd.comp (LS.fst.comp LS.snd)
  have hws' : LS (fun p : (ℕ × ℕ × ℕ) × (Copy × Copy) => p.2.2.2) encSP (encList tBits) :=
    LS.snd.comp (LS.snd.comp LS.snd)
  have hpar := CS.prod hmd (CS.prod (CS.of_LS hws) (CS.of_LS hws'))
  have hwords := CS.rangeMap (ΦF := fun _ => 0) (CS.of_LS ls_subF) hpar (CS.of_LS hws)
    ⟨0, fun _ _ _ => Nat.zero_le _⟩ ⟨4 * cM + 8, fun p => ?_⟩
  · exact (CS.prod (CS.of_LS hρ) hwords).congr fun p => (subCopy_eq Co _ _ _ _ _).symm
  ·
    have h6 : (encList tNat (Co.md p.1.1 p.1.2.1 p.1.2.2 p.2.1.1)).length ≤
        cM * (ΦS C c p.1.1 p.1.2.1 p.1.2.2 + (encSP p).length + 1) := hcM p
    have h8 : (encList tBits p.2.1.2).length ≤ (encSP p).length := by
      simp only [encSP, encCopy, length_encPair]; omega
    set md := Co.md p.1.1 p.1.2.1 p.1.2.2 p.2.1.1
    set ws := p.2.1.2
    rw [length_encList_eq, List.map_map]
    have h1 : ((List.range ws.length).map ((fun b => 2 * (tBits b).length + 1) ∘
        fun i => subF ((md, ws, p.2.2.2), i))).sum ≤
        ((List.range ws.length).map fun i =>
          4 * (md.getD i 1).bits.length + (2 * (ws.getD i []).length + 1)).sum :=
      sum_map_le_sum_map fun i _ => by
        have := length_subW_le (md.getD i 1) (ws.getD i []) (p.2.2.2.getD i [])
        simp only [Function.comp_apply, Turing.MultiTapeTM.encBits_apply, subF]
        omega
    have h2 : ((List.range ws.length).map fun i =>
          4 * (md.getD i 1).bits.length + (2 * (ws.getD i []).length + 1)).sum =
        4 * ((List.range ws.length).map fun i => (md.getD i 1).bits.length).sum +
          ((List.range ws.length).map fun i => 2 * (ws.getD i []).length + 1).sum := by
      rw [← sum_map_mul, ← List.sum_map_add]
    have h3 := sum_getD_bits_le md ws.length
    have h4 : ((List.range ws.length).map fun i => 2 * (ws.getD i []).length + 1).sum =
        (encList tBits ws).length := by
      rw [length_encList_eq]
      conv_rhs => rw [← map_getD_range ws []]
      rw [List.map_map]; rfl
    have h5 : (md.map fun q => q.bits.length).sum ≤ (encList tNat md).length := by
      rw [length_encList_eq]; exact sum_map_le_sum_map fun q _ => by simp; omega
    have h7 := length_le_length_encList tBits ws
    show _ ≤ (4 * cM + 8) * (ΦS C c p.1.1 p.1.2.1 p.1.2.2 + (encSP p).length + 1)
    have e : (4 * cM + 8) * (ΦS C c p.1.1 p.1.2.1 p.1.2.2 + (encSP p).length + 1) =
        4 * (cM * (ΦS C c p.1.1 p.1.2.1 p.1.2.2 + (encSP p).length + 1)) +
          8 * (ΦS C c p.1.1 p.1.2.1 p.1.2.2 + (encSP p).length + 1) := by ring
    rw [e]
    omega
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary encFramed
  ComputableInO length_le_length_encList length_le_encList_of_mem encList_cons encList_nil
  length_encList_take_le length_encPair length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
abbrev GCtx := ℕ × ℕ × ℕ × List Bool × List ℕ
abbrev encGCtx : GCtx ↪ List Bool := encPair tNat (encPair tNat (encPair tNat (encPair tBits (encList tNat))))
abbrev PU := GCtx × List ℕ × List (List Bool) × List ℕ
abbrev encPU : PU ↪ List Bool :=
  encPair encGCtx (encPair (encList tNat) (encPair (encList tBits) (encList tNat)))
def updF (Co : CoreSk) (q : PU × ℕ) : List Bool :=
  padW (q.1.2.1.getD q.2 1) ((ofBits (q.1.2.2.1.getD q.2 []) + q.1.2.2.2.getD q.2 0 *
    Co.g q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.2 q.1.1.2.2.2.2) % q.1.2.1.getD q.2 1)
theorem updF_cs {Co : CoreSk} {C c : ℕ}
    (hG : CS (fun a : ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.g a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) encGI tNat) :
    CS (fun q : PU × ℕ => ΦS C c q.1.1.1 q.1.1.2.1 q.1.1.2.2.1) (updF Co) (encPair encPU tNat) tBits := by
  have hgc : LS (fun q : PU × ℕ => q.1.1) (encPair encPU tNat) encGCtx := LS.fst.comp LS.fst
  have hgi : LS (fun q : PU × ℕ => ((q.1.1.1, q.1.1.2.1, q.1.1.2.2.1, q.1.1.2.2.2.1, q.2, q.1.1.2.2.2.2) :
      ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ)) (encPair encPU tNat) encGI :=
    (LS.fst.comp hgc).prod ((LS.fst.comp (LS.snd.comp hgc)).prod
      ((LS.fst.comp (LS.snd.comp (LS.snd.comp hgc))).prod
        ((LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp hgc)))).prod
          (LS.snd.prod (LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp hgc))))))))
  have hg : CS (fun q : PU × ℕ => ΦS C c q.1.1.1 q.1.1.2.1 q.1.1.2.2.1)
      (fun q => Co.g q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.2 q.1.1.2.2.2.2)
      (encPair encPU tNat) tNat :=
    CS.comp hG (CS.of_LS hgi) ⟨1, fun q => by dsimp only; omega⟩
  have hq : LS (fun q : PU × ℕ => q.1.2.1.getD q.2 1) (encPair encPU tNat) tNat :=
    (ls_getDN 1).comp ((LS.fst.comp (LS.snd.comp LS.fst)).prod LS.snd)
  have hw : LS (fun q : PU × ℕ => ofBits (q.1.2.2.1.getD q.2 [])) (encPair encPU tNat) tNat :=
    LS.ofBits.comp ((ls_getDN []).comp ((LS.fst.comp (LS.snd.comp (LS.snd.comp LS.fst))).prod LS.snd))
  have hr : LS (fun q : PU × ℕ => q.1.2.2.2.getD q.2 0) (encPair encPU tNat) tNat :=
    (ls_getDN 0).comp ((LS.snd.comp (LS.snd.comp (LS.snd.comp LS.fst))).prod LS.snd)
  have hv : LS (fun p : (ℕ × ℕ × ℕ) × ℕ => (p.1.2.1 + p.1.2.2 * p.2) % p.1.1)
      (encPair (encPair tNat (encPair tNat tNat)) tNat) tNat :=
    LS.mod' (LS.add' (LS.fst.comp (LS.snd.comp LS.fst))
      (LS.mul' (LS.snd.comp (LS.snd.comp LS.fst)) LS.snd)) (LS.fst.comp LS.fst)
  have hval : CS (fun q : PU × ℕ => ΦS C c q.1.1.1 q.1.1.2.1 q.1.1.2.2.1)
      (fun q => (ofBits (q.1.2.2.1.getD q.2 []) + q.1.2.2.2.getD q.2 0 *
        Co.g q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.2 q.1.1.2.2.2.2) % q.1.2.1.getD q.2 1)
      (encPair encPU tNat) tNat :=
    LS.compCS hv (CS.prod (CS.of_LS (hq.prod (hw.prod hr))) hg)
  exact (LS.compCS ls_padW (CS.prod (CS.of_LS hq) hval)).congr fun q => rfl
abbrev UIn := (ℕ × ℕ × ℕ × List ℕ) × Copy × List ℕ
abbrev encUIn : UIn ↪ List Bool :=
  encPair (encPair tNat (encPair tNat (encPair tNat (encList tNat)))) (encPair encCopy (encList tNat))
theorem updCopy_eq' (Co : CoreSk) (u : UIn) :
    updCopy Co u.1.1 u.1.2.1 u.1.2.2.1 u.1.2.2.2 u.2.1 u.2.2 =
      (u.2.1.1, (List.range u.2.1.2.length).map fun i =>
        updF Co (((u.1.1, u.1.2.1, u.1.2.2.1, u.2.1.1, u.1.2.2.2),
          Co.md u.1.1 u.1.2.1 u.1.2.2.1 u.2.1.1, u.2.1.2, u.2.2), i)) := by
  simp only [updCopy, updF]
theorem length_updF_le (Co : CoreSk) (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q) (q : PU × ℕ)
    (hmd : q.1.2.1 = Co.md q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1) :
    (updF Co q).length ≤ (q.1.2.1.getD q.2 1).bits.length := by
  have hq : 0 < q.1.2.1.getD q.2 1 := by
    rw [List.getD_eq_getElem?_getD]
    rcases h : q.1.2.1[q.2]? with _ | x
    · simp
    · simp only [Option.getD_some]
      rw [hmd] at h
      exact hpos _ _ _ _ _ (List.mem_of_getElem? h)
  unfold updF
  rw [length_padW (Nat.mod_lt _ hq), Nat.size_eq_bits_len]
theorem updCopy_cs {Co : CoreSk} {C c : ℕ} (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (hM : CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.md a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat))
    (hG : CS (fun a : ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.g a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) encGI tNat) :
    CS (fun u : UIn => ΦS C c u.1.1 u.1.2.1 u.1.2.2.1)
      (fun u => updCopy Co u.1.1 u.1.2.1 u.1.2.2.1 u.1.2.2.2 u.2.1 u.2.2) encUIn encCopy := by
  have hn : LS (fun u : UIn => u.1.1) encUIn tNat := LS.fst.comp LS.fst
  have hr : LS (fun u : UIn => u.1.2.1) encUIn tNat := LS.fst.comp (LS.snd.comp LS.fst)
  have hk : LS (fun u : UIn => u.1.2.2.1) encUIn tNat := LS.fst.comp (LS.snd.comp (LS.snd.comp LS.fst))
  have hA : LS (fun u : UIn => u.1.2.2.2) encUIn (encList tNat) :=
    LS.snd.comp (LS.snd.comp (LS.snd.comp LS.fst))
  have hρ : LS (fun u : UIn => u.2.1.1) encUIn tBits := LS.fst.comp (LS.fst.comp LS.snd)
  have hws : LS (fun u : UIn => u.2.1.2) encUIn (encList tBits) := LS.snd.comp (LS.fst.comp LS.snd)
  have hrs : LS (fun u : UIn => u.2.2) encUIn (encList tNat) := LS.snd.comp LS.snd
  have hmd : CS (fun u : UIn => ΦS C c u.1.1 u.1.2.1 u.1.2.2.1)
      (fun u => Co.md u.1.1 u.1.2.1 u.1.2.2.1 u.2.1.1) encUIn (encList tNat) :=
    CS.comp hM (CS.of_LS (hn.prod (hr.prod (hk.prod hρ)))) ⟨1, fun u => by dsimp only; omega⟩
  obtain ⟨cM, hcM⟩ := hmd.length_le
  have hpar : CS (fun u : UIn => ΦS C c u.1.1 u.1.2.1 u.1.2.2.1)
      (fun u => (((u.1.1, u.1.2.1, u.1.2.2.1, u.2.1.1, u.1.2.2.2) : GCtx),
        Co.md u.1.1 u.1.2.1 u.1.2.2.1 u.2.1.1, u.2.1.2, u.2.2)) encUIn encPU :=
    CS.prod (CS.of_LS (hn.prod (hr.prod (hk.prod (hρ.prod hA))))) (CS.prod hmd (CS.of_LS (hws.prod hrs)))
  have hwords := CS.rangeMap (updF_cs (Co := Co) hG) hpar (CS.of_LS hws)
    ⟨1, fun u _ _ => by dsimp only; omega⟩ ⟨2 * cM + 6, fun u => ?_⟩
  · exact (CS.prod (CS.of_LS hρ) hwords).congr fun u => (updCopy_eq' Co u).symm
  · have h6 : (encList tNat (Co.md u.1.1 u.1.2.1 u.1.2.2.1 u.2.1.1)).length ≤
        cM * (ΦS C c u.1.1 u.1.2.1 u.1.2.2.1 + (encUIn u).length + 1) := hcM u
    have h8 : (encList tBits u.2.1.2).length ≤ (encUIn u).length := by
      simp only [encUIn, encCopy, length_encPair]; omega
    set md := Co.md u.1.1 u.1.2.1 u.1.2.2.1 u.2.1.1
    set ws := u.2.1.2
    rw [length_encList_eq, List.map_map]
    have h1 : ((List.range ws.length).map ((fun b => 2 * (tBits b).length + 1) ∘
        fun i => updF Co (((u.1.1, u.1.2.1, u.1.2.2.1, u.2.1.1, u.1.2.2.2), md, ws, u.2.2), i))).sum ≤
        ((List.range ws.length).map fun i => 2 * (md.getD i 1).bits.length + 1).sum :=
      sum_map_le_sum_map fun i _ => by
        have := length_updF_le Co hpos (((u.1.1, u.1.2.1, u.1.2.2.1, u.2.1.1, u.1.2.2.2), md, ws, u.2.2), i)
          rfl
        dsimp only at this
        simp only [Function.comp_apply, Turing.MultiTapeTM.encBits_apply]
        omega
    have h2 : ((List.range ws.length).map fun i => 2 * (md.getD i 1).bits.length + 1).sum =
        2 * ((List.range ws.length).map fun i => (md.getD i 1).bits.length).sum + ws.length := by
      rw [List.sum_map_add, sum_map_mul]; simp
    have h3 := sum_getD_bits_le md ws.length
    have h5 : (md.map fun q => q.bits.length).sum ≤ (encList tNat md).length := by
      rw [length_encList_eq]; exact sum_map_le_sum_map fun q _ => by simp; omega
    have h7 := length_le_length_encList tBits ws
    show _ ≤ (2 * cM + 6) * (ΦS C c u.1.1 u.1.2.1 u.1.2.2.1 + (encUIn u).length + 1)
    have e : (2 * cM + 6) * (ΦS C c u.1.1 u.1.2.1 u.1.2.2.1 + (encUIn u).length + 1) =
        2 * (cM * (ΦS C c u.1.1 u.1.2.1 u.1.2.2.1 + (encUIn u).length + 1)) +
          6 * (ΦS C c u.1.1 u.1.2.1 u.1.2.2.1 + (encUIn u).length + 1) := by ring
    rw [e]
    omega
theorem length_updCopy_le (Co : CoreSk) (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (n r k : ℕ) (A : List ℕ) (x : Copy) (rs : List ℕ) :
    (encCopy (updCopy Co n r k A x rs)).length ≤
      2 * x.1.length + 1 + 2 * (encList tNat (Co.md n r k x.1)).length + 3 * (encList tBits x.2).length := by
  have e := updCopy_eq' Co ((n, r, k, A), x, rs)
  simp only at e
  rw [e]
  set md := Co.md n r k x.1
  simp only [encCopy, length_encPair, Turing.MultiTapeTM.encBits_apply]
  rw [length_encList_eq, List.map_map]
  have h1 : ((List.range x.2.length).map ((fun b => 2 * (tBits b).length + 1) ∘
      fun i => updF Co (((n, r, k, x.1, A), md, x.2, rs), i))).sum ≤
      ((List.range x.2.length).map fun i => 2 * (md.getD i 1).bits.length + 1).sum :=
    sum_map_le_sum_map fun i _ => by
      have := length_updF_le Co hpos (((n, r, k, x.1, A), md, x.2, rs), i) rfl
      dsimp only at this
      simp only [Function.comp_apply, Turing.MultiTapeTM.encBits_apply]
      omega
  have h2 : ((List.range x.2.length).map fun i => 2 * (md.getD i 1).bits.length + 1).sum =
      2 * ((List.range x.2.length).map fun i => (md.getD i 1).bits.length).sum + x.2.length := by
    rw [List.sum_map_add, sum_map_mul]; simp
  have h3 := sum_getD_bits_le md x.2.length
  have h5 : (md.map fun q => q.bits.length).sum ≤ (encList tNat md).length := by
    rw [length_encList_eq]; exact sum_map_le_sum_map fun q _ => by simp; omega
  have h7 := length_le_length_encList tBits x.2
  omega
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary encFramed
  ComputableInO length_le_length_encList length_le_encList_of_mem encList_cons encList_nil
  length_encList_take_le length_encPair length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
abbrev Ctx4 := ℕ × ℕ × ℕ × List ℕ
abbrev encCtx4 : Ctx4 ↪ List Bool := encPair tNat (encPair tNat (encPair tNat (encList tNat)))
abbrev USt := (Ctx4 × List ℕ) × List Copy
abbrev encUSt : USt ↪ List Bool := encPair (encPair encCtx4 (encList tNat)) (encList encCopy)
def lenC (Co : CoreSk) (c : Ctx4) (x : Copy) : ℕ := ((Co.md c.1 c.2.1 c.2.2.1 x.1).take x.2.length).length
def upStep (Co : CoreSk) (s : USt) (x : Copy) : USt :=
  ((s.1.1, s.1.2.drop (lenC Co s.1.1 x)),
    s.2 ++ [updCopy Co s.1.1.1 s.1.1.2.1 s.1.1.2.2.1 s.1.1.2.2.2 x (s.1.2.take (lenC Co s.1.1 x))])
theorem foldl_upStep (Co : CoreSk) (c : Ctx4) : ∀ (cs : List Copy) (rs : List ℕ) (acc : List Copy),
    (cs.foldl (upStep Co) ((c, rs), acc)).2 = acc ++ updCopies Co c.1 c.2.1 c.2.2.1 c.2.2.2 cs rs ∧
      (cs.foldl (upStep Co) ((c, rs), acc)).1.1 = c ∧
      ∃ j, (cs.foldl (upStep Co) ((c, rs), acc)).1.2 = rs.drop j
  | [], rs, acc => ⟨by simp [updCopies], rfl, 0, by simp⟩
  | x :: cs, rs, acc => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2, j, h3⟩ := foldl_upStep Co c cs (rs.drop (lenC Co c x))
      (acc ++ [updCopy Co c.1 c.2.1 c.2.2.1 c.2.2.2 x (rs.take (lenC Co c x))])
    refine ⟨?_, h2, lenC Co c x + j, ?_⟩
    · rw [show upStep Co ((c, rs), acc) x = ((c, rs.drop (lenC Co c x)),
        acc ++ [updCopy Co c.1 c.2.1 c.2.2.1 c.2.2.2 x (rs.take (lenC Co c x))]) from rfl, h1]
      simp [updCopies, lenC]
    · rw [show upStep Co ((c, rs), acc) x = ((c, rs.drop (lenC Co c x)),
        acc ++ [updCopy Co c.1 c.2.1 c.2.2.1 c.2.2.2 x (rs.take (lenC Co c x))]) from rfl, h3,
        List.drop_drop]
theorem length_updCopies_le (Co : CoreSk) (n r k : ℕ) (A : List ℕ) (F : Copy → ℕ)
    (hF : ∀ x rs, (encCopy (updCopy Co n r k A x rs)).length ≤ F x) :
    ∀ (cs : List Copy) (rs : List ℕ), (encList encCopy (updCopies Co n r k A cs rs)).length ≤
      (cs.map fun x => 2 * F x + 1).sum
  | [], rs => by simp [updCopies]
  | x :: cs, rs => by
    simp only [updCopies, encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
    have := hF x (rs.take ((Co.md n r k x.1).take x.2.length).length)
    have := length_updCopies_le Co n r k A F hF cs (rs.drop ((Co.md n r k x.1).take x.2.length).length)
    omega
theorem upStep_cs {Co : CoreSk} {C c : ℕ} (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (hM : CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.md a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat))
    (hG : CS (fun a : ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.g a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) encGI tNat) :
    CS (fun q : USt × Copy => ΦS C c q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1)
      (fun q => upStep Co q.1 q.2) (encPair encUSt encCopy) encUSt := by
  have hc : LS (fun q : USt × Copy => q.1.1.1) (encPair encUSt encCopy) encCtx4 :=
    LS.fst.comp (LS.fst.comp LS.fst)
  have hrs : LS (fun q : USt × Copy => q.1.1.2) (encPair encUSt encCopy) (encList tNat) :=
    LS.snd.comp (LS.fst.comp LS.fst)
  have hacc : LS (fun q : USt × Copy => q.1.2) (encPair encUSt encCopy) (encList encCopy) :=
    LS.snd.comp LS.fst
  have hx : LS (fun q : USt × Copy => q.2) (encPair encUSt encCopy) encCopy := LS.snd
  have hmi : LS (fun q : USt × Copy => ((q.1.1.1.1, q.1.1.1.2.1, q.1.1.1.2.2.1, q.2.1) :
      ℕ × ℕ × ℕ × List Bool)) (encPair encUSt encCopy) encMI :=
    (LS.fst.comp hc).prod ((LS.fst.comp (LS.snd.comp hc)).prod
      ((LS.fst.comp (LS.snd.comp (LS.snd.comp hc))).prod (LS.fst.comp hx)))
  have hmd : CS (fun q : USt × Copy => ΦS C c q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1)
      (fun q => Co.md q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1 q.2.1) (encPair encUSt encCopy) (encList tNat) :=
    CS.comp hM (CS.of_LS hmi) ⟨1, fun q => by dsimp only; omega⟩
  have hl : CS (fun q : USt × Copy => ΦS C c q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1)
      (fun q => lenC Co q.1.1.1 q.2) (encPair encUSt encCopy) tNat :=
    (LS.compCS (FLOW.LS.length.comp ls_takeN)
      (CS.prod hmd (CS.of_LS (FLOW.LS.length.comp (LS.snd.comp hx))))).congr fun q => rfl
  have hu : CS (fun q : USt × Copy => ΦS C c q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1)
      (fun q => ((q.1.1.1, q.2, q.1.1.2.take (lenC Co q.1.1.1 q.2)) : UIn)) (encPair encUSt encCopy) encUIn :=
    CS.prod (CS.of_LS hc) (CS.prod (CS.of_LS hx) (LS.compCS ls_takeN (CS.prod (CS.of_LS hrs) hl)))
  have hcopy := CS.comp (updCopy_cs (Co := Co) hpos hM hG) hu ⟨1, fun q => by dsimp only; omega⟩
  exact (CS.prod (CS.prod (CS.of_LS hc) (LS.compCS ls_dropN (CS.prod (CS.of_LS hrs) hl)))
    (LS.compCS LS.snoc (CS.prod (CS.of_LS hacc) hcopy))).congr fun q => rfl
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary encFramed
  ComputableInO length_le_length_encList length_le_encList_of_mem encList_cons encList_nil
  length_encList_take_le length_encPair length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
abbrev encHI : List Bool × List ℕ ↪ List Bool := encPair tBits (encList tNat)
def ctxR (pre : List Bool) : Ctx4 :=
  (LS.natField 0 pre, LS.natField 1 pre, LS.natField 2 pre, setElemsF pre.length (dropFrame^[5] pre))
theorem ls_ctxR : LS ctxR tBits encCtx4 :=
  ((ls_nf 0).prod ((ls_nf 1).prod ((ls_nf 2).prod ls_setElems5))).congr fun _ => rfl
def copiesR (pre : List Bool) : List Copy :=
  (parseSt (LS.field 4 pre)).1.take (nCopies (LS.natField 3 pre))
theorem updHRawF_eq' (Co : CoreSk) (p : List Bool × List ℕ) :
    updHRawF Co p = encSt (((copiesR p.1).foldl (upStep Co) ((ctxR p.1, p.2), [])).2,
      (parseSt (LS.field 4 p.1)).2) := by
  rw [(foldl_upStep Co (ctxR p.1) (copiesR p.1) p.2 []).1]
  rfl
theorem length_encMI_le4 (n r k : ℕ) (ρ : List Bool) :
    (encMI (n, r, k, ρ)).length ≤ 2 * (encNI (n, r, k)).length + ρ.length + 1 := by
  simp only [encMI, encNI, length_encPair, Turing.MultiTapeTM.encBits_apply]; omega
theorem sum_map_take_le {α : Type} (f : α → ℕ) : ∀ (l : List α) (i : ℕ),
    ((l.take i).map f).sum ≤ (l.map f).sum
  | [], i => by simp
  | a :: l, 0 => by simp
  | a :: l, i + 1 => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
    have := sum_map_take_le f l i; omega
theorem updHRawF_cs {Co : CoreSk} {C c : ℕ} (hC : 1 ≤ C)
    (hpos : ∀ n r k ρ, ∀ q ∈ Co.md n r k ρ, 0 < q)
    (hM : CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.md a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat))
    (hG : CS (fun a : ℕ × ℕ × ℕ × List Bool × ℕ × List ℕ => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.g a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) encGI tNat) :
    CS (fun p : List Bool × List ℕ => ΨR C c p.1) (updHRawF Co) encHI tBits := by
  obtain ⟨cM, hcM⟩ := hM.length_le
  obtain ⟨KA, hKA⟩ := ls_setElems5.length_le
  obtain ⟨Kst, hKst⟩ := ls_stR.length_le
  have hstep := upStep_cs (Co := Co) hpos hM hG
  have hlist : LS (fun p : List Bool × List ℕ => copiesR p.1) encHI (encList encCopy) :=
    ls_copiesR.comp LS.fst
  have hinit : LS (fun p : List Bool × List ℕ => (((ctxR p.1, p.2), []) : USt)) encHI encUSt :=
    ((ls_ctxR.comp LS.fst).prod LS.snd).prod (LS.const [])
  have hF : ∀ (p : List Bool × List ℕ) (x : Copy) (rs : List ℕ),
      (encCopy (updCopy Co (ctxR p.1).1 (ctxR p.1).2.1 (ctxR p.1).2.2.1 (ctxR p.1).2.2.2 x rs)).length ≤
        (2 * cM + 5) * (encCopy x).length + 14 * cM * ΦS C c (ctxR p.1).1 (ctxR p.1).2.1 (ctxR p.1).2.2.1 := by
    intro p x rs
    set n := (ctxR p.1).1
    set r := (ctxR p.1).2.1
    set k := (ctxR p.1).2.2.1
    have h1 := length_updCopy_le Co hpos n r k (ctxR p.1).2.2.2 x rs
    have h2 : (encList tNat (Co.md n r k x.1)).length ≤
        cM * (ΦS C c n r k + (encMI (n, r, k, x.1)).length + 1) := hcM (n, r, k, x.1)
    have h3 := length_encMI_le4 n r k x.1
    have hΦ := one_le_ΦS hC c n r k
    have hNI := encNI_le hC c n r k
    have h4 : (encCopy x).length = 2 * x.1.length + 1 + (encList tBits x.2).length := by
      simp [encCopy]
    have h5 : cM * (ΦS C c n r k + (encMI (n, r, k, x.1)).length + 1) ≤
        cM * (7 * ΦS C c n r k + x.1.length) := Nat.mul_le_mul_left _ (by omega)
    have e : cM * (7 * ΦS C c n r k + x.1.length) = 7 * (cM * ΦS C c n r k) + cM * x.1.length := by ring
    have e2 : (2 * cM + 5) * (encCopy x).length = 2 * (cM * (encCopy x).length) + 5 * (encCopy x).length := by
      ring
    have e3 : 14 * cM * ΦS C c n r k = 14 * (cM * ΦS C c n r k) := by ring
    have h6 : cM * x.1.length ≤ cM * (encCopy x).length := Nat.mul_le_mul_left _ (by omega)
    omega
  have h := CS.foldl (Φ := fun p : List Bool × List ℕ => ΨR C c p.1) (encIn := encHI)
    (encA := encCopy) (encL := encList encCopy) (encB := encUSt)
    (list := fun p => copiesR p.1) (init := fun p => ((ctxR p.1, p.2), [])) (step := upStep Co)
    (CS.of_LS hlist) (CS.of_LS hinit) hstep ?_ ⟨1, fun p i hi => ?_⟩
  · refine CS.of_enc_eq (encOut := encSt) ((CS.prod (CS.snd' h)
      (CS.of_LS (LS.snd.comp (ls_stR.comp LS.fst)))).congr fun p => rfl) fun p => ?_
    rw [updHRawF_eq']; rfl
  · obtain ⟨KC, hKC⟩ := ls_ctxR.length_le
    obtain ⟨Ks, hKs⟩ := copiesR_sum C c hC
    set M := 2 * (2 * cM + 5) + 28 * cM + 1 with hMdef
    refine ⟨4 * KC + 6 + M * Ks, fun p i hi => ?_⟩
    obtain ⟨h1, h2, j, h3⟩ := foldl_upStep Co (ctxR p.1) ((copiesR p.1).take i) p.2 []
    have hst : ((copiesR p.1).take i).foldl (upStep Co) (init := ((ctxR p.1, p.2), [])) =
        ((ctxR p.1, p.2.drop j), updCopies Co (ctxR p.1).1 (ctxR p.1).2.1 (ctxR p.1).2.2.1
          (ctxR p.1).2.2.2 ((copiesR p.1).take i) p.2) := by
      exact Prod.ext (Prod.ext h2 h3) (by rw [h1, List.nil_append])
    rw [hst]
    have hc : (encCtx4 (ctxR p.1)).length ≤ KC * ((tBits p.1).length + 1) := hKC p.1
    have hd : (encList tNat (p.2.drop j)).length ≤ (encList tNat p.2).length := by
      conv_rhs => rw [← List.take_append_drop j p.2, encList_append, List.length_append]
      omega
    have hu : (encList encCopy (updCopies Co (ctxR p.1).1 (ctxR p.1).2.1 (ctxR p.1).2.2.1 (ctxR p.1).2.2.2
        ((copiesR p.1).take i) p.2)).length ≤ (((copiesR p.1).take i).map fun x => 2 * ((2 * cM + 5) *
          (encCopy x).length + 14 * cM * ΦS C c (ctxR p.1).1 (ctxR p.1).2.1 (ctxR p.1).2.2.1) + 1).sum :=
      length_updCopies_le Co (ctxR p.1).1 (ctxR p.1).2.1 (ctxR p.1).2.2.1 (ctxR p.1).2.2.2 _
        (hF p) ((copiesR p.1).take i) p.2
    have ht := sum_map_take_le (fun x => 2 * ((2 * cM + 5) * (encCopy x).length +
      14 * cM * ΦS C c (ctxR p.1).1 (ctxR p.1).2.1 (ctxR p.1).2.2.1) + 1) (copiesR p.1) i
    have hm : ((copiesR p.1).map fun x => 2 * ((2 * cM + 5) * (encCopy x).length +
        14 * cM * ΦS C c (ctxR p.1).1 (ctxR p.1).2.1 (ctxR p.1).2.2.1) + 1).sum ≤
        M * ((copiesR p.1).map fun x =>
          ΦS C c (LS.natField 0 p.1) (LS.natField 1 p.1) (LS.natField 2 p.1) +
            (encPair encNI encCopy ((LS.natField 0 p.1, LS.natField 1 p.1, LS.natField 2 p.1), x)).length
              + 1).sum := by
      rw [← sum_map_mul]
      refine sum_map_le_sum_map fun x _ => ?_
      have e1 : (encPair encNI encCopy ((LS.natField 0 p.1, LS.natField 1 p.1, LS.natField 2 p.1), x)).length
          = 2 * (encNI (LS.natField 0 p.1, LS.natField 1 p.1, LS.natField 2 p.1)).length + 1 +
            (encCopy x).length := length_encPair ..
      have e2 : (ctxR p.1).1 = LS.natField 0 p.1 := rfl
      have e3 : (ctxR p.1).2.1 = LS.natField 1 p.1 := rfl
      have e4 : (ctxR p.1).2.2.1 = LS.natField 2 p.1 := rfl
      rw [e1, e2, e3, e4]
      set Φ := ΦS C c (LS.natField 0 p.1) (LS.natField 1 p.1) (LS.natField 2 p.1)
      set E := (encCopy x).length
      set N := (encNI (LS.natField 0 p.1, LS.natField 1 p.1, LS.natField 2 p.1)).length
      have : 2 * ((2 * cM + 5) * E + 14 * cM * Φ) + 1 ≤ M * (Φ + (2 * N + 1 + E) + 1) := by
        rw [hMdef]; nlinarith [Nat.zero_le N, Nat.zero_le Φ, Nat.zero_le E, Nat.zero_le cM]
      exact this
    have hs : ((copiesR p.1).map fun x =>
          ΦS C c (LS.natField 0 p.1) (LS.natField 1 p.1) (LS.natField 2 p.1) +
            (encPair encNI encCopy ((LS.natField 0 p.1, LS.natField 1 p.1, LS.natField 2 p.1), x)).length
              + 1).sum ≤ Ks * (ΨR C c p.1 + p.1.length + 1) := hKs p.1
    have hMK : M * (Ks * (ΨR C c p.1 + p.1.length + 1)) = M * Ks * (ΨR C c p.1 + p.1.length + 1) := by
      ring
    have hlen : (encHI p).length = 2 * p.1.length + 1 + (encList tNat p.2).length := length_encPair ..
    have hbits : (tBits p.1).length = p.1.length := rfl
    have hMs := Nat.mul_le_mul_left M hs
    rw [hbits] at hc
    have key : (encUSt ((ctxR p.1, p.2.drop j), updCopies Co (ctxR p.1).1 (ctxR p.1).2.1 (ctxR p.1).2.2.1
          (ctxR p.1).2.2.2 ((copiesR p.1).take i) p.2)).length ≤
        4 * (KC * (p.1.length + 1)) + 2 * (encList tNat p.2).length + 3 +
          M * Ks * (ΨR C c p.1 + p.1.length + 1) := by
      simp only [encUSt, encCtx4, length_encPair] at hc ⊢
      omega
    set X := ΨR C c p.1 + (encHI p).length + 1
    have hX : ΨR C c p.1 + p.1.length + 1 ≤ X := by omega
    have hKX : KC * (p.1.length + 1) ≤ KC * X := Nat.mul_le_mul_left _ (by omega)
    have hMX : M * Ks * (ΨR C c p.1 + p.1.length + 1) ≤ M * Ks * X := Nat.mul_le_mul_left _ hX
    have hgoal : (4 * KC + 6 + M * Ks) * X = 4 * (KC * X) + 6 * X + M * Ks * X := by ring
    rw [hgoal]
    omega
  · obtain ⟨-, h2, -⟩ := foldl_upStep Co (ctxR p.1) ((copiesR p.1).take i) p.2 []
    rw [h2]
    have := ΦS_le_ΨR (C := C) c p.1
    show ΦS C c (ctxR p.1).1 (ctxR p.1).2.1 (ctxR p.1).2.2.1 ≤ 1 * (ΨR C c p.1 + (encHI p).length + 1)
    simp only [ctxR]; omega
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.TOPC
open Turing.MultiTapeTM (frame unframe dropFrame ofBits encPair encList encBool encUnary encFramed
  ComputableInO length_le_length_encList length_le_encList_of_mem encList_cons encList_nil
  length_encList_take_le length_encPair length_frame)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL.FLOW HypRecov.TOP
abbrev StT := List Copy × List Bool
theorem subTF_eq' (Co : CoreSk) (a : ℕ × ℕ × ℕ × ℕ × StT × StT) :
    subTF Co a = ((((a.2.2.2.2.1.1.take (nCopies a.2.2.2.1)).zip a.2.2.2.2.2.1).map fun p =>
      subCopy Co a.1 a.2.1 a.2.2.1 p.1 p.2), a.2.2.2.2.1.2) := by
  simp only [subTF, zipWith_eq_map_zip]
theorem subTF_cs {Co : CoreSk} {C c : ℕ} (hC : 1 ≤ C)
    (hM : CS (fun a : ℕ × ℕ × ℕ × List Bool => ΦS C c a.1 a.2.1 a.2.2.1)
      (fun a => Co.md a.1 a.2.1 a.2.2.1 a.2.2.2) encMI (encList tNat)) :
    CS (ΨT C c) (subTF Co) encSubT encSt := by
  have hg := subCopy_cs (Co := Co) hM
  have hss : LS (fun a : ℕ × ℕ × ℕ × ℕ × StT × StT => a.2.2.2.2) encSubT
      (encPair encSt (encFramed encSt)) := ls_px
  have hs1 : LS (fun a : ℕ × ℕ × ℕ × ℕ × StT × StT => a.2.2.2.2.1) encSubT encSt := LS.fst.comp hss
  have hs2 : LS (fun a : ℕ × ℕ × ℕ × ℕ × StT × StT => a.2.2.2.2.2) encSubT encSt :=
    ls_unframed.comp (LS.snd.comp hss)
  have hl1 : LS (fun a : ℕ × ℕ × ℕ × ℕ × StT × StT => a.2.2.2.2.1.1.take (nCopies a.2.2.2.1))
      encSubT (encList encCopy) :=
    ls_takeN.comp ((LS.fst.comp hs1).prod (ls_nCopies.comp ls_pm))
  have hlist : LS (fun a : ℕ × ℕ × ℕ × ℕ × StT × StT =>
      (a.2.2.2.2.1.1.take (nCopies a.2.2.2.1)).zip a.2.2.2.2.2.1) encSubT
      (encList (encPair encCopy encCopy)) :=
    ls_zip.comp (hl1.prod (LS.fst.comp hs2))
  have hm := CS.mapWithS (Φ := ΨT C c) (encIn := encSubT) hg (CS.of_LS ls_p3) (CS.of_LS hlist)
    ⟨7, fun a => ?_⟩
  · exact (CS.prod hm (CS.of_LS (LS.snd.comp hs1))).congr fun a => (subTF_eq' Co a).symm
  · set l1 := a.2.2.2.2.1.1.take (nCopies a.2.2.2.1)
    set l := l1.zip a.2.2.2.2.2.1
    have hΦ := one_le_ΦS hC c a.1 a.2.1 a.2.2.1
    have hNI := encNI_le hC c a.1 a.2.1 a.2.2.1
    have hz : (encList (encPair encCopy encCopy) l).length ≤
        2 * (encList encCopy l1).length + (encList encCopy a.2.2.2.2.2.1).length :=
      length_encList_zip_le (encA := encCopy) (encB := encCopy) l1 a.2.2.2.2.2.1
    have hzl : l.length ≤ nCopies a.2.2.2.1 := by
      simp only [l, l1, List.length_zip]
      exact (min_le_left _ _).trans (List.length_take_le _ _)
    have hsum := sum_length_le_encList (enc := encPair encCopy encCopy) l
    have h3 : (encList encCopy l1).length ≤ (encList encCopy a.2.2.2.2.1.1).length :=
      length_encList_take_le encCopy _ _
    have h4 : (encList encCopy a.2.2.2.2.1.1).length ≤ (encSt a.2.2.2.2.1).length := by
      show _ ≤ (encPair (encList encCopy) tBits a.2.2.2.2.1).length
      rw [length_encPair]; omega
    have h5 : (encList encCopy a.2.2.2.2.2.1).length ≤ (encSt a.2.2.2.2.2).length := by
      show _ ≤ (encPair (encList encCopy) tBits a.2.2.2.2.2).length
      rw [length_encPair]; omega
    have h6 : 2 * (encSt a.2.2.2.2.1).length + (encSt a.2.2.2.2.2).length ≤ (encSubT a).length := by
      have := len_px_le (encX := encPair encSt (encFramed encSt)) a
      change _ ≤ (encT (encPair encSt (encFramed encSt)) a).length
      simp only [length_encPair, Turing.MultiTapeTM.encFramed_apply, length_frame] at this ⊢
      omega
    have h7 : l.length * (7 * ΦS C c a.1 a.2.1 a.2.2.1) ≤ 7 * ΨT C c a := by
      unfold ΨT
      calc l.length * (7 * ΦS C c a.1 a.2.1 a.2.2.1)
          ≤ nCopies a.2.2.2.1 * (7 * ΦS C c a.1 a.2.1 a.2.2.1) := Nat.mul_le_mul_right _ hzl
        _ = 7 * (nCopies a.2.2.2.1 * ΦS C c a.1 a.2.1 a.2.2.1) := by ring
    calc (l.map fun x => ΦS C c a.1 a.2.1 a.2.2.1 +
            (encSP ((a.1, a.2.1, a.2.2.1), x)).length + 1).sum
        ≤ (l.map fun x => 7 * ΦS C c a.1 a.2.1 a.2.2.1 + (encPair encCopy encCopy x).length).sum :=
          sum_map_le_sum_map fun x _ => by rw [encSP, length_encPair]; dsimp only; omega
      _ = l.length * (7 * ΦS C c a.1 a.2.1 a.2.2.1) +
            (l.map fun x => (encPair encCopy encCopy x).length).sum := sum_map_const_add _ _ _
      _ ≤ 7 * (ΨT C c a + (encSubT a).length + 1) := by omega
end HypRecov.IMPL.TOPC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open HypRecov.IMPL.AGM HypRecov.AGM
def t3Mod (p : ℕ) (x : T3) : T3 := (x.1 % pm p, x.2.1 % pm p, x.2.2 % pm p)
theorem castT_t3Mod {p : ℕ} (hp : 0 < p) (x : T3) : castT p (t3Mod p x) = castT p x := by
  simp only [castT, t3Mod, pm_of_pos hp, ZMod.natCast_mod]
theorem t3Mod_le (p : ℕ) (x : T3) : (t3Mod p x).1 ≤ p ∧ (t3Mod p x).2.1 ≤ p ∧ (t3Mod p x).2.2 ≤ p := by
  have h : ∀ a, a % pm p ≤ p := fun a => by
    rcases Nat.eq_zero_or_pos p with h0 | hp
    · subst h0; simp [pm, Nat.mod_one]
    · rw [pm_of_pos hp]; exact (Nat.mod_lt _ hp).le
  exact ⟨h _, h _, h _⟩
def kEntry (p n Lφ B D1 : ℕ) (vals : List ℕ) (i a φ ρ j : ℕ) : T3 :=
  t3Mod p (triN vals (CORE.fIdx Lφ B D1 (i * n + a) φ ρ j 0))
def kRegs (p n Lφ B D1 : ℕ) (vals : List ℕ) (i a : ℕ) : RegsN :=
  (List.range Lφ).map fun φ => (List.range B).map fun ρ => (List.range D1).map fun j =>
    kEntry p n Lφ B D1 vals i a φ ρ j
def kSample (p n l Lφ B S D1 : ℕ) (col : List (List ℕ)) (seedBits : List (List (List Bool)))
    (vals : List ℕ) (i c : ℕ) : List (ℕ × ℕ) :=
  forestDecodeN p n l Lφ B (K2.sampU n col i c) (K2.sampSeeds Lφ B S seedBits i c)
    ((K2.sampU n col i c).map (kRegs p n Lφ B D1 vals i))
def k2CN (p n l Lφ B S L h D1 : ℕ) (col : List (List ℕ)) (seedBits : List (List (List Bool)))
    (vals : List ℕ) : List (ℕ × ℕ) :=
  (List.range L).flatMap fun i => (List.range h).flatMap fun c =>
    kSample p n l Lφ B S D1 col seedBits vals i c
theorem flatMap_congr' {α β : Type*} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
theorem getD_map_range {α : Type*} (L : ℕ) (F : ℕ → List α) {i : ℕ} (hi : i < L) :
    ((List.range L).map F).getD i [] = F i := by
  simp [List.getD_eq_getElem?_getD, hi]
theorem k2Cert_eqN {p : ℕ} [Fact p.Prime] (n l Lφ B S L h D1 : ℕ) (col : List (List ℕ))
    (seedBits : List (List (List Bool))) (vals : List ℕ) :
    K2.k2Cert p n l Lφ B S L h col seedBits (CORE.unflatK p n L h Lφ B D1 col vals) =
      k2CN p n l Lφ B S L h D1 col seedBits vals := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold K2.k2Cert k2CN CORE.unflatK
  refine flatMap_congr' fun i hi => flatMap_congr' fun c hc => ?_
  rw [getD_map_range _ _ (List.mem_range.1 hi), getD_map_range _ _ (List.mem_range.1 hc)]
  unfold kSample
  rw [← forestDecode_castRegs, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply, castRegs, kRegs, List.map_map, Function.comp_def, kEntry,
    castT_t3Mod hp]
  rfl
theorem forestDecodeN_out (p n l L B : ℕ) (U : List ℕ) (seeds : List (List (List Bool)))
    (regs : List RegsN) :
    (forestDecodeN p n l L B U seeds regs).length ≤ L * U.length ∧
      ∀ e ∈ forestDecodeN p n l L B U seeds regs, e.1 ≤ n ∧ e.2 ≤ n := by
  let x : FD := (p, n, l, L, B, U, seeds, regs)
  obtain ⟨i1, i2, i3⟩ := initSt_inv x
  obtain ⟨-, -, g3, g4⟩ := borStep_inv x (max (mxSt (initSt U).1) n) (le_max_right _ _)
    (List.range L) (initSt U) 0 i1 (le_max_left _ _) i2 i3
  refine ⟨?_, g3⟩
  have : forestDecodeN p n l L B U seeds regs = ((List.range L).foldl (borStep x) (initSt U)).2 := rfl
  rw [this]
  simpa using g4
theorem sum_ite_eq_count (l : List ℕ) (x : ℕ) :
    (l.map fun c => if x = c then 1 else 0).sum = l.count x := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases hc : x = c
    · subst hc; simp; omega
    · have : (c == x) = false := by simpa [beq_iff_eq] using Ne.symm hc
      simp [hc, this]
theorem sum_range_count_le (n h : ℕ) (g : ℕ → ℕ) :
    ((List.range h).map fun c => ((List.range n).filter fun a => g a == c).length).sum ≤ n := by
  suffices ∀ l : List ℕ, ((List.range h).map fun c => (l.filter fun a => g a == c).length).sum ≤ l.length by
    simpa using this (List.range n)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    have e : ∀ c, ((a :: l).filter fun a => g a == c).length =
        (l.filter fun a => g a == c).length + (if g a = c then 1 else 0) := by
      intro c
      by_cases hc : g a = c <;> simp [List.filter_cons, hc]
    simp only [e, List.sum_map_add]
    have h2 : ((List.range h).map fun c => if g a = c then 1 else 0).sum ≤ 1 := by
      rw [sum_ite_eq_count]
      exact List.nodup_iff_count_le_one.1 (List.nodup_range) _
    simp only [List.length_cons]
    omega
theorem sum_sampU_le (n : ℕ) (col : List (List ℕ)) (i h : ℕ) :
    ((List.range h).map fun c => (K2.sampU n col i c).length).sum ≤ n :=
  sum_range_count_le n h (fun a => (col.getD i []).getD a 0)
theorem kRow_out (p n l Lφ B S h D1 : ℕ) (col : List (List ℕ)) (seedBits : List (List (List Bool)))
    (vals : List ℕ) (i : ℕ) :
    ((List.range h).flatMap fun c => kSample p n l Lφ B S D1 col seedBits vals i c).length ≤ Lφ * n ∧
      ∀ e ∈ (List.range h).flatMap (fun c => kSample p n l Lφ B S D1 col seedBits vals i c),
        e.1 ≤ n ∧ e.2 ≤ n := by
  constructor
  · rw [List.length_flatMap]
    calc ((List.range h).map fun c => (kSample p n l Lφ B S D1 col seedBits vals i c).length).sum
        ≤ ((List.range h).map fun c => Lφ * (K2.sampU n col i c).length).sum :=
          List.sum_le_sum fun c _ => (forestDecodeN_out _ _ _ _ _ _ _ _).1
      _ = Lφ * ((List.range h).map fun c => (K2.sampU n col i c).length).sum := by
          rw [List.sum_map_mul_left]
      _ ≤ Lφ * n := Nat.mul_le_mul_left _ (sum_sampU_le n col i h)
  · intro e he
    obtain ⟨c, -, he⟩ := List.mem_flatMap.1 he
    exact (forestDecodeN_out _ _ _ _ _ _ _ _).2 e he
theorem length_sampU_le (n : ℕ) (col : List (List ℕ)) (i c : ℕ) : (K2.sampU n col i c).length ≤ n := by
  unfold K2.sampU
  exact (List.length_filter_le _ _).trans (by simp)
theorem lt_of_mem_sampU {n : ℕ} {col : List (List ℕ)} {i c a : ℕ} (h : a ∈ K2.sampU n col i c) : a < n := by
  unfold K2.sampU at h
  exact List.mem_range.1 (List.mem_of_mem_filter h)
theorem k2CN_out (p n l Lφ B S L h D1 : ℕ) (col : List (List ℕ)) (seedBits : List (List (List Bool)))
    (vals : List ℕ) :
    (k2CN p n l Lφ B S L h D1 col seedBits vals).length ≤ L * (Lφ * n) ∧
      ∀ e ∈ k2CN p n l Lφ B S L h D1 col seedBits vals, e.1 ≤ n ∧ e.2 ≤ n := by
  constructor
  · unfold k2CN
    rw [List.length_flatMap]
    have hi : ∀ i, ((List.range h).flatMap fun c => kSample p n l Lφ B S D1 col seedBits vals i c).length
        ≤ Lφ * n := by
      intro i
      rw [List.length_flatMap]
      calc ((List.range h).map fun c => (kSample p n l Lφ B S D1 col seedBits vals i c).length).sum
          ≤ ((List.range h).map fun c => Lφ * (K2.sampU n col i c).length).sum :=
            List.sum_le_sum fun c _ => (forestDecodeN_out _ _ _ _ _ _ _ _).1
        _ = Lφ * ((List.range h).map fun c => (K2.sampU n col i c).length).sum := by
            rw [List.sum_map_mul_left]
        _ ≤ Lφ * n := Nat.mul_le_mul_left _ (sum_sampU_le n col i h)
    have := List.sum_le_card_nsmul ((List.range L).map fun i =>
      ((List.range h).flatMap fun c => kSample p n l Lφ B S D1 col seedBits vals i c).length) (Lφ * n)
      (fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact hi i)
    simpa using this
  · intro e he
    unfold k2CN at he
    obtain ⟨i, -, he⟩ := List.mem_flatMap.1 he
    obtain ⟨c, -, he⟩ := List.mem_flatMap.1 he
    exact (forestDecodeN_out _ _ _ _ _ _ _ _).2 e he
theorem bridgesRaw_good (n r : ℕ) (C : List (ℕ × ℕ)) :
    (K2.bridgesRaw n r C).length ≤ n ∧ K2.GoodAcc n r (K2.bridgesRaw n r C) := by
  rw [K2.bridgesRaw_eq]
  have := HypRecov.IMPL.foldl_take_inv (fun acc : List (List ℕ) => acc.length ≤ n ∧ K2.GoodAcc n r acc)
    (K2.outerStep (n, r, C, HypRecov.K2.starL n C)) (List.range n) []
    ⟨by simp, by simp [K2.GoodAcc]⟩ (fun acc u hu hacc => ?_) n
  · simpa using this
  obtain ⟨A, e1, e2, e3⟩ := K2.inner_shape (n, r, C, HypRecov.K2.starL n C) u
    (List.range n) acc (fun v hv => List.mem_range.1 hv)
  have hR : K2.Rof (n, r, C, HypRecov.K2.starL n C) = r := by simp [K2.Rof]
  rw [hR] at e3
  unfold K2.outerStep
  rw [e1]
  refine ⟨?_, ?_⟩
  · rcases e2 with rfl | e2
    · simpa using hacc.1
    · exact e2
  · intro U hU
    rcases List.mem_append.1 hU with hU | hU
    · exact e3 U hU
    · exact hacc.2 U hU
theorem bridges_good (n r : ℕ) (C : List (ℕ × ℕ)) :
    (K2.bridges n r C).length ≤ n ∧ ∀ e ∈ K2.bridges n r C, e.length ≤ r ∧ ∀ v ∈ e, v < n := by
  obtain ⟨h1, h2⟩ := bridgesRaw_good n r C
  have hp := List.perm_insertionSort (· ≤ ·) (K2.bridgesRaw n r C)
  unfold K2.bridges
  refine ⟨by rw [hp.length_eq]; exact h1, fun e he => h2 e (hp.mem_iff.1 he)⟩
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM
theorem nest_bd1 (D E : ℕ) : D * (2 * E + 1) ≤ 2 * ((D + 1) * (E + 1)) := by nlinarith
theorem nest_bd2 (B P : ℕ) (hP : 1 ≤ P) : B * (2 * (2 * P) + 1) ≤ 5 * ((B + 1) * P) := by nlinarith
theorem nest_bd3 (L Q : ℕ) (hQ : 1 ≤ Q) : L * (2 * (5 * Q) + 1) ≤ 11 * ((L + 1) * Q) := by nlinarith
def rgS (m : ℕ) : ℕ := (m + 1) * (Nat.size m + 1)
def ΦN (L B D E : ℕ) : ℕ := rgS L + rgS B + rgS D + 11 * ((L + 1) * ((B + 1) * ((D + 1) * (E + 1))))
section N
variable {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool}
theorem nest3W {L B D E : Y → ℕ} {f : Y → ℕ → ℕ → ℕ → T3}
    (hL : PL sz L encY tNat) (hB : PL sz B encY tNat) (hD : PL sz D encY tNat)
    (hf : PL (fun r : ((Y × ℕ) × ℕ) × ℕ => sz r.1.1.1) (fun r => f r.1.1.1 r.1.1.2 r.1.2 r.2)
      (encPair (encPair (encPair encY tNat) tNat) tNat) encT3)
    (hE : ∀ y φ ρ j, (encT3 (f y φ ρ j)).length ≤ E y)
    (hb : ∀ y, ΦN (L y) (B y) (D y) (E y) ≤ sz y) :
    PL sz (fun y => (List.range (L y)).map fun φ => (List.range (B y)).map fun ρ =>
      (List.range (D y)).map fun j => f y φ ρ j) encY encRegs := by
  have hD2 : PL (fun r : (Y × ℕ) × ℕ => sz r.1.1) (fun r : (Y × ℕ) × ℕ => List.range (D r.1.1))
      (encPair (encPair encY tNat) tNat) (encList tNat) :=
    rangeW (hD.comp_le (PL.fst' (PL.fst' PL.id)) fun _ => le_rfl)
      fun r => by have := hb r.1.1; unfold ΦN rgS at this; omega
  have hj : PL (fun r : (Y × ℕ) × ℕ => sz r.1.1) (fun r : (Y × ℕ) × ℕ =>
      (List.range (D r.1.1)).map fun j => f r.1.1 r.1.2 r.2 j)
      (encPair (encPair encY tNat) tNat) (encList encT3) := by
    refine PL.mapW (f := fun r j => f r.1.1 r.1.2 r.2 j) hD2 hf ⟨1, fun r => ?_⟩
    have h1 := FLOW.length_encList_le_unif encT3 ((List.range (D r.1.1)).map fun j => f r.1.1 r.1.2 r.2 j)
      (E r.1.1) (fun t ht => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht; exact hE _ _ _ _)
    simp only [List.length_map, List.length_range] at h1
    have h2 := nest_bd1 (D r.1.1) (E r.1.1)
    have h3 := hb r.1.1
    have h4 : (D r.1.1 + 1) * (E r.1.1 + 1) ≤ (L r.1.1 + 1) * ((B r.1.1 + 1) * ((D r.1.1 + 1) * (E r.1.1 + 1))) :=
      Nat.le_mul_of_pos_left _ (by positivity) |>.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity)))
    unfold ΦN at h3
    try dsimp only
    omega
  have hB1 : PL (fun r : Y × ℕ => sz r.1) (fun r : Y × ℕ => List.range (B r.1))
      (encPair encY tNat) (encList tNat) :=
    rangeW (hB.comp_le (PL.fst' PL.id) fun _ => le_rfl)
      fun r => by have := hb r.1; unfold ΦN rgS at this; omega
  have hρ : PL (fun r : Y × ℕ => sz r.1) (fun r : Y × ℕ => (List.range (B r.1)).map fun ρ =>
      (List.range (D r.1)).map fun j => f r.1 r.2 ρ j) (encPair encY tNat) (encList (encList encT3)) := by
    refine PL.mapW (f := fun r ρ => (List.range (D r.1)).map fun j => f r.1 r.2 ρ j) hB1 hj ⟨1, fun r => ?_⟩
    have hP : 1 ≤ (D r.1 + 1) * (E r.1 + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h1 := FLOW.length_encList_le_unif (encList encT3) ((List.range (B r.1)).map fun ρ =>
      (List.range (D r.1)).map fun j => f r.1 r.2 ρ j) (2 * ((D r.1 + 1) * (E r.1 + 1))) (fun t ht => by
        obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 ht
        have h1 := FLOW.length_encList_le_unif encT3 ((List.range (D r.1)).map fun j => f r.1 r.2 ρ j)
          (E r.1) (fun t ht => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht; exact hE _ _ _ _)
        simp only [List.length_map, List.length_range] at h1
        exact h1.trans (nest_bd1 _ _))
    simp only [List.length_map, List.length_range] at h1
    have h2 := nest_bd2 (B r.1) _ hP
    have h3 := hb r.1
    have h4 : (B r.1 + 1) * ((D r.1 + 1) * (E r.1 + 1)) ≤
        (L r.1 + 1) * ((B r.1 + 1) * ((D r.1 + 1) * (E r.1 + 1))) := Nat.le_mul_of_pos_left _ (by positivity)
    unfold ΦN at h3
    try dsimp only
    omega
  have hP : ∀ y, 1 ≤ (B y + 1) * ((D y + 1) * (E y + 1)) := fun y =>
    Nat.one_le_iff_ne_zero.2 (by positivity)
  refine PL.mapW (f := fun y φ => (List.range (B y)).map fun ρ => (List.range (D y)).map fun j => f y φ ρ j)
    (rangeW hL fun y => by have := hb y; unfold ΦN rgS at this; omega) hρ ⟨1, fun y => ?_⟩
  have h1 := FLOW.length_encList_le_unif (encList (encList encT3)) ((List.range (L y)).map fun φ =>
    (List.range (B y)).map fun ρ => (List.range (D y)).map fun j => f y φ ρ j)
    (5 * ((B y + 1) * ((D y + 1) * (E y + 1)))) (fun t ht => by
      obtain ⟨φ, -, rfl⟩ := List.mem_map.1 ht
      have h1 := FLOW.length_encList_le_unif (encList encT3) ((List.range (B y)).map fun ρ =>
        (List.range (D y)).map fun j => f y φ ρ j) (2 * ((D y + 1) * (E y + 1))) (fun t ht => by
          obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 ht
          have h1 := FLOW.length_encList_le_unif encT3 ((List.range (D y)).map fun j => f y φ ρ j)
            (E y) (fun t ht => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht; exact hE _ _ _ _)
          simp only [List.length_map, List.length_range] at h1
          exact h1.trans (nest_bd1 _ _))
      simp only [List.length_map, List.length_range] at h1
      have := nest_bd2 (B y) ((D y + 1) * (E y + 1)) (Nat.one_le_iff_ne_zero.2 (by positivity))
      have e : (B y + 1) * ((D y + 1) * (E y + 1)) = (B y + 1) * ((D y + 1) * (E y + 1)) := rfl
      omega)
  simp only [List.length_map, List.length_range] at h1
  have h2 := nest_bd3 (L y) _ (hP y)
  have h3 := hb y
  unfold ΦN at h3
  omega
end N
abbrev RI := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ × List ℕ
abbrev encRI : RI ↪ List Bool :=
  encPair tNat (encPair tNat (encPair tNat (encPair tNat (encPair tNat (encPair (encList tNat)
    (encPair tNat (encList tNat)))))))
def EK (p : ℕ) : ℕ := 5 * Nat.size p + 2
def ΦR (x : RI) : ℕ :=
  ΦN x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 (EK x.1) +
    x.2.2.2.2.2.2.2.length * (2 * ΦN x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 (EK x.1) + 1)
theorem length_kEntry_le (p n Lφ B D1 : ℕ) (vals : List ℕ) (i a φ ρ j : ℕ) :
    (encT3 (kEntry p n Lφ B D1 vals i a φ ρ j)).length ≤ EK p := by
  obtain ⟨h1, h2, h3⟩ := t3Mod_le p (triN vals (CORE.fIdx Lφ B D1 (i * n + a) φ ρ j 0))
  have := length_encT3_le h1 h2 h3
  have e : (Turing.MultiTapeTM.encNat p).length = p.size := by
    rw [Turing.MultiTapeTM.encNat_apply, bits_length_eq_size]
  unfold EK kEntry
  rw [e] at this
  exact this
theorem regs_le_ΦN (L B D E : ℕ) :
    (11 * ((L + 1) * ((B + 1) * ((D + 1) * (E + 1))))) ≤ ΦN L B D E := by unfold ΦN; omega
theorem length_kRegs_le (p n Lφ B D1 : ℕ) (vals : List ℕ) (i a : ℕ) :
    (encRegs (kRegs p n Lφ B D1 vals i a)).length ≤ ΦN Lφ B D1 (EK p) := by
  change (encList (encList (encList encT3)) (kRegs p n Lφ B D1 vals i a)).length ≤ _
  have hP : 1 ≤ (B + 1) * ((D1 + 1) * (EK p + 1)) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h1 := FLOW.length_encList_le_unif (encList (encList encT3)) (kRegs p n Lφ B D1 vals i a)
    (5 * ((B + 1) * ((D1 + 1) * (EK p + 1)))) (fun t ht => by
      obtain ⟨φ, -, rfl⟩ := List.mem_map.1 ht
      have h1 := FLOW.length_encList_le_unif (encList encT3) ((List.range B).map fun ρ =>
        (List.range D1).map fun j => kEntry p n Lφ B D1 vals i a φ ρ j) (2 * ((D1 + 1) * (EK p + 1)))
        (fun t ht => by
          obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 ht
          have h1 := FLOW.length_encList_le_unif encT3 ((List.range D1).map fun j =>
            kEntry p n Lφ B D1 vals i a φ ρ j) (EK p)
            (fun t ht => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 ht; exact length_kEntry_le ..)
          simp only [List.length_map, List.length_range] at h1
          exact h1.trans (nest_bd1 _ _))
      simp only [List.length_map, List.length_range] at h1
      have := nest_bd2 B ((D1 + 1) * (EK p + 1)) (Nat.one_le_iff_ne_zero.2 (by positivity))
      omega)
  unfold kRegs at h1 ⊢
  simp only [List.length_map, List.length_range] at h1
  have h2 := nest_bd3 Lφ _ hP
  have h3 := regs_le_ΦN Lφ B D1 (EK p)
  omega
theorem regsK_pl : PL ΦR (fun x : RI => x.2.2.2.2.2.2.2.map
    (kRegs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1)) encRI (encList encRegs) := by
  have hx : PL (fun q : RI × ℕ => ΦR q.1) (fun q : RI × ℕ => q.1) (encPair encRI tNat) encRI := PL.fst' PL.id
  have hLφ : PL (fun q : RI × ℕ => ΦR q.1) (fun q : RI × ℕ => q.1.2.2.1) (encPair encRI tNat) tNat := PL.fst' (PL.snd' (PL.snd' hx))
  have hB : PL (fun q : RI × ℕ => ΦR q.1) (fun q : RI × ℕ => q.1.2.2.2.1) (encPair encRI tNat) tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' hx)))
  have hD : PL (fun q : RI × ℕ => ΦR q.1) (fun q : RI × ℕ => q.1.2.2.2.2.1) (encPair encRI tNat) tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hx))))
  let s4 : (((RI × ℕ) × ℕ) × ℕ) × ℕ → ℕ := fun r => ΦR r.1.1.1.1
  have hx4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) encRI :=
    PL.fst' (PL.fst' (PL.fst' (PL.fst' PL.id)))
  have hp4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.1)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) tNat := PL.fst' hx4
  have hn4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2.1)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) tNat := PL.fst' (PL.snd' hx4)
  have hL4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2.2.1)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) tNat := PL.fst' (PL.snd' (PL.snd' hx4))
  have hB4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2.2.2.1)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' hx4)))
  have hD4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2.2.2.2.1)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hx4))))
  have hv4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2.2.2.2.2.1)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) (encList tNat) :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hx4)))))
  have hi4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2.2.2.2.2.2.1)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) tNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' hx4))))))
  have ha4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.2)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) tNat :=
    PL.snd' (PL.fst' (PL.fst' (PL.fst' PL.id)))
  have hφ4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.2)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) tNat :=
    PL.snd' (PL.fst' (PL.fst' PL.id))
  have hρ4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.1.2)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) tNat :=
    PL.snd' (PL.fst' PL.id)
  have hj4 : PL s4 (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => r.2)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) tNat := PL.snd' PL.id
  have hidx := PL.natAdd' (PL.natMul' (PL.natAdd' (PL.natMul' (PL.natAdd' (PL.natMul' (PL.natAdd'
    (PL.natMul' (PL.natAdd' (PL.natMul' hi4 hn4) ha4) hL4) hφ4) hB4) hρ4) hD4) hj4) (PL.const (encOut := tNat) 3))
    (PL.const (encOut := tNat) 0)
  have hg0 := PL.ls₂ (K2.getD_ls (enc := tNat) 0) hv4 hidx
  have hg1 := PL.ls₂ (K2.getD_ls (enc := tNat) 0) hv4 (PL.natAdd' hidx (PL.const (encOut := tNat) 1))
  have hg2 := PL.ls₂ (K2.getD_ls (enc := tNat) 0) hv4 (PL.natAdd' hidx (PL.const (encOut := tNat) 2))
  have hm0 := PL.ls₂ ls_pmMod hp4 hg0
  have hm1 := PL.ls₂ ls_pmMod hp4 hg1
  have hm2 := PL.ls₂ ls_pmMod hp4 hg2
  have hent := hm0.prod (hm1.prod hm2)
  have hE : PL (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => ΦR r.1.1.1.1)
      (fun r : (((RI × ℕ) × ℕ) × ℕ) × ℕ => kEntry r.1.1.1.1.1 r.1.1.1.1.2.1 r.1.1.1.1.2.2.1 r.1.1.1.1.2.2.2.1
        r.1.1.1.1.2.2.2.2.1 r.1.1.1.1.2.2.2.2.2.1 r.1.1.1.1.2.2.2.2.2.2.1 r.1.1.1.2 r.1.1.2 r.1.2 r.2)
      (encPair (encPair (encPair (encPair encRI tNat) tNat) tNat) tNat) encT3 :=
    hent.congr fun r => by simp only [kEntry, t3Mod, triN, CORE.fIdx, Nat.add_zero]
  have hN := nest3W (Y := RI × ℕ) (sz := fun q : RI × ℕ => ΦR q.1) (E := fun q => EK q.1.1)
    (f := fun q φ ρ j => kEntry q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.1.2.2.2.2.2.1
      q.1.2.2.2.2.2.2.1 q.2 φ ρ j) hLφ hB hD hE
    (fun q φ ρ j => length_kEntry_le ..)
    (fun q => by unfold ΦR; omega)
  have hU : PL ΦR (fun x : RI => x.2.2.2.2.2.2.2) encRI (encList tNat) :=
    PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))))
  have hf : PL (fun q : RI × ℕ => ΦR q.1) (fun q : RI × ℕ => kRegs q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1
      q.1.2.2.2.2.1 q.1.2.2.2.2.2.1 q.1.2.2.2.2.2.2.1 q.2) (encPair encRI tNat) encRegs := by
    refine hN.congr fun q => ?_
    simp only [kRegs]
  have hout : ∃ c, ∀ x : RI, (encList encRegs (x.2.2.2.2.2.2.2.map
      (kRegs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1))).length ≤
      c * (ΦR x + (encRI x).length + 1) := ⟨1, fun x => by
    have h1 := FLOW.length_encList_le_unif encRegs (x.2.2.2.2.2.2.2.map
      (kRegs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1))
      (ΦN x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 (EK x.1)) (fun t ht => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht; exact length_kRegs_le ..)
    rw [List.length_map] at h1
    unfold ΦR
    omega⟩
  have h := ALG.PL.mapW (Y := RI) (A := ℕ) (B := RegsN) (sz := ΦR) (encY := encRI) (encA := tNat)
    (list := fun x : RI => x.2.2.2.2.2.2.2)
    (f := fun x a => kRegs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
    x.2.2.2.2.2.2.1 a) (encB := encRegs) hU hf hout
  exact h
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open HypRecov.IMPL HypRecov.GF HypRecov.AGM HypRecov.CORE
def P4 (n r : ℕ) : ℕ := 4 * K2.k2P n r
def bPr (n r _k : ℕ) : ℕ := Bpr (K2.k2P n r)
def bCol (n r _k : ℕ) : ℕ := Bcol n r
def bCut (n r _k : ℕ) : ℕ := Bcut (agmL n) (K2.k2B n r) (K2.k2S n (K2.k2P n r))
def bRg (n r _k : ℕ) : ℕ := rgS (K2.k2L n r) + rgS (K2.k2h r) + rgS n
def bN (n r _k : ℕ) : ℕ := ΦN (agmL n) (K2.k2B n r) (finD1 n) (EK (P4 n r))
def bR (n r k : ℕ) : ℕ := bN n r k + n * (2 * bN n r k + 1)
def bFD (n r _k : ℕ) : ℕ :=
  wG (agmLevel n) + rgS (agmL n) + rgS (K2.k2B n r) +
    (d (agmLevel n) + 2) * (Nat.size (d (agmLevel n) + 1) + Nat.size (P4 n r) + 2) +
    (n + 1) * (4 * Nat.size n + 3) + agmL n * n * (6 * Nat.size n + 3)
def mK (n r : ℕ) : ℕ := K2.k2L n r * (agmL n * n)
def bOut (n r _k : ℕ) : ℕ := mK n r * (6 * Nat.size n + 3)
def bBr (n r _k : ℕ) : ℕ := (n * (4 * r + 8) + 2 * mK n r + r + 4) * (Nat.size (5 * n + r + 2) + 1)
def BK (n r k : ℕ) : ℕ :=
  bPr n r k + bCol n r k + bCut n r k + bRg n r k + bR n r k + bFD n r k + bOut n r k + bBr n r k
theorem P4_Pp : Pp (fun n r _ => P4 n r) := ((Pp.const 4).mul k2P_Pp).mono fun _ _ _ => le_rfl
theorem rgS_Lg {f : ℕ → ℕ → ℕ → ℕ} (h : Lg f) : Lg (fun n r k => rgS (f n r k)) :=
  (Lg.rng h).mono fun _ _ _ => le_rfl
theorem rgS_Pl {f : ℕ → ℕ → ℕ → ℕ} (h : Pl f) : Pl (fun n r k => rgS (f n r k)) :=
  (Pl.rng h).mono fun _ _ _ => le_rfl
theorem bN_Lg : Lg bN := by
  have hE : Lg (fun n r _ => EK (P4 n r)) :=
    (((Lg.const 5).mul P4_Pp.size).add (Lg.const 2)).mono fun _ _ _ => le_rfl
  have hD : Lg (fun n _ _ => finD1 n) := finD1_Lg
  refine ((((rgS_Lg agmL_Lg).add (rgS_Lg k2B_Lg)).add (rgS_Lg hD)).add
    ((Lg.const 11).mul ((agmL_Lg.add (Lg.const 1)).mul ((k2B_Lg.add (Lg.const 1)).mul
      ((hD.add (Lg.const 1)).mul (hE.add (Lg.const 1))))))).mono fun _ _ _ => ?_
  unfold bN ΦN; exact le_rfl
theorem bR_Pl : Pl bR :=
  ((Pl.of_Lg bN_Lg).add (Pl.n.mul_Lg (((Lg.const 2).mul bN_Lg).add (Lg.const 1)))).mono
    fun _ _ _ => le_rfl
theorem bFD_Pl : Pl bFD := by
  have h1 : Lg (fun n _ _ => Nat.size (d (agmLevel n) + 1)) := (d_Lg.add (Lg.const 1)).toPp.size
  have h2 : Pl (fun n _ _ => (n + 1) * (4 * Nat.size n + 3)) :=
    (Pl.n.add (Pl.const 1)).mul_Lg (((Lg.const 4).mul Pp.n.size).add (Lg.const 3))
  have h3 : Pl (fun n _ _ => agmL n * n * (6 * Nat.size n + 3)) :=
    (agmL_Lg.mul_Pl Pl.n).mul_Lg (((Lg.const 6).mul Pp.n.size).add (Lg.const 3))
  refine (((((Pl.of_Lg wG_Lg).add (Pl.of_Lg (rgS_Lg agmL_Lg))).add (Pl.of_Lg (rgS_Lg k2B_Lg))).add
    (Pl.of_Lg ((d_Lg.add (Lg.const 2)).mul ((h1.add P4_Pp.size).add (Lg.const 2))))).add h2 |>.add h3).mono
    fun _ _ _ => ?_
  unfold bFD; exact le_rfl
theorem mK_Pl : Pl (fun n r _ => mK n r) :=
  (k2Ln_Pl.mul_Lg agmL_Lg).mono fun n r _ => by unfold mK; apply le_of_eq; ring
theorem nr_Pl : Pl (fun n r _ => n * r) :=
  Pl.unit.mono fun n r k => by
    unfold Mn
    have h1 : n * r ≤ (n + 1) * (r + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (n + 1) * (r + 1) ≤ (n + 1) * (r + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
theorem bBr_Pl : Pl bBr := by
  have hs : Lg (fun n r _ => Nat.size (5 * n + r + 2) + 1) :=
    (((((Pp.const 5).mul Pp.n).add Pp.r).add (Pp.const 2)).size.add (Lg.const 1)).mono
      fun _ _ _ => le_rfl
  have hA : Pl (fun n r _ => n * (4 * r + 8) + 2 * mK n r + r + 4) :=
    ((((((nr_Pl.mul_Lg (Lg.const 4)).add (Pl.n.mul_Lg (Lg.const 8))).add ((Pl.const 2).mul_Lg (Lg.const 1) |>.add
      ((Lg.const 2).mul_Pl mK_Pl))).add Pl.r).add (Pl.const 4))).mono fun n r _ => by
        simp only [pow_one, one_mul, mul_one]
        have e : n * (4 * r + 8) = n * r * 4 + n * 8 := by ring
        omega
  exact (hA.mul_Lg hs).mono fun _ _ _ => le_rfl
theorem BK_Pl : Pl BK := by
  have h1 : Pl bPr := Pl.of_Lg ((Bpr_Lg k2P_Pp).mono fun _ _ _ => le_rfl)
  have h2 : Pl bCol := Bcol_Pl.mono fun _ _ _ => le_rfl
  have h3 : Pl bCut := Pl.of_Lg ((Bcut_Lg agmL_Lg k2B_Lg (k2S_Lg k2P_Pp)).mono fun _ _ _ => le_rfl)
  have h4 : Pl bRg := (((rgS_Pl k2L_Pl).add (rgS_Pl k2h_Pl)).add (rgS_Pl Pl.n)).mono fun _ _ _ => le_rfl
  have h7 : Pl bOut := (mK_Pl.mul_Lg (((Lg.const 6).mul Pp.n.size).add (Lg.const 3))).mono
    fun _ _ _ => le_rfl
  exact ((((((h1.add h2).add h3).add h4).add bR_Pl).add bFD_Pl).add h7 |>.add bBr_Pl).mono
    fun _ _ _ => le_rfl
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM HypRecov.IMPL.TOPC HypRecov.AGM
abbrev D1T := DI × ℕ
abbrev D2T := (DI × ℕ) × ℕ
abbrev enc1 : D1T ↪ List Bool := encPair encDI tNat
abbrev enc2 : D2T ↪ List Bool := encPair (encPair encDI tNat) tNat
def sD (S : ℕ → ℕ → ℕ → ℕ) (y : DI) : ℕ := S y.1 y.2.1 y.2.2.1
def sM (S : ℕ → ℕ → ℕ → ℕ) (m : ℕ × ℕ × ℕ × List Bool) : ℕ := S m.1 m.2.1 m.2.2.1
def pKf (y : DI) : ℕ := CORE.primeL (K2.k2P y.1 y.2.1) (CORE.cb2 y.1 y.2.1 y.2.2.2.1)
def colf (y : DI) : List (List ℕ) := CORE.colL y.1 y.2.1 (CORE.cb1 y.1 y.2.1 y.2.2.2.1)
def vKf (y : DI) : List ℕ := y.2.2.2.2.take (CORE.nRK y.1 y.2.1)
def seedf (y : DI) : List (List (List Bool)) := CORE.seedL y.1 y.2.1 (CORE.cb3 y.1 y.2.1 y.2.2.2.1)
def Uf (z : D2T) : List ℕ := K2.sampU z.1.1.1 (colf z.1.1) z.1.2 z.2
def sdf (z : D2T) : List (List (List Bool)) :=
  K2.sampSeeds (agmL z.1.1.1) (K2.k2B z.1.1.1 z.1.1.2.1) (K2.k2S z.1.1.1 (K2.k2P z.1.1.1 z.1.1.2.1))
    (seedf z.1.1) z.1.2 z.2
def rgf (z : D2T) : List RegsN :=
  (Uf z).map (kRegs (pKf z.1.1) z.1.1.1 (agmL z.1.1.1) (K2.k2B z.1.1.1 z.1.1.2.1) (CORE.finD1 z.1.1.1)
    (vKf z.1.1) z.1.2)
def kSf (z : D2T) : List (ℕ × ℕ) :=
  forestDecodeN (pKf z.1.1) z.1.1.1 (agmLevel z.1.1.1) (agmL z.1.1.1) (K2.k2B z.1.1.1 z.1.1.2.1) (Uf z)
    (sdf z) (rgf z)
def kRowf (q : D1T) : List (ℕ × ℕ) := (List.range (K2.k2h q.1.2.1)).flatMap fun c => kSf (q, c)
def kCNf (y : DI) : List (ℕ × ℕ) := (List.range (K2.k2L y.1 y.2.1)).flatMap fun i => kRowf (y, i)
theorem kCNf_eq (y : DI) : kCNf y = k2CN (pKf y) y.1 (agmLevel y.1) (agmL y.1) (K2.k2B y.1 y.2.1)
    (K2.k2S y.1 (K2.k2P y.1 y.2.1)) (K2.k2L y.1 y.2.1) (K2.k2h y.2.1) (CORE.finD1 y.1) (colf y) (seedf y)
    (vKf y) := rfl
theorem k2DL_eq (y : DI) : k2DL y.1 y.2.1 y.2.2.2.1 y.2.2.2.2 = K2.bridges y.1 y.2.1 (kCNf y) := by
  have : Fact (CORE.primeL (K2.k2P y.1 y.2.1) (CORE.cb2 y.1 y.2.1 y.2.2.2.1)).Prime :=
    ⟨by rw [CORE.primeL]; exact PR.pickPrime_prime _ _ _ _⟩
  unfold k2DL
  rw [kCNf_eq, k2Cert_eqN]
  rfl
theorem lenN (x : ℕ) : (tNat x).length = Nat.size x := by
  rw [Turing.MultiTapeTM.encNat_apply, bits_length_eq_size]
theorem ΦN_mono_E {L B D E E' : ℕ} (h : E ≤ E') : ΦN L B D E ≤ ΦN L B D E' := by
  unfold ΦN
  have : (L + 1) * ((B + 1) * ((D + 1) * (E + 1))) ≤ (L + 1) * ((B + 1) * ((D + 1) * (E' + 1))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  omega
theorem primeL_lt' (P : ℕ) (ρ : List Bool) (hP : 1 ≤ P) : CORE.primeL P ρ < 4 * P := by
  rw [CORE.primeL]; exact (PR.pickPrime_mem _ _ _ hP _).2
theorem pKf_lt (y : DI) : pKf y < P4 y.1 y.2.1 := by
  unfold pKf P4
  exact primeL_lt' _ _ (by unfold K2.k2P FIN.finP; exact Nat.one_le_two_pow)
theorem size_pKf_le (y : DI) : Nat.size (pKf y) ≤ Nat.size (P4 y.1 y.2.1) := size_mono (pKf_lt y).le
section Cert
variable (S : ℕ → ℕ → ℕ → ℕ) (hΨ : ∀ n r k, Ψ n r k ≤ S n r k) (hB : ∀ n r k, BK n r k ≤ S n r k)
include hΨ hB
omit hΨ in
theorem hB' (n r k : ℕ) : bPr n r k ≤ S n r k ∧ bCol n r k ≤ S n r k ∧ bCut n r k ≤ S n r k ∧
    bRg n r k ≤ S n r k ∧ bR n r k ≤ S n r k ∧ bFD n r k ≤ S n r k ∧ bOut n r k ≤ S n r k ∧
    bBr n r k ≤ S n r k := by
  have := hB n r k; unfold BK at this; omega
theorem pK_pl : PL (sD S) pKf encDI tNat := by
  have hΨM : ∀ y : ℕ × ℕ × ℕ × List Bool, Ψ y.1 y.2.1 y.2.2.1 ≤ sM S y := fun y => hΨ _ _ _
  have h := primeLW (sz := sM S) hΨM k2P_Pp (fun n r _ => by unfold K2.k2P FIN.finP; positivity)
    (k2P_w hnR hrR hkR hΨM) (cb2W hΨM) (fun y => (hB' S hB y.1 y.2.1 y.2.2.1).1)
  have hg : PL (sD S) (fun y : DI => ((y.1, y.2.1, y.2.2.1, y.2.2.2.1) : ℕ × ℕ × ℕ × List Bool)) encDI
      encMI := (PL.fst' PL.id).prod ((PL.fst' (PL.snd' PL.id)).prod ((PL.fst' (PL.snd' (PL.snd' PL.id))).prod
        (PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id))))))
  have h2 := PL.comp_le h hg (fun _ => le_rfl)
  refine h2.congr fun y => ?_
  unfold pKf
  rfl
theorem col_pl : PL (sD S) colf encDI (encList (encList tNat)) := by
  have hΨM : ∀ y : ℕ × ℕ × ℕ × List Bool, Ψ y.1 y.2.1 y.2.2.1 ≤ sM S y := fun y => hΨ _ _ _
  have hb := fun y : ℕ × ℕ × ℕ × List Bool => (hB' S hB y.1 y.2.1 y.2.2.1).2.1
  have h := colW (sz := sM S) (k2L_w hnR hrR hkR hΨM) hnR (k2c_w hnR hrR hkR hΨM) (cb1W hΨM)
    (fun y => by have := hb y; unfold bCol Bcol at this; exact le_trans (by omega) this)
    (fun y => by have := hb y; unfold bCol Bcol at this; exact le_trans (by omega) this)
    (fun y => by have := hb y; unfold bCol Bcol at this; exact le_trans (by omega) this)
  have hg : PL (sD S) (fun y : DI => ((y.1, y.2.1, y.2.2.1, y.2.2.2.1) : ℕ × ℕ × ℕ × List Bool)) encDI
      encMI := (PL.fst' PL.id).prod ((PL.fst' (PL.snd' PL.id)).prod ((PL.fst' (PL.snd' (PL.snd' PL.id))).prod
        (PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id))))))
  have h2 := PL.comp_le h hg (fun _ => le_rfl)
  refine h2.congr fun y => ?_
  unfold colf CORE.colL
  rfl
theorem cb3_pl : PL (sD S) (fun y : DI => CORE.cb3 y.1 y.2.1 y.2.2.2.1) encDI tBits := by
  have hΨM : ∀ y : ℕ × ℕ × ℕ × List Bool, Ψ y.1 y.2.1 y.2.2.1 ≤ sM S y := fun y => hΨ _ _ _
  have h := cb3W (sz := sM S) hΨM
  have hg : PL (sD S) (fun y : DI => ((y.1, y.2.1, y.2.2.1, y.2.2.2.1) : ℕ × ℕ × ℕ × List Bool)) encDI
      encMI := (PL.fst' PL.id).prod ((PL.fst' (PL.snd' PL.id)).prod ((PL.fst' (PL.snd' (PL.snd' PL.id))).prod
        (PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id))))))
  have h2 := PL.comp_le h hg (fun _ => le_rfl)
  exact h2.congr fun y => rfl
omit hB in
theorem vK_pl : PL (sD S) vKf encDI (encList tNat) := by
  have hΨD : ∀ y : DI, Ψ y.1 y.2.1 y.2.2.1 ≤ sD S y := fun y => hΨ _ _ _
  have hn : PL (sD S) (fun y : DI => y.1) encDI tNat := PL.fst' PL.id
  have hr : PL (sD S) (fun y : DI => y.2.1) encDI tNat := PL.fst' (PL.snd' PL.id)
  have hk : PL (sD S) (fun y : DI => y.2.2.1) encDI tNat := PL.fst' (PL.snd' (PL.snd' PL.id))
  have hv : PL (sD S) (fun y : DI => y.2.2.2.2) encDI (encList tNat) := PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id)))
  have h2 := PL.ls₂ (f := fun p : List ℕ × ℕ => p.1.take p.2) (enc₁ := encList tNat) (enc₂ := tNat)
    (encOut := encList tNat) lsTakeN hv (nRK_w hn hr hk hΨD)
  refine h2.congr fun y => ?_
  unfold vKf
  rfl
end Cert
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM HypRecov.IMPL.TOPC HypRecov.AGM
def s2 (S : ℕ → ℕ → ℕ → ℕ) (z : D2T) : ℕ := sD S z.1.1
theorem mxSt_initSt_le {U : List ℕ} {n : ℕ} (h : ∀ u ∈ U, u < n) : mxSt (initSt U).1 ≤ n := by
  rw [mxSt_le_iff]
  intro q hq
  simp only [initSt, List.mem_map] at hq
  obtain ⟨u, hu, rfl⟩ := hq
  have := h u hu
  exact ⟨by omega, by omega⟩
section Cert
variable (S : ℕ → ℕ → ℕ → ℕ) (hΨ : ∀ n r k, Ψ n r k ≤ S n r k) (hB : ∀ n r k, BK n r k ≤ S n r k)
include hΨ hB
theorem hy2 : PL (s2 S) (fun z : D2T => z.1.1) enc2 encDI := PL.fst' (PL.fst' PL.id)
theorem pull2 {β : Type} {e : β ↪ List Bool} {f : DI → β} (h : PL (sD S) f encDI e) :
    PL (s2 S) (fun z : D2T => f z.1.1) enc2 e :=
  PL.comp_le (sz' := sD S) h (hy2 S hΨ hB) (fun _ => le_rfl)
theorem U_pl : PL (s2 S) Uf enc2 (encList tNat) := by
  have hn : PL (s2 S) (fun z : D2T => z.1.1.1) enc2 tNat := PL.fst' (hy2 S hΨ hB)
  have hi : PL (s2 S) (fun z : D2T => z.1.2) enc2 tNat := PL.snd' (PL.fst' PL.id)
  have hc : PL (s2 S) (fun z : D2T => z.2) enc2 tNat := PL.snd' PL.id
  have hcol := pull2 S hΨ hB (col_pl S hΨ hB)
  have hg : PL (s2 S) (fun z : D2T => ((z.1.1.1, colf z.1.1, z.1.2, z.2) : ℕ × List (List ℕ) × ℕ × ℕ)) enc2
      HypRecov.IMPL.K2.encSU := hn.prod (hcol.prod (hi.prod hc))
  have h := PL.comp_le (sz' := fun x : ℕ × List (List ℕ) × ℕ × ℕ => HypRecov.IMPL.K2.Φrg x.1)
    (show PL _ _ _ _ from HypRecov.IMPL.K2.sampU_cs) hg (fun z => by
      have := (hB' S hB z.1.1.1 z.1.1.2.1 z.1.1.2.2.1).2.2.2.1
      unfold bRg rgS at this
      show (z.1.1.1 + 1) * (z.1.1.1.bits.length + 1) ≤ S z.1.1.1 z.1.1.2.1 z.1.1.2.2.1
      rw [bits_length_eq_size]; omega)
  refine h.congr fun z => ?_
  unfold Uf
  rfl
theorem sd_pl : PL (s2 S) sdf enc2 encSeeds := by
  have hΨ2 : ∀ z : D2T, Ψ z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 ≤ s2 S z := fun z => hΨ _ _ _
  have hn : PL (s2 S) (fun z : D2T => z.1.1.1) enc2 tNat := PL.fst' (hy2 S hΨ hB)
  have hr : PL (s2 S) (fun z : D2T => z.1.1.2.1) enc2 tNat := PL.fst' (PL.snd' (hy2 S hΨ hB))
  have hk : PL (s2 S) (fun z : D2T => z.1.1.2.2.1) enc2 tNat := PL.fst' (PL.snd' (PL.snd' (hy2 S hΨ hB)))
  have hi : PL (s2 S) (fun z : D2T => z.1.2) enc2 tNat := PL.snd' (PL.fst' PL.id)
  have hc : PL (s2 S) (fun z : D2T => z.2) enc2 tNat := PL.snd' PL.id
  have h3 := pull2 S hΨ hB (cb3_pl S hΨ hB)
  have hP := k2P_w hn hr hk hΨ2
  have hbits := seedAtW (sz := s2 S) (k2L_w hn hr hk hΨ2) (k2h_w hn hr hk hΨ2)
    (k2m_w hn hr hk hΨ2 (k2B_w hn hr hk hΨ2) hP) hi hc h3
  have hb := fun z : D2T => (hB' S hB z.1.1.1 z.1.1.2.1 z.1.1.2.2.1).2.2.1
  have hcut := cutW (sz := s2 S) (agmL_w hn hr hk hΨ2) (k2B_w hn hr hk hΨ2) (k2S_w hn hr hk hΨ2 hP) hbits
    (fun z => by have := hb z; unfold bCut Bcut at this; exact le_trans (by omega) this)
    (fun z => by have := hb z; unfold bCut Bcut at this; exact le_trans (by omega) this)
    (fun z => by have := hb z; unfold bCut Bcut at this; exact le_trans (by omega) this)
  refine hcut.congr fun z => ?_
  unfold sdf K2.sampSeeds seedf CORE.seedL
  rfl
theorem rg_pl : PL (s2 S) rgf enc2 (encList encRegs) := by
  have hΨ2 : ∀ z : D2T, Ψ z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 ≤ s2 S z := fun z => hΨ _ _ _
  have hn : PL (s2 S) (fun z : D2T => z.1.1.1) enc2 tNat := PL.fst' (hy2 S hΨ hB)
  have hr : PL (s2 S) (fun z : D2T => z.1.1.2.1) enc2 tNat := PL.fst' (PL.snd' (hy2 S hΨ hB))
  have hk : PL (s2 S) (fun z : D2T => z.1.1.2.2.1) enc2 tNat := PL.fst' (PL.snd' (PL.snd' (hy2 S hΨ hB)))
  have hi : PL (s2 S) (fun z : D2T => z.1.2) enc2 tNat := PL.snd' (PL.fst' PL.id)
  have hg : PL (s2 S) (fun z : D2T => ((pKf z.1.1, z.1.1.1, agmL z.1.1.1, K2.k2B z.1.1.1 z.1.1.2.1,
      CORE.finD1 z.1.1.1, vKf z.1.1, z.1.2, Uf z) : RI)) enc2 encRI :=
    (pull2 S hΨ hB (pK_pl S hΨ hB)).prod (hn.prod ((agmL_w hn hr hk hΨ2).prod ((k2B_w hn hr hk hΨ2).prod
      ((finD1_w hn hr hk hΨ2).prod ((pull2 S hΨ hB (vK_pl S hΨ)).prod (hi.prod (U_pl S hΨ hB)))))))
  have h := PL.comp_le (sz' := ΦR) regsK_pl hg (fun z => by
    have e1 : ΦN (agmL z.1.1.1) (K2.k2B z.1.1.1 z.1.1.2.1) (CORE.finD1 z.1.1.1) (EK (pKf z.1.1)) ≤
        bN z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 :=
      ΦN_mono_E (by unfold EK; have := size_pKf_le z.1.1; omega)
    have e2 : (Uf z).length ≤ z.1.1.1 := length_sampU_le z.1.1.1 (colf z.1.1) z.1.2 z.2
    have e3 : (Uf z).length * (2 * ΦN (agmL z.1.1.1) (K2.k2B z.1.1.1 z.1.1.2.1) (CORE.finD1 z.1.1.1)
        (EK (pKf z.1.1)) + 1) ≤ z.1.1.1 * (2 * bN z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 + 1) :=
      Nat.mul_le_mul e2 (by omega)
    have := (hB' S hB z.1.1.1 z.1.1.2.1 z.1.1.2.2.1).2.2.2.2.1
    unfold bR at this
    show ΦN (agmL z.1.1.1) (K2.k2B z.1.1.1 z.1.1.2.1) (CORE.finD1 z.1.1.1) (EK (pKf z.1.1)) +
      (Uf z).length * (2 * ΦN (agmL z.1.1.1) (K2.k2B z.1.1.1 z.1.1.2.1) (CORE.finD1 z.1.1.1)
        (EK (pKf z.1.1)) + 1) ≤ S z.1.1.1 z.1.1.2.1 z.1.1.2.2.1
    omega)
  refine h.congr fun z => ?_
  unfold rgf
  rfl
theorem kS_pl : PL (s2 S) kSf enc2 (encList encE) := by
  have hΨ2 : ∀ z : D2T, Ψ z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 ≤ s2 S z := fun z => hΨ _ _ _
  have hn : PL (s2 S) (fun z : D2T => z.1.1.1) enc2 tNat := PL.fst' (hy2 S hΨ hB)
  have hr : PL (s2 S) (fun z : D2T => z.1.1.2.1) enc2 tNat := PL.fst' (PL.snd' (hy2 S hΨ hB))
  have hk : PL (s2 S) (fun z : D2T => z.1.1.2.2.1) enc2 tNat := PL.fst' (PL.snd' (PL.snd' (hy2 S hΨ hB)))
  have hg : PL (s2 S) (fun z : D2T => ((pKf z.1.1, z.1.1.1, agmLevel z.1.1.1, agmL z.1.1.1,
      K2.k2B z.1.1.1 z.1.1.2.1, Uf z, sdf z, rgf z) : FD)) enc2 encFD :=
    (pull2 S hΨ hB (pK_pl S hΨ hB)).prod (hn.prod ((agmLevel_w hn hr hk hΨ2).prod ((agmL_w hn hr hk hΨ2).prod
      ((k2B_w hn hr hk hΨ2).prod ((U_pl S hΨ hB).prod ((sd_pl S hΨ hB).prod (rg_pl S hΨ hB)))))))
  have h := PL.comp_le (sz' := ΦFD) forestDecodeN_pl hg (fun z => by
    have hb := (hB' S hB z.1.1.1 z.1.1.2.1 z.1.1.2.2.1).2.2.2.2.2.1
    unfold bFD rgS at hb
    have hU : (Uf z).length ≤ z.1.1.1 := length_sampU_le z.1.1.1 (colf z.1.1) z.1.2 z.2
    have hmx : mxSt (initSt (Uf z)).1 ≤ z.1.1.1 := mxSt_initSt_le (U := Uf z) (n := z.1.1.1) fun (u : ℕ) (hu : u ∈ Uf z) =>
      lt_of_mem_sampU (show u ∈ K2.sampU z.1.1.1 (colf z.1.1) z.1.2 z.2 from hu)
    have s1 := size_mono hmx
    have s2' := size_pKf_le z.1.1
    show ΦFD ((pKf z.1.1, z.1.1.1, agmLevel z.1.1.1, agmL z.1.1.1, K2.k2B z.1.1.1 z.1.1.2.1, Uf z, sdf z,
      rgf z) : FD) ≤ S z.1.1.1 z.1.1.2.1 z.1.1.2.2.1
    unfold ΦFD
    dsimp only
    rw [lenN, lenN, lenN, lenN, lenN, bits_length_eq_size]
    set n := z.1.1.1
    set L := agmL n
    set u := (Uf z).length
    have a1 : (u + 1) * (Nat.size (mxSt (initSt (Uf z)).1) + 3 * Nat.size n + 3) ≤
        (n + 1) * (4 * Nat.size n + 3) := Nat.mul_le_mul (by omega) (by omega)
    have a2 : L * u * (6 * Nat.size n + 3) ≤ L * n * (6 * Nat.size n + 3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU)
    have a3 : (GF.d (agmLevel n) + 2) * (Nat.size (GF.d (agmLevel n) + 1) + Nat.size (pKf z.1.1) + 2) ≤
        (GF.d (agmLevel n) + 2) * (Nat.size (GF.d (agmLevel n) + 1) + Nat.size (P4 n z.1.1.2.1) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega)
  refine h.congr fun z => ?_
  unfold kSf
  rfl
end Cert
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.IMPL.AGM HypRecov.IMPL.TOPC HypRecov.AGM
theorem length_edges_le {C : List (ℕ × ℕ)} {n m : ℕ} (hl : C.length ≤ m) (h : ∀ e ∈ C, e.1 ≤ n ∧ e.2 ≤ n) :
    (encList encE C).length ≤ m * (6 * Nat.size n + 3) := by
  have h1 := length_encList_le_mx C ((mxSt_le_iff C n).2 h)
  rw [lenN] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hl)
theorem kRowf_eq (q : D1T) : kRowf q = (List.range (K2.k2h q.1.2.1)).flatMap fun c =>
    kSample (pKf q.1) q.1.1 (agmLevel q.1.1) (agmL q.1.1) (K2.k2B q.1.1 q.1.2.1)
      (K2.k2S q.1.1 (K2.k2P q.1.1 q.1.2.1)) (CORE.finD1 q.1.1) (colf q.1) (seedf q.1) (vKf q.1) q.2 c := rfl
section Cert
variable (S : ℕ → ℕ → ℕ → ℕ) (hΨ : ∀ n r k, Ψ n r k ≤ S n r k) (hB : ∀ n r k, BK n r k ≤ S n r k)
include hΨ hB
theorem kRow_pl : PL (fun q : D1T => sD S q.1) kRowf enc1 (encList encE) := by
  have hΨ1 : ∀ q : D1T, Ψ q.1.1 q.1.2.1 q.1.2.2.1 ≤ sD S q.1 := fun q => hΨ _ _ _
  have hy : PL (fun q : D1T => sD S q.1) (fun q : D1T => q.1) enc1 encDI := PL.fst' PL.id
  have hn : PL (fun q : D1T => sD S q.1) (fun q : D1T => q.1.1) enc1 tNat := PL.fst' hy
  have hr : PL (fun q : D1T => sD S q.1) (fun q : D1T => q.1.2.1) enc1 tNat := PL.fst' (PL.snd' hy)
  have hk : PL (fun q : D1T => sD S q.1) (fun q : D1T => q.1.2.2.1) enc1 tNat :=
    PL.fst' (PL.snd' (PL.snd' hy))
  have hl : PL (fun q : D1T => sD S q.1) (fun q : D1T => List.range (K2.k2h q.1.2.1)) enc1 (encList tNat) :=
    rangeW (k2h_w hn hr hk hΨ1) fun q => by
      have := (hB' S hB q.1.1 q.1.2.1 q.1.2.2.1).2.2.2.1
      unfold bRg rgS at this; unfold sD; omega
  have hg : PL (fun q : D1T × ℕ => sD S q.1.1) (fun q : D1T × ℕ => kSf (q.1, q.2)) (encPair enc1 tNat)
      (encList encE) := kS_pl S hΨ hB
  have hout : ∃ c, ∀ q : D1T, (encList encE ((List.range (K2.k2h q.1.2.1)).flatMap fun c => kSf (q, c))).length
      ≤ c * (sD S q.1 + (enc1 q).length + 1) := ⟨1, fun q => by
    obtain ⟨h1, h2⟩ := kRow_out (pKf q.1) q.1.1 (agmLevel q.1.1) (agmL q.1.1) (K2.k2B q.1.1 q.1.2.1)
      (K2.k2S q.1.1 (K2.k2P q.1.1 q.1.2.1)) (K2.k2h q.1.2.1) (CORE.finD1 q.1.1) (colf q.1) (seedf q.1)
      (vKf q.1) q.2
    have h3 := length_edges_le h1 h2
    have := (hB' S hB q.1.1 q.1.2.1 q.1.2.2.1).2.2.2.2.2.1
    unfold bFD at this
    have e : (encList encE ((List.range (K2.k2h q.1.2.1)).flatMap fun c => kSf (q, c))).length ≤
        agmL q.1.1 * q.1.1 * (6 * Nat.size q.1.1 + 3) := h3
    unfold sD; omega⟩
  have h := ALG.PL.flatMapW (Y := D1T) (A := ℕ) (B := ℕ × ℕ) (sz := fun q : D1T => sD S q.1) (encY := enc1)
    (encA := tNat) (encB := encE) (list := fun q : D1T => List.range (K2.k2h q.1.2.1))
    (g := fun q c => kSf (q, c)) hl hg hout
  refine h.congr fun q => ?_
  unfold kRowf
  rfl
theorem kCN_pl : PL (sD S) kCNf encDI (encList encE) := by
  have hΨD : ∀ y : DI, Ψ y.1 y.2.1 y.2.2.1 ≤ sD S y := fun y => hΨ _ _ _
  have hn : PL (sD S) (fun y : DI => y.1) encDI tNat := PL.fst' PL.id
  have hr : PL (sD S) (fun y : DI => y.2.1) encDI tNat := PL.fst' (PL.snd' PL.id)
  have hk : PL (sD S) (fun y : DI => y.2.2.1) encDI tNat := PL.fst' (PL.snd' (PL.snd' PL.id))
  have hl : PL (sD S) (fun y : DI => List.range (K2.k2L y.1 y.2.1)) encDI (encList tNat) :=
    rangeW (k2L_w hn hr hk hΨD) fun y => by
      have := (hB' S hB y.1 y.2.1 y.2.2.1).2.2.2.1
      unfold bRg rgS at this; unfold sD; omega
  have hg : PL (fun q : DI × ℕ => sD S q.1) (fun q : DI × ℕ => kRowf (q.1, q.2)) (encPair encDI tNat)
      (encList encE) := kRow_pl S hΨ hB
  have hout : ∃ c, ∀ y : DI, (encList encE ((List.range (K2.k2L y.1 y.2.1)).flatMap fun i => kRowf (y, i))).length
      ≤ c * (sD S y + (encDI y).length + 1) := ⟨1, fun y => by
    obtain ⟨h1, h2⟩ := k2CN_out (pKf y) y.1 (agmLevel y.1) (agmL y.1) (K2.k2B y.1 y.2.1)
      (K2.k2S y.1 (K2.k2P y.1 y.2.1)) (K2.k2L y.1 y.2.1) (K2.k2h y.2.1) (CORE.finD1 y.1) (colf y) (seedf y)
      (vKf y)
    have h3 := length_edges_le h1 h2
    have := (hB' S hB y.1 y.2.1 y.2.2.1).2.2.2.2.2.2.1
    unfold bOut mK at this
    have e : (encList encE ((List.range (K2.k2L y.1 y.2.1)).flatMap fun i => kRowf (y, i))).length ≤
        K2.k2L y.1 y.2.1 * (agmL y.1 * y.1) * (6 * Nat.size y.1 + 3) := h3
    unfold sD; omega⟩
  have h := ALG.PL.flatMapW (Y := DI) (A := ℕ) (B := ℕ × ℕ) (sz := sD S) (encY := encDI)
    (encA := tNat) (encB := encE) (list := fun y : DI => List.range (K2.k2L y.1 y.2.1))
    (g := fun y i => kRowf (y, i)) hl hg hout
  refine h.congr fun y => ?_
  unfold kCNf
  rfl
theorem k2DL_pl : PL (sD S) (fun y : DI => k2DL y.1 y.2.1 y.2.2.2.1 y.2.2.2.2) encDI eDL := by
  have hn : PL (sD S) (fun y : DI => y.1) encDI tNat := PL.fst' PL.id
  have hr : PL (sD S) (fun y : DI => y.2.1) encDI tNat := PL.fst' (PL.snd' PL.id)
  have hg : PL (sD S) (fun y : DI => ((y.1, y.2.1, kCNf y) : ℕ × ℕ × List (ℕ × ℕ))) encDI
      HypRecov.IMPL.K2.encK := hn.prod (hr.prod (kCN_pl S hΨ hB))
  have h := PL.comp_le (sz' := HypRecov.IMPL.K2.ΦKx) (show PL _ _ _ _ from HypRecov.IMPL.K2.bridges_cs) hg
    (fun y => by
      have hC := (k2CN_out (pKf y) y.1 (agmLevel y.1) (agmL y.1) (K2.k2B y.1 y.2.1)
        (K2.k2S y.1 (K2.k2P y.1 y.2.1)) (K2.k2L y.1 y.2.1) (K2.k2h y.2.1) (CORE.finD1 y.1) (colf y) (seedf y)
        (vKf y)).1
      have hC' : (kCNf y).length ≤ mK y.1 y.2.1 := hC
      have := (hB' S hB y.1 y.2.1 y.2.2.1).2.2.2.2.2.2.2
      unfold bBr at this
      show (y.1 * (4 * y.2.1 + 8) + 2 * (kCNf y).length + y.2.1 + 4) *
        ((5 * y.1 + y.2.1 + 2).bits.length + 1) ≤ S y.1 y.2.1 y.2.2.1
      rw [bits_length_eq_size]
      exact le_trans (Nat.mul_le_mul_right _ (by omega)) this)
  refine h.congr fun y => ?_
  exact (k2DL_eq y).symm
end Cert
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FC
open Turing.MultiTapeTM (encPair encList encBool encOption encUnary length_encPair)
open Turing.MultiTapeTM renaming encNat → tNat, encBits → tBits
open HypRecov.LS HypRecov.IMPL HypRecov.IMPL.FLOW HypRecov.IMPL.TOPC HypRecov.IMPL.ALG
theorem k2DL_sc : SC pD (fun a : DI => k2DL a.1 a.2.1 a.2.2.2.1 a.2.2.2.2) encDI eDL := by
  obtain ⟨C, c, hC⟩ := (Ψ_Pl.add BK_Pl).toΦS
  have hΨ : ∀ n r k, Ψ n r k ≤ ΦS C c n r k := fun n r k => by have := hC n r k; omega
  have hB : ∀ n r k, BK n r k ≤ ΦS C c n r k := fun n r k => by have := hC n r k; omega
  have h := k2DL_pl (fun n r k => ΦS C c n r k) hΨ hB
  exact ⟨C, c, h⟩
theorem k2DL_good (a : DI) : ∀ e ∈ k2DL a.1 a.2.1 a.2.2.2.1 a.2.2.2.2, e.length ≤ a.2.1 ∧ ∀ v ∈ e, v < a.1 := by
  rw [k2DL_eq]
  exact (bridges_good _ _ _).2
theorem SO_k2DL_le (a : DI) : SO a.1 2 (k2DL a.1 a.2.1 a.2.2.2.1 a.2.2.2.2) ≤ 3 * Mn a.1 a.2.1 a.2.2.1 := by
  obtain ⟨n, r, k, ρ, v⟩ := a
  have hlen : (k2DL n r ρ v).length ≤ n := by
    have := k2DL_eq (n, r, k, ρ, v); dsimp only at this; rw [this]; exact (bridges_good _ _ _).1
  have hout := k2DL_good (n, r, k, ρ, v)
  dsimp only at hout ⊢
  have hsum : ((k2DL n r ρ v).map (fun e => e.length + 1)).sum ≤ (k2DL n r ρ v).length * (r + 1) := by
    have := List.sum_le_card_nsmul ((k2DL n r ρ v).map (fun e => e.length + 1)) (r + 1)
      (fun x hx => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        have := (hout e he).1; omega)
    simpa using this
  have h1 : (k2DL n r ρ v).length * (r + 1) ≤ n * (r + 1) := Nat.mul_le_mul_right _ hlen
  have h2 : n + 3 + n * (r + 1) ≤ 3 * ((n + 1) * (r + 1)) := by nlinarith
  have h3 : (n + 1) * (r + 1) ≤ Mn n r k := by
    unfold Mn; exact Nat.le_mul_of_pos_right _ (by omega)
  unfold SO
  omega
theorem k2DecCert_of (hFin : FinK2Cert) (hOut : OutCert) : K2DecCert := by
  have hDL := k2DL_sc
  have hlo := SC.comp (g := fun a : DI => (a, k2DL a.1 a.2.1 a.2.2.2.1 a.2.2.2.2)) hFin (SC.id.prod hDL)
    (fun _ => rfl)
  have hlabs := SC.ls (LS.optionGetD []) hlo
  obtain ⟨Φo, A, e, hOc, hOb⟩ := hOut
  have h2 : SC pD (fun _ : DI => (2 : ℕ)) encDI tNat := SC.const 2
  have hout := SC.compCS hOc (sc_n.prod (h2.prod (hDL.prod hlabs)))
    ⟨A * 3 * (Nat.size 3 + 1) ^ e, e, fun a => by
      have h1 := hOb a.1 2 (k2DL a.1 a.2.1 a.2.2.2.1 a.2.2.2.2)
        ((finK2F a.1 a.2.1 a.2.2.2.1 a.2.2.2.2 (k2DL a.1 a.2.1 a.2.2.2.1 a.2.2.2.2)).getD [])
        (fun x hx v hv => (k2DL_good a x hx).2 v hv)
      have h2 := shape_of_S A e a.1 a.2.1 a.2.2.1 (SO_k2DL_le a)
      exact le_trans h1 (le_trans h2 (Nat.le_add_right _ _))⟩
  have hb := SC.ls LS.optionIsSome hlo
  have h := SC.ite hb hout (SC.const [])
  obtain ⟨C, c, h⟩ := h
  refine ⟨C, c, h.congr fun a => ?_⟩
  obtain ⟨n, r, k, ρ, v⟩ := a
  show (if (finK2F n r ρ v (k2DL n r ρ v)).isSome then
      FIN.finalOut n 2 (k2DL n r ρ v) ((finK2F n r ρ v (k2DL n r ρ v)).getD []) else []) = CORE.k2DecL n r ρ v
  rw [k2DecL_eq]
  rcases finK2F n r ρ v (k2DL n r ρ v) with _ | lab
  · rfl
  · rfl
end HypRecov.IMPL.FC

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FRAG
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.ORC
def GOddCert2 : Prop :=
  ∀ {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {pf rf qf : Y → ℕ} {Af : Y → List ℕ}
    {f : Y → List ℕ → ℕ},
    PL sz pf encY Turing.MultiTapeTM.encNat → PL sz rf encY Turing.MultiTapeTM.encNat → PL sz qf encY Turing.MultiTapeTM.encNat →
    PL sz Af encY (encList Turing.MultiTapeTM.encNat) →
    PL (fun y : Y × List ℕ => sz y.1) (fun y => f y.1 y.2) (encPair encY (encList Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat →
    (∀ y, rf y + qf y + 2 ^ (Af y).length * ((encList Turing.MultiTapeTM.encNat (Af y)).length + (pf y).bits.length + 1)
      ≤ sz y) →
    PL sz (fun y => VO.gOddN (pf y) (rf y) (qf y) (f y) (Af y)) encY Turing.MultiTapeTM.encNat
theorem gOddCert2 : GOddCert2 := by
  intro Y sz encY pf rf qf Af f hp hr hq hA hf hb
  have h := SYN.oddValM_pl (sz := fun y => 4 * sz y) (SYN.pl_mul4 hp) (SYN.pl_mul4 hr) (SYN.pl_mul4 hq)
    (SYN.pl_mul4 hA) (SYN.pl_mul4 (sz := fun z : Y × List ℕ => sz z.1) hf) (fun y => by
      show rf y + qf y + 2 ^ (Af y).length * ((encList Turing.MultiTapeTM.encNat (Af y)).length + (pf y).bits.length + 3)
        ≤ 4 * sz y
      have hb' := hb y
      have hP : 1 ≤ 2 ^ (Af y).length := Nat.one_le_two_pow
      generalize 2 ^ (Af y).length = P at hb' hP ⊢
      generalize (encList Turing.MultiTapeTM.encNat (Af y)).length + (pf y).bits.length = X at hb' ⊢
      have e1 : P * (X + 3) = P * (X + 1) + 2 * P := by ring
      have e2 : P ≤ P * (X + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega)
  exact SYN.pl_div4 (h.congr fun y => (SYN.gOddN_eq _ _ _ _ _).symm)
theorem gOddCert2' {Y : Type} {sz : Y → ℕ} {encY : Y ↪ List Bool} {pf rf qf : Y → ℕ}
    {Af : Y → List ℕ} {f : Y → List ℕ → ℕ}
    (hp : PL sz pf encY Turing.MultiTapeTM.encNat) (hr : PL sz rf encY Turing.MultiTapeTM.encNat) (hq : PL sz qf encY Turing.MultiTapeTM.encNat)
    (hA : PL sz Af encY (encList Turing.MultiTapeTM.encNat))
    (hf : PL (fun y : Y × List ℕ => sz y.1) (fun y => f y.1 y.2) (encPair encY (encList Turing.MultiTapeTM.encNat)) Turing.MultiTapeTM.encNat)
    (hb : ∀ y, 2 ^ (Af y).length * ((encList Turing.MultiTapeTM.encNat (Af y)).length + (pf y).bits.length + rf y + qf y + 1)
      ≤ sz y) :
    PL sz (fun y => VO.gOddN (pf y) (rf y) (qf y) (f y) (Af y)) encY Turing.MultiTapeTM.encNat :=
  gOddCert2 hp hr hq hA hf fun y => by
    have hb' := hb y
    have hP : 1 ≤ 2 ^ (Af y).length := Nat.one_le_two_pow
    generalize 2 ^ (Af y).length = P at hb' hP ⊢
    generalize (encList Turing.MultiTapeTM.encNat (Af y)).length + (pf y).bits.length = X at hb' ⊢
    have e1 : P * (X + rf y + qf y + 1) = P * (X + 1) + P * (rf y + qf y) := by ring
    have e2 : rf y + qf y ≤ P * (rf y + qf y) := Nat.le_mul_of_pos_left _ (by omega)
    omega
def MS2 (C c n r k : ℕ) (A : List ℕ) : ℕ :=
  VO.ψ C c ((n + 1) * (r + 1) * (k + 1)) +
    2 ^ A.length * (A.length + 1) * (Nat.size ((n + 1) * (r + 1) * (k + 1)) + 1) ^ 2
def MSG2 (C c : ℕ) (y : VO.SGIn) : ℕ := MS2 C c y.1 y.2.1 y.2.2.1 y.2.2.2.2.2.2
def SynGCert2 (C c : ℕ) : Prop :=
  PL (MSG2 C c)
    (fun y : VO.SGIn => synG y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2)
    VO.encSG Turing.MultiTapeTM.encNat
theorem synG_bound2 (n r k : ℕ) (A : List ℕ) :
    SYN.ΦL r (qv r k) (A.filter (· < n)) ≤
      9 * (2 ^ A.length * (A.length + 1) * (Nat.size ((n + 1) * (r + 1) * (k + 1)) + 1) ^ 2) := by
  obtain ⟨hsn, hsr, hsk⟩ := SYN.size_le_m n r k
  generalize (n + 1) * (r + 1) * (k + 1) = m at hsn hsr hsk ⊢
  generalize hs : Nat.size m = s at hsn hsr hsk ⊢
  have hq : qv r k ≤ s + 1 := by
    have h1 := SYN.qv_le r k
    have h2 : Nat.clog 2 k ≤ Nat.size k := by
      rw [VO.vo_clog_two_eq_size]; exact Nat.size_le_size (Nat.sub_le _ _)
    omega
  have hqb : (qv r k).bits.length ≤ s + 1 := (SYN.bits_le_self _).trans hq
  have hrb : r.bits.length ≤ s := by rw [Nat.size_eq_bits_len]; exact hsr
  have hnb : n.bits.length ≤ s := by rw [Nat.size_eq_bits_len]; exact hsn
  have hΦq : SYN.Φq r (qv r k) ≤ 6 * (s + 1) ^ 2 := by
    unfold SYN.Φq
    calc (qv r k + 1) * ((qv r k).bits.length + r.bits.length + 2) ≤ (s + 2) * (2 * s + 3) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 6 * (s + 1) ^ 2 := by nlinarith
  have hlen : (A.filter (· < n)).length ≤ A.length := List.length_filter_le _ _
  have hT : 2 ^ (A.filter (· < n)).length ≤ 2 ^ A.length := Nat.pow_le_pow_right (by norm_num) hlen
  have hX : (SYN.encNL (A.filter (· < n))).length ≤ A.length * (2 * s + 1) :=
    (SYN.encNL_filter_le n A).trans (Nat.mul_le_mul hlen (by omega))
  have hP : 1 ≤ 2 ^ A.length := Nat.one_le_two_pow
  unfold SYN.ΦL
  generalize 2 ^ (A.filter (· < n)).length = P' at hT ⊢
  generalize (SYN.encNL (A.filter (· < n))).length = X at hX ⊢
  generalize 2 ^ A.length = P at hT hP ⊢
  generalize A.length = L at hX ⊢
  have hS : 1 ≤ (s + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have e1 : X + r.bits.length + 3 ≤ (L + 1) * (2 * s + 3) := by
    have : (L + 1) * (2 * s + 3) = L * (2 * s + 1) + 2 * L + 2 * s + 3 := by ring
    omega
  have e2 : P' * (X + r.bits.length + 3) ≤ P * ((L + 1) * (2 * s + 3)) := Nat.mul_le_mul hT e1
  have e3 : P * ((L + 1) * (2 * s + 3)) ≤ 3 * (P * (L + 1) * (s + 1) ^ 2) := by
    have : 2 * s + 3 ≤ 3 * (s + 1) ^ 2 := by nlinarith
    calc P * ((L + 1) * (2 * s + 3)) ≤ P * ((L + 1) * (3 * (s + 1) ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
      _ = 3 * (P * (L + 1) * (s + 1) ^ 2) := by ring
  have e4 : 6 * (s + 1) ^ 2 ≤ 6 * (P * (L + 1) * (s + 1) ^ 2) := by
    have : 1 ≤ P * (L + 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ this)
  omega
theorem synBit_pl2 {C c : ℕ} (hF : VO.FcvCert C c) {M : VO.SGIn → ℕ}
    (hM : ∀ y : VO.SGIn, VO.ψ C c ((y.1 + 1) * (y.2.1 + 1)) ≤ M y) :
    PL (fun z : VO.SGIn × List ℕ => M z.1)
      (fun z => SYN.synBit z.1.1 z.1.2.1 z.1.2.2.2.1 z.1.2.2.2.2.1 z.1.2.2.2.2.2.1 z.2)
      (encPair VO.encSG SYN.encNL) encBool := by
  unfold VO.FcvCert at hF
  have hg : PL (fun z : VO.SGIn × List ℕ => M z.1)
      (fun z => ((z.1.1, z.1.2.1, z.1.2.2.2.1, z.1.2.2.2.2.1, z.2) : VO.FcvIn))
      (encPair VO.encSG SYN.encNL) VO.encFcv :=
    (PL.fst' pl1).prod ((PL.fst' (PL.snd' pl1)).prod ((PL.fst' (PL.snd' (PL.snd' (PL.snd' pl1)))).prod
      ((PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' pl1))))).prod pl2)))
  have hL : PL (fun z : VO.SGIn × List ℕ => M z.1)
      (fun z => VO.fcvB z.1.1 z.1.2.1 z.1.2.2.2.1 z.1.2.2.2.2.1 z.2)
      (encPair VO.encSG SYN.encNL) (encList encBool) :=
    hF.comp_le (g := fun z : VO.SGIn × List ℕ =>
      ((z.1.1, z.1.2.1, z.1.2.2.2.1, z.1.2.2.2.2.1, z.2) : VO.FcvIn)) hg fun z => hM z.1
  have ht : PL (fun z : VO.SGIn × List ℕ => M z.1) (fun z => z.1.2.2.2.2.2.1)
      (encPair VO.encSG SYN.encNL) Turing.MultiTapeTM.encNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' pl1)))))
  have hmin := PL.ls₂ VO.ls_min ht (PL.length' hL)
  have hU := PL.natToUnary.comp hmin
    ((hL.length_le).mono fun z => (min_le_right _ _).trans (length_le_length_encList encBool _))
  refine (PL.ls (LS.getD false) (hL.prod hU)).congr fun z => ?_
  show (VO.fcvB _ _ _ _ _).getD (min _ (VO.fcvB _ _ _ _ _).length) false = _
  rw [SYN.getD_min]; rfl
theorem fcv_le_MSG2 (C c : ℕ) (y : VO.SGIn) :
    VO.ψ C c ((y.1 + 1) * (y.2.1 + 1)) ≤ 16 * MSG2 C c y := by
  have h1 : VO.ψ C c ((y.1 + 1) * (y.2.1 + 1)) ≤ VO.ψ C c ((y.1 + 1) * (y.2.1 + 1) * (y.2.2.1 + 1)) :=
    SYN.ψ_mono le_rfl le_rfl (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  unfold MSG2 MS2
  omega
theorem ΦL_le_MSG2 (C c : ℕ) (y : VO.SGIn) :
    SYN.ΦL y.2.1 (qv y.2.1 y.2.2.1) (y.2.2.2.2.2.2.filter (· < y.1)) ≤ 16 * MSG2 C c y :=
  (synG_bound2 y.1 y.2.1 y.2.2.1 y.2.2.2.2.2.2).trans (by unfold MSG2 MS2; omega)
theorem synGCert2_of_fcv {C c : ℕ} (hF : VO.FcvCert C c) : SynGCert2 C c := by
  unfold SynGCert2
  have hn : PL (fun y => 16 * MSG2 C c y) (fun y : VO.SGIn => y.1) VO.encSG Turing.MultiTapeTM.encNat := PL.fst' PL.id
  have hr : PL (fun y => 16 * MSG2 C c y) (fun y : VO.SGIn => y.2.1) VO.encSG Turing.MultiTapeTM.encNat :=
    PL.fst' (PL.snd' PL.id)
  have hk : PL (fun y => 16 * MSG2 C c y) (fun y : VO.SGIn => y.2.2.1) VO.encSG Turing.MultiTapeTM.encNat :=
    PL.fst' (PL.snd' (PL.snd' PL.id))
  have hA : PL (fun y => 16 * MSG2 C c y) (fun y : VO.SGIn => y.2.2.2.2.2.2) VO.encSG SYN.encNL :=
    PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id)))))
  have hq : PL (fun y => 16 * MSG2 C c y) (fun y : VO.SGIn => qv y.2.1 y.2.2.1) VO.encSG Turing.MultiTapeTM.encNat :=
    PL.ls VO.qv_ls (hr.prod hk)
  have hb := synBit_pl2 hF (fcv_le_MSG2 C c)
  have hf := SYN.filterLt_pl hn hA
  have h := SYN.liftValN_pl
    (bit := fun (y : VO.SGIn) (C : List ℕ) =>
      SYN.synBit y.1 y.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 C)
    hr hq hf hb (ΦL_le_MSG2 C c)
  refine PL.mono_sz (sz := fun y => 16 * MSG2 C c y) ?_ ⟨16, fun y => by dsimp only; omega⟩
  exact h.congr fun y =>
    (SYN.synG_eq_lift y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 y.2.2.2.2.2.2).symm
theorem synGCert2 : SynGCert2 132 1 := synGCert2_of_fcv SYN.fcvCert
end HypRecov.IMPL.FRAG

end
section
set_option linter.dupNamespace false
namespace HypRecov.IMPL.FRAG
open Turing.MultiTapeTM renaming encNat → tNat
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL HypRecov.IMPL.ALG HypRecov.ORC HypRecov.GF
open HypRecov.IMPL.VO
def ΦOG2 (T : ℕ → ℕ → ℕ) (C c : ℕ) (x : VO.GIn) : ℕ :=
  VO.ΦPr T (g4 x) + VO.ΦG x.1 x.2.1 x.2.2.1 + VO.ΦV (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1) +
    MS2 C c x.1 x.2.1 x.2.2.1 x.2.2.2.2.2 +
    (x.2.1 + qv x.2.1 x.2.2.1 + 2 ^ (x.2.2.2.2.2.filter (fun i => decide (i < x.1))).length *
      ((encList tNat (x.2.2.2.2.2.filter (fun i => decide (i < x.1)))).length +
        (orcPrime x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1).bits.length + 1))
section G
variable (T : ℕ → ℕ → ℕ) (hT : LS (fun x : ℕ × ℕ => T x.1 x.2) (encPair tNat tNat) tNat)
  (cT : ℕ) (hTb : ∀ n k, T n k ≤ cT * ((n + 1) * (k + 1)) ^ cT)
  {C c : ℕ} (hsg : SynGCert2 C c) (hgo : GOddCert2)
include hT hTb hsg hgo
theorem orcGR_pl2 : PL (ΦOG2 T C c)
    (fun x : VO.GIn => orcGR x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    TOPC.encGI tNat := by
  have hn : PL (ΦOG2 T C c) (fun x : VO.GIn => x.1) TOPC.encGI tNat := PL.of_LS LS.fst
  have hr : PL (ΦOG2 T C c) (fun x : VO.GIn => x.2.1) TOPC.encGI tNat :=
    PL.of_LS (LS.fst.comp LS.snd)
  have hk : PL (ΦOG2 T C c) (fun x : VO.GIn => x.2.2.1) TOPC.encGI tNat :=
    PL.of_LS (LS.fst.comp (LS.snd.comp LS.snd))
  have hi : PL (ΦOG2 T C c) (fun x : VO.GIn => x.2.2.2.2.1) TOPC.encGI tNat :=
    PL.of_LS (LS.fst.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd))))
  have hA : PL (ΦOG2 T C c) (fun x : VO.GIn => x.2.2.2.2.2) TOPC.encGI encNL :=
    PL.of_LS (LS.snd.comp (LS.snd.comp (LS.snd.comp (LS.snd.comp LS.snd))))
  have hbG : ∀ x : VO.GIn, VO.ΦG x.1 x.2.1 x.2.2.1 ≤ ΦOG2 T C c x := fun x => by unfold ΦOG2; omega
  have hF := Fd_C hn hr hbG
  have hk1 : PL (ΦOG2 T C c) (fun x : VO.GIn => 2 * (x.2.2.1 - 1)) TOPC.encGI tNat :=
    PL.natMul' (PL.const 2) (PL.natSub' hk (PL.const 1))
  have hnS : PL (ΦOG2 T C c) (fun x : VO.GIn => nSyn x.1 x.2.1 x.2.2.1) TOPC.encGI tNat :=
    (PL.natMul' (PL.natMul' hn hk1) hF).congr fun _ => rfl
  have hctx : PL (ΦOG2 T C c) (fun x : VO.GIn => ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1)
      TOPC.encGI encVC :=
    (ctxOf_pl T hT cT hTb).comp_le (g := g4)
      (PL.of_LS (LS.fst.prod ((LS.fst.comp LS.snd).prod ((LS.fst.comp (LS.snd.comp LS.snd)).prod
        (LS.fst.comp (LS.snd.comp (LS.snd.comp LS.snd)))))))
      (fun x => by unfold ΦOG2; omega)
  have hiF : PL (ΦOG2 T C c) (fun x : VO.GIn => x.2.2.2.2.1 / Fd x.1 x.2.1) TOPC.encGI tNat :=
    PL.ls₂ IMPL.SYN.LS.natDiv hi hF
  have hsyn : PL (ΦOG2 T C c) (fun x : VO.GIn => synG x.1 x.2.1 x.2.2.1
      (x.2.2.2.2.1 / Fd x.1 x.2.1 / (2 * (x.2.2.1 - 1))) (x.2.2.2.2.1 / Fd x.1 x.2.1 % (2 * (x.2.2.1 - 1)))
      (x.2.2.2.2.1 % Fd x.1 x.2.1) x.2.2.2.2.2) TOPC.encGI tNat :=
    hsg.comp_le (g := fun x : VO.GIn => (x.1, x.2.1, x.2.2.1,
      x.2.2.2.2.1 / Fd x.1 x.2.1 / (2 * (x.2.2.1 - 1)), x.2.2.2.2.1 / Fd x.1 x.2.1 % (2 * (x.2.2.1 - 1)),
      x.2.2.2.2.1 % Fd x.1 x.2.1, x.2.2.2.2.2)) (hn.prod (hr.prod (hk.prod ((PL.ls₂ IMPL.SYN.LS.natDiv hiF hk1).prod
      ((PL.ls₂ HypRecov.LS.LS.natMod hiF hk1).prod ((PL.ls₂ HypRecov.LS.LS.natMod hi hF).prod hA))))))
      (fun x => by unfold ΦOG2 MSG2; dsimp only; omega)
  have hAf : PL (ΦOG2 T C c) (fun x : VO.GIn => x.2.2.2.2.2.filter (fun i => decide (i < x.1)))
      TOPC.encGI encNL :=
    PL.filterW (t := fun x i => decide (i < x.1)) hA (PL.natLt' pl2 (lift1 hn))
  have hrd : PL (fun y : VO.GIn × List ℕ => ΦOG2 T C c y.1)
      (fun y => PvR (ctxOf y.1.1 y.1.2.1 y.1.2.2.1 (T y.1.1 y.1.2.2.1) y.1.2.2.2.1)
        (y.1.2.2.2.2.1 - nSyn y.1.1 y.1.2.1 y.1.2.2.1) y.2) (encPair TOPC.encGI encNL) tNat :=
    PvR_pl.comp_le (g := fun y : VO.GIn × List ℕ =>
      (ctxOf y.1.1 y.1.2.1 y.1.2.2.1 (T y.1.1 y.1.2.2.1) y.1.2.2.2.1,
        y.1.2.2.2.2.1 - nSyn y.1.1 y.1.2.1 y.1.2.2.1, y.2))
      (lift1 hctx |>.prod ((PL.natSub' (lift1 hi) (lift1 hnS)).prod pl2))
      (fun y => (ΦQ_le_ΦV _).trans (by unfold ΦOG2; dsimp only; omega))
  have hver : PL (ΦOG2 T C c) (fun x : VO.GIn =>
      gOddN (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1).1 x.2.1 (qv x.2.1 x.2.2.1)
        (fun C => PvR (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1)
          (x.2.2.2.2.1 - nSyn x.1 x.2.1 x.2.2.1) C)
        (x.2.2.2.2.2.filter (fun i => decide (i < x.1)))) TOPC.encGI tNat :=
    hgo (pf := fun x : VO.GIn => (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1).1)
      (rf := fun x : VO.GIn => x.2.1) (qf := fun x : VO.GIn => qv x.2.1 x.2.2.1)
      (Af := fun x : VO.GIn => x.2.2.2.2.2.filter (fun i => decide (i < x.1)))
      (f := fun x C => PvR (ctxOf x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1)
        (x.2.2.2.2.1 - nSyn x.1 x.2.1 x.2.2.1) C)
      ((PL.of_LS (sz := fun _ : VC => 0) ls_cp).comp_le hctx (fun _ => Nat.zero_le _)) hr
      (PL.of_LS (qv_ls.comp ((LS.fst.comp LS.snd).prod (LS.fst.comp (LS.snd.comp LS.snd))))) hAf hrd
      (fun x => by unfold ΦOG2 ctxOf ctxP; dsimp only; omega)
  refine (PL.ite (PL.natLt' hi hnS) hsyn hver).congr fun x => ?_
  unfold orcGR verGR
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl
theorem orcG_pl2 : PL (ΦOG2 T C c)
    (fun x : VO.GIn => orcG x.1 x.2.1 x.2.2.1 (T x.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    TOPC.encGI tNat :=
  (orcGR_pl2 T hT cT hTb hsg hgo).congr fun x => (orcG_eq _ _ _ _ _ _ _).symm
end G
theorem orcG_pl2' : PL (ΦOG2 CORE.coreTq 132 1)
    (fun x : VO.GIn => orcG x.1 x.2.1 x.2.2.1 (CORE.coreTq x.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    TOPC.encGI tNat :=
  orcG_pl2 CORE.coreTq coreTq_ls 3 coreTq_le synGCert2 gOddCert2
end HypRecov.IMPL.FRAG

end


